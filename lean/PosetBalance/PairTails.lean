module
public import PosetBalance.PosetBasics
public import PosetBalance.NumericCert

@[expose] public section

namespace PosetBalance

open Finset
open scoped BigOperators

variable (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]

noncomputable def pair_p (x y : P) : ℝ := probLt P y x
noncomputable def pair_beta (x y : P) : ℝ := probAdj P x y
noncomputable def pair_s (x y : P) : ℝ := 1 - pair_beta P x y / pair_p P x y
noncomputable def pair_c (x y : P) (m : ℕ) : ℝ := probGap P x y m
noncomputable def pair_b (x y : P) (m : ℕ) : ℝ := probGap P y x m

def gap {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] (L : LinearExt P) (x y : P) : ℤ :=
  (rankOf L y : ℤ) - rankOf L x

noncomputable def pair_N (x y : P) : ℝ :=
  expectation P fun L => max (-(gap L x y : ℝ) - 2) 0

noncomputable def pair_negMean (x y : P) : ℝ := expectation P fun L => max (-(gap L x y : ℝ)) 0
noncomputable def pair_posMean (x y : P) : ℝ := expectation P fun L => max (gap L x y : ℝ) 0
noncomputable def pair_excess (x y : P) : ℝ := expectation P fun L => max ((gap L x y : ℝ) - 2) 0
noncomputable def posTail (x y : P) (m : ℕ) : ℝ :=
  probEvent P fun L => (m : ℤ) < gap L x y
noncomputable def F_full (a : ℚ) (s : ℝ) : ℝ := if s < 9 / 10 then F_real a s else 1

variable {P}

theorem pair_beta_pos {x y : P} (h : IsIncomp x y) : 0 < pair_beta P x y := probAdj_pos h
theorem pair_p_pos {x y : P} (h : IsIncomp x y) : 0 < pair_p P x y := probLt_pos h.symm

theorem pair_s_range {x y : P} (h : IsIncomp x y) : 0 ≤ pair_s P x y ∧ pair_s P x y < 1 := by
  have hb : pair_beta P x y ≤ pair_p P x y := (probAdj_symm h).le.trans (probAdj_le_probLt P y x)
  have hp := pair_p_pos h
  exact ⟨sub_nonneg.mpr ((div_le_one hp).2 hb),sub_lt_self _ (div_pos (pair_beta_pos h) hp)⟩

theorem pair_beta_eq {x y : P} (h : IsIncomp x y) :
    pair_beta P x y = pair_p P x y * (1 - pair_s P x y) := by
  rw [pair_s,sub_sub_cancel,mul_comm,div_mul_cancel₀ _ (pair_p_pos h).ne']

theorem pair_s_eq_div {x y : P} (h : IsIncomp x y) :
    pair_s P x y = (pair_p P x y - pair_beta P x y) / pair_p P x y := by
  rw [pair_s,sub_div,div_self (pair_p_pos h).ne']

theorem pair_c_one (x y : P) : pair_c P x y 1 = pair_beta P x y :=
  probEvent_congr P fun L => by
    change (rankOf L y : ℤ) - rankOf L x = 1 ↔ rankOf L y = rankOf L x + 1
    omega

theorem pair_b_one {x y : P} (h : IsIncomp x y) : pair_b P x y 1 = pair_beta P x y :=
  (pair_c_one y x).trans (probAdj_symm h).symm

theorem gap_ne_zero (L : LinearExt P) {x y : P} (h : x ≠ y) : gap L x y ≠ 0 := by
  have := (rankOf_injective L).ne h
  unfold gap
  omega

theorem pair_span_difference (x y : P) :
    meanRank P y - meanRank P x = pair_posMean P x y - pair_negMean P x y := by
  rw [meanRank_sub_eq_expectation, pair_posMean, pair_negMean, ← expectation_sub]
  apply expectation_congr
  intro L
  simp only [gap, Int.cast_sub, Int.cast_natCast]
  rcases le_total (rankOf L x : ℝ) (rankOf L y) with hh | hh <;> grind

theorem pair_excess_identity {x y : P} (h : IsIncomp x y) :
    meanRank P y - meanRank P x = 2 - 4 * pair_p P x y + pair_excess P x y - pair_N P x y := by
  let D (L : LinearExt P) := gap L x y
  let ind (q : Prop) [Decidable q] : ℝ := if q then 1 else 0
  have hp : expectation P (fun L => ind (D L < 0)) = pair_p P x y := by
    rw [pair_p, probLt, probEvent_eq_expectation]
    apply expectation_congr
    intro L
    simp [ind,D,gap]
  have hm : expectation P (fun L => ind (D L = -1)) = probAdj P y x := by
    rw [probAdj, probEvent_eq_expectation]
    apply expectation_congr
    intro L
    have he : D L = -1 ↔ rankOf L x = rankOf L y + 1 := by dsimp [D,gap]; omega
    simp only [ind, he]
  have hh : expectation P (fun L => ind (D L = 1)) = probAdj P x y := by
    rw [probAdj, probEvent_eq_expectation]
    apply expectation_congr
    intro L
    have he : D L = 1 ↔ rankOf L y = rankOf L x + 1 := by dsimp [D,gap]; omega
    simp only [ind, he]
  have pt (L : LinearExt P) : (D L : ℝ) =
      2 - 4 * ind (D L < 0) + max ((D L : ℝ) - 2) 0 - max (-(D L : ℝ) - 2) 0 +
      ind (D L = -1) - ind (D L = 1) := by
    have hn : D L ≠ 0 := gap_ne_zero L h.ne
    rcases lt_or_ge (D L) (-1) with h₁ | h₁
    · have h₂ : (D L : ℝ) ≤ -2 := by exact_mod_cast (show D L ≤ -2 by omega)
      simp only [ind, show D L < 0 by omega, show D L ≠ -1 by omega, show D L ≠ 1 by omega, ↓reduceIte,
        max_eq_left (show 0 ≤ -(D L : ℝ) - 2 by linarith),
        max_eq_right (show (D L : ℝ) - 2 ≤ 0 by linarith)]
      ring
    · by_cases hh₁ : D L = -1
      · norm_num [hh₁,ind]
      by_cases hh₂ : D L = 1
      · norm_num [hh₂,ind]
      have hh₃ : (2 : ℝ) ≤ D L := by exact_mod_cast (show 2 ≤ D L by omega)
      simp only [ind, hh₁, hh₂, show ¬ D L < 0 by omega, ↓reduceIte,
        max_eq_left (by linarith : 0 ≤ (D L : ℝ)-2),
        max_eq_right (by linarith : -(D L : ℝ)-2 ≤ 0)]
      ring
  have hh' := expectation_congr P pt
  simp only [expectation_sub, expectation_add, expectation_mul, expectation_const, hp, hm, hh,
    probAdj_symm h, add_sub_cancel_right] at hh'
  rw [meanRank_sub_eq_expectation]
  simpa only [pair_excess, pair_N, D, gap, Int.cast_sub, Int.cast_natCast] using hh'

/-- Paths remember the two swapped letters and the adjacency in the source word. -/
inductive SwapPath : LinearExt P → LinearExt P → Prop
  | nil (L : LinearExt P) : SwapPath L L
  | cons {L K : LinearExt P} {a b : P} (h : IsIncomp a b) (e : rankOf L b = rankOf L a + 1)
      (tail : SwapPath (L.swapAt h e) K) : SwapPath L K

theorem strictMono_fin_of_adjacent {n : ℕ} (f : Fin n → ℕ)
    (h : ∀ i j : Fin n, j.val = i.val + 1 → f i < f j) : StrictMono f := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n => exact Fin.strictMono_iff_lt_succ.mpr (fun i => h i.castSucc i.succ rfl)

theorem exists_adjacent_descent {L K : LinearExt P} (hne : L ≠ K) :
    ∃ a b : P, rankOf L b = rankOf L a + 1 ∧ rankOf K b < rankOf K a := by
  by_contra! hn
  have hm := strictMono_fin_of_adjacent (fun i => rankOf K (L.toEquiv i)) (by
    intro i j he
    have hi (t) : rankOf L (L.toEquiv t) = t.val := congrArg Fin.val (L.toEquiv.symm_apply_apply _)
    apply lt_of_le_of_ne
    · exact hn _ _ (by simpa only [hi] using he)
    · intro eq
      have q := congrArg Fin.val (L.toEquiv.injective (rankOf_injective K eq))
      omega)
  apply hne
  apply LinearExt.ext_before
  intro a b
  change L.toEquiv.symm a < L.toEquiv.symm b ↔ rankOf K a < rankOf K b
  simpa only [Equiv.apply_symm_apply] using (hm.lt_iff_lt (a := L.toEquiv.symm a) (b := L.toEquiv.symm b)).symm

def sortingPotential (L K : LinearExt P) : ℕ :=
  ∑ t, rankOf L t * (Fintype.card P - rankOf K t)

theorem sortingPotential_decreases (L K : LinearExt P) {a b : P} (h : IsIncomp a b)
    (e : rankOf L b = rankOf L a + 1) (hd : rankOf K b < rankOf K a) :
    sortingPotential (L.swapAt h e) K < sortingPotential L K := by
  classical
  let S := (univ : Finset P).erase a
  have hb : b ∈ S := mem_erase.mpr ⟨h.ne.symm,mem_univ _⟩
  have splitSum (f : P → ℕ) : ∑ t, f t = (∑ t ∈ S.erase b, f t) + f b + f a := by
    rw [sum_erase_add _ _ hb, sum_erase_add _ _ (mem_univ a)]
  unfold sortingPotential
  rw [splitSum, splitSum]
  have rest : (∑ t ∈ S.erase b, rankOf (L.swapAt h e) t * (Fintype.card P - rankOf K t)) =
      ∑ t ∈ S.erase b, rankOf L t * (Fintype.card P - rankOf K t) := by
    apply sum_congr rfl
    intro t ht
    obtain ⟨htb,hta⟩ := mem_erase.mp ht
    rw [LinearExt.rank_swapAt, Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hta).1 htb]
  rw [rest, LinearExt.rank_swapAt, LinearExt.rank_swapAt, Equiv.swap_apply_left, Equiv.swap_apply_right, e]
  simp only [Nat.add_mul, one_mul]
  have := rankOf_lt_card K a
  omega

theorem linearExt_swap_connected (L K : LinearExt P) : SwapPath L K := by
  generalize hn : sortingPotential L K = n
  induction n using Nat.strong_induction_on generalizing L with
  | h n ih =>
    by_cases e : L = K
    · subst L; exact SwapPath.nil K
    · obtain ⟨a,b,hab,hd⟩ := exists_adjacent_descent e
      have inc : IsIncomp a b := ⟨fun hl => hd.not_ge (K.mono _ _ hl), fun hl => by
        have hh : rankOf L b ≤ rankOf L a := L.mono _ _ hl
        omega⟩
      exact .cons inc hab (ih _ (hn ▸ sortingPotential_decreases L K inc hab hd) _ rfl)

theorem swap_gap_step (L : LinearExt P) {a b : P} (h : IsIncomp a b)
    (e : rankOf L b = rankOf L a + 1) (x y : P) (hg : 2 ≤ gap L x y) :
    gap L x y - 1 ≤ gap (L.swapAt h e) x y := by
  unfold gap at *
  simp only [LinearExt.rank_swapAt, Equiv.swap_apply_def]
  split_ifs <;> grind

theorem pair_c_connected {x y : P} (h : IsIncomp x y) {m : ℕ} (hm : 2 ≤ m)
    (hc : 0 < pair_c P x y m) : 0 < pair_c P x y (m-1) := by
  obtain ⟨L,hL⟩ := (probEvent_pos_iff P _).1 hc
  obtain ⟨K,hK⟩ := (probEvent_pos_iff P _).1 (probAdj_pos h)
  change gap L x y = (m : ℤ) at hL
  change rankOf K y = rankOf K x + 1 at hK
  have hK' : gap K x y ≤ (m : ℤ)-1 := by unfold gap; omega
  have path := linearExt_swap_connected L K
  have find (U V : LinearExt P) (p : SwapPath U V) :
      (m : ℤ) ≤ gap U x y → gap V x y ≤ (m : ℤ)-1 →
        ∃ T : LinearExt P, gap T x y = (m : ℤ)-1 := by
    induction p with
    | nil => omega
    | @cons U V a b inc he _ ih =>
      intro hu hv
      have ge := swap_gap_step U inc he x y (by omega)
      by_cases hn : (m : ℤ) ≤ gap (U.swapAt inc he) x y
      · exact ih hn hv
      · exact ⟨U.swapAt inc he,by omega⟩
  obtain ⟨T,hT⟩ := find L K path hL.ge hK'
  apply (probEvent_pos_iff P _).2
  exact ⟨T,by change gap T x y = ((m-1 : ℕ) : ℤ); omega⟩

theorem pair_b_connected {x y : P} (h : IsIncomp x y) {m : ℕ} (hm : 2 ≤ m) :
    0 < pair_b P x y m → 0 < pair_b P x y (m-1) := pair_c_connected h.symm hm

section ShortGaps

open scoped Classical in
theorem sum_events_unique {A : Type} [Fintype A] (E : A → LinearExt P → Prop)
    [∀ z, DecidablePred (E z)] (hu : ∀ L z t, E z L → E t L → z = t) :
    ∑ z, probEvent P (E z) = probEvent P (fun L => ∃ z, E z L) := by
  simp only [probEvent_eq_expectation, ← expectation_sum]
  apply expectation_congr
  intro L
  rw [sum_boole]
  by_cases h : ∃ z, E z L
  · obtain ⟨z,hz⟩ := h
    have he : univ.filter (fun t => E t L) = {z} := by
      ext t
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun ht => hu L t z ht hz,fun e => e.symm ▸ hz⟩
    simp [he,show ∃ t, E t L from ⟨z,hz⟩]
  · simp [show ∀ t, ¬ E t L by simpa using h]

theorem probEvent_slice_equiv (E F p q : LinearExt P → Prop)
    [DecidablePred E] [DecidablePred F] [DecidablePred p] [DecidablePred q]
    (e : {L // E L} ≃ {L // F L}) (h : ∀ L, p L.val ↔ q (e L).val) :
    probEvent P (fun L => E L ∧ p L) = probEvent P (fun L => F L ∧ q L) := by
  suffices hc : (univ.filter (fun L => E L ∧ p L)).card =
      (univ.filter (fun L => F L ∧ q L)).card by
    unfold probEvent
    rw [hc]
  refine card_bij' (fun L hL => (e ⟨L,(mem_filter.mp hL).2.1⟩).val)
    (fun L hL => (e.symm ⟨L,(mem_filter.mp hL).2.1⟩).val) ?_ ?_ ?_ ?_
  · intro L hL
    let T : {L // E L} := ⟨L,(mem_filter.mp hL).2.1⟩
    exact mem_filter.mpr ⟨mem_univ _,(e T).2,(h T).1 (mem_filter.mp hL).2.2⟩
  · intro L hL
    let T : {L // F L} := ⟨L,(mem_filter.mp hL).2.1⟩
    refine mem_filter.mpr ⟨mem_univ _,(e.symm T).2,(h (e.symm T)).2 ?_⟩
    rw [e.apply_symm_apply]
    exact (mem_filter.mp hL).2.2
  · intro L hL
    exact congrArg Subtype.val (e.symm_apply_apply ⟨L,(mem_filter.mp hL).2.1⟩)
  · intro L hL
    exact congrArg Subtype.val (e.apply_symm_apply ⟨L,(mem_filter.mp hL).2.1⟩)

def BlockThree (L : LinearExt P) (a b c : P) : Prop :=
  rankOf L b = rankOf L a + 1 ∧ rankOf L c = rankOf L b + 1

instance (L : LinearExt P) (a b c : P) : Decidable (BlockThree L a b c) :=
  inferInstanceAs (Decidable (_ ∧ _))

noncomputable def blockMass (a b c : P) : ℝ := probEvent P fun L => BlockThree L a b c

theorem blockMass_swap_left {a b c : P} (h : IsIncomp a b) (hc : c ≠ a) (hc' : c ≠ b) :
    blockMass a b c = blockMass b a c := by
  apply probEvent_slice_equiv _ _ _ _ (swapAdj h)
  intro L
  change rankOf L.1 c = rankOf L.1 b + 1 ↔
    rankOf (L.1.swapAt h L.2) c = rankOf (L.1.swapAt h L.2) a + 1
  simp only [LinearExt.rank_swapAt, Equiv.swap_apply_of_ne_of_ne hc hc', Equiv.swap_apply_left]

theorem blockMass_swap_right {a b c : P} (h : IsIncomp b c) (ha : a ≠ b) (ha' : a ≠ c) :
    blockMass a b c = blockMass a c b := by
  let E (L : LinearExt P) := rankOf L c = rankOf L b + 1
  let F (L : LinearExt P) := rankOf L b = rankOf L c + 1
  let p (L : LinearExt P) := rankOf L b = rankOf L a + 1
  let q (L : LinearExt P) := rankOf L c = rankOf L a + 1
  calc
    _ = probEvent P (fun L => E L ∧ p L) := probEvent_congr P (fun _ => and_comm)
    _ = probEvent P (fun L => F L ∧ q L) := by
      apply probEvent_slice_equiv E F p q (swapAdj h)
      intro L
      change rankOf L.1 b = rankOf L.1 a + 1 ↔
        rankOf (L.1.swapAt h L.2) c = rankOf (L.1.swapAt h L.2) a + 1
      simp only [LinearExt.rank_swapAt, Equiv.swap_apply_of_ne_of_ne ha ha', Equiv.swap_apply_right]
    _ = _ := probEvent_congr P (fun _ => and_comm)

theorem gap_two_eq_sum_blocks (x y : P) : pair_c P x y 2 = ∑ z, blockMass x z y := by
  classical
  unfold blockMass
  rw [sum_events_unique (fun z L => BlockThree L x z y)
    (fun L _ _ hz ht => rankOf_injective L (hz.1.trans ht.1.symm))]
  apply probEvent_congr
  intro L
  constructor
  · intro hg
    change (rankOf L y : ℤ) - rankOf L x = 2 at hg
    let i : Fin (Fintype.card P) := ⟨rankOf L x+1,by have := rankOf_lt_card L y; omega⟩
    have hi : rankOf L (L.toEquiv i) = rankOf L x + 1 := congrArg Fin.val (L.toEquiv.symm_apply_apply i)
    exact ⟨L.toEquiv i,hi,by omega⟩
  · rintro ⟨z,h₁,h₂⟩
    change (rankOf L y : ℤ) - rankOf L x = 2
    omega

/-- For one specified side of an unoriented block, a source contributes one
if its other endpoint is unavailable, and one half if both moves are legal. -/
noncomputable def moveShare (available other : Prop) (mass : ℝ) : ℝ := by
  classical
  exact if available then (if other then mass/2 else mass) else 0

theorem gap_two_weight_split {x y : P} (h : IsIncomp x y) (z : P) :
    let a := IsIncomp x z
    let b := IsIncomp y z
    let u := blockMass x z y
    let v := blockMass y z x
    let left := moveShare a b u + moveShare b a v
    let right := moveShare b a u + moveShare a b v
    left + right = u+v ∧ left ≤ blockMass z x y ∧ right ≤ blockMass x y z := by
  classical
  dsimp only
  have nonneg (a b c : P) : 0 ≤ blockMass a b c := probEvent_nonneg _ _
  have impossible (a b c : P) (hh : ∀ K : LinearExt P, ¬ BlockThree K a b c) :
      blockMass a b c = 0 :=
    (probEvent_congr P (fun K => iff_false_intro (hh K))).trans (probEvent_false P)
  have sameFirst (a b : P) : blockMass a a b = 0 :=
    impossible _ _ _ (fun _ e => (Nat.lt_succ_self _).ne e.1)
  have sameLast (a b : P) : blockMass a b b = 0 :=
    impossible _ _ _ (fun _ e => (Nat.lt_succ_self _).ne e.2)
  have zeroShare (a b : Prop) : moveShare a b 0 = 0 := by simp [moveShare]
  by_cases ez : z = x ∨ z = y
  · rcases ez with ez | ez <;> subst z <;> simp [sameFirst,sameLast,zeroShare,nonneg]
  have zx : z ≠ x := fun e => ez (Or.inl e)
  have zy : z ≠ y := fun e => ez (Or.inr e)
  have X (hx : IsIncomp x z) :
      blockMass x z y = blockMass z x y ∧ blockMass y z x = blockMass x y z :=
    ⟨blockMass_swap_left hx h.ne.symm zy.symm,
      (blockMass_swap_right hx.symm zy.symm h.ne.symm).trans (blockMass_swap_left h.symm zy zx)⟩
  have Y (hy : IsIncomp y z) :
      blockMass y z x = blockMass z x y ∧ blockMass x z y = blockMass x y z :=
    ⟨(blockMass_swap_left hy h.ne zx.symm).trans (blockMass_swap_right h.symm zy zx),
      blockMass_swap_right hy.symm zx.symm h.ne⟩
  by_cases hx : IsIncomp x z <;> by_cases hy : IsIncomp y z
  · obtain ⟨h₁,h₂⟩ := X hx
    obtain ⟨h₃,h₄⟩ := Y hy
    simp only [moveShare,hx,hy,↓reduceIte]
    exact ⟨by linarith,by linarith,by linarith⟩
  · simp [moveShare,hx,hy,(X hx).1,(X hx).2]
  · simp [moveShare,hx,hy,(Y hy).1,(Y hy).2,add_comm]
  · have noMiddle (a b : P) (inc : IsIncomp a b) (ha : ¬ IsIncomp a z) (hb : ¬ IsIncomp b z) :
        blockMass a z b = 0 := by
      apply impossible
      intro K hk
      obtain ⟨e,f⟩ := hk
      have az : a ≤ z := by
        by_contra hn
        exact ha ⟨hn,fun he => by have hh : rankOf K z ≤ rankOf K a := K.mono _ _ he; omega⟩
      have zb : z ≤ b := by
        by_contra hn
        exact hb ⟨fun he => by have hh : rankOf K b ≤ rankOf K z := K.mono _ _ he; omega,hn⟩
      exact inc.1 (az.trans zb)
    simp [moveShare,hx,hy,noMiddle x y h hx hy,noMiddle y x h.symm hy hx,nonneg]

theorem pair_gap_two {x y : P} (h : IsIncomp x y) :
    pair_c P x y 2 + pair_b P x y 2 ≤ 2 * pair_beta P x y := by
  classical
  change pair_c P x y 2 + pair_c P y x 2 ≤ _
  rw [gap_two_eq_sum_blocks, gap_two_eq_sum_blocks, ← sum_add_distrib]
  have capacity (z : P) : blockMass x z y + blockMass y z x ≤ blockMass z x y + blockMass x y z := by
    obtain ⟨mass,left,right⟩ := gap_two_weight_split h z
    exact mass.symm.le.trans (add_le_add left right)
  refine (sum_le_sum (fun z _ => capacity z)).trans ?_
  rw [sum_add_distrib]
  have hl : ∑ z, blockMass z x y ≤ pair_beta P x y := by
    unfold blockMass
    rw [sum_events_unique (fun z L => BlockThree L z x y)
      (fun L _ _ hz ht => rankOf_injective L (Nat.add_right_cancel (hz.1.symm.trans ht.1)))]
    exact probEvent_mono P (fun _ ⟨_,_,e⟩ => e)
  have hr : ∑ z, blockMass x y z ≤ pair_beta P x y := by
    unfold blockMass
    rw [sum_events_unique (fun z L => BlockThree L x y z)
      (fun L _ _ hz ht => rankOf_injective L (hz.2.trans ht.2.symm))]
    exact probEvent_mono P (fun _ ⟨_,e,_⟩ => e)
  linarith

end ShortGaps

namespace GapSequence

/-- A one-sided finite mass sequence, indexed starting with the unit gap. -/
theorem ratio_antitone (b : ℕ → ℝ) (hn : ∀ k, 0 ≤ b k)
    (hc : ∀ k, 0 < b (k+1) → 0 < b k) (hl : ∀ k, b k * b (k+2) ≤ b (k+1)^2) :
    Antitone (fun k => b (k+1)/b k) := by
  apply antitone_nat_of_succ_le
  intro k
  by_cases h : 0 < b (k+1)
  · apply (div_le_div_iff₀ h (hc k h)).2
    nlinarith [hl k]
  · have hz := le_antisymm (le_of_not_gt h) (hn (k+1))
    simp [hz]

theorem ratio_mul (b : ℕ → ℝ) (hn : ∀ k, 0 ≤ b k) (hc : ∀ k, 0 < b (k+1) → 0 < b k) (k : ℕ) :
    b (k+1) / b k * b k = b (k+1) := by
  by_cases h : b k = 0
  · have hz : b (k+1) = 0 := by
      apply le_antisymm _ (hn _)
      by_contra! h'
      exact (hc k h').ne' h
    simp [hz]
  · exact div_mul_cancel₀ _ h

theorem cross_shift (b : ℕ → ℝ) (hn : ∀ k, 0 ≤ b k)
    (hc : ∀ k, 0 < b (k+1) → 0 < b k) (hl : ∀ k, b k * b (k+2) ≤ b (k+1)^2)
    (k j : ℕ) : b 0 * b (k+j) ≤ b k * b j := by
  induction j with
  | zero => simp [mul_comm]
  | succ j ih =>
    have rr := ratio_antitone b hn hc hl (show j ≤ k+j by omega)
    have h₁ := mul_le_mul_of_nonneg_right rr (mul_nonneg (hn 0) (hn (k+j)))
    have h₂ := mul_le_mul_of_nonneg_left ih (div_nonneg (hn (j+1)) (hn j))
    calc
      _ = b 0 * b (k+j+1) := congrArg (fun n => b 0 * b n) (by omega)
      _ = (b (k+j+1)/b (k+j)) * (b 0*b (k+j)) := by rw [mul_left_comm,ratio_mul b hn hc]
      _ ≤ _ := h₁.trans h₂
      _ = _ := by rw [mul_left_comm,ratio_mul b hn hc]

theorem geometric_mass (b : ℕ → ℝ) (hn : ∀ k, 0 ≤ b k)
    (hc : ∀ k, 0 < b (k+1) → 0 < b k) (hl : ∀ k, b k * b (k+2) ≤ b (k+1)^2)
    {q : ℝ} (hq : 0 ≤ q) (h₁ : b 1 ≤ q*b 0) (k : ℕ) : b k ≤ b 0 * q^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hbase : b 1/b 0 ≤ q := by
      by_cases hp : 0 < b 0
      · exact (div_le_iff₀ hp).2 h₁
      · simp [le_antisymm (le_of_not_gt hp) (hn 0), hq]
    have hr := (ratio_antitone b hn hc hl (Nat.zero_le k)).trans hbase
    calc
      b (k+1) = (b (k+1)/b k)*b k := (ratio_mul b hn hc k).symm
      _ ≤ q*(b 0*q^k) := mul_le_mul hr ih (hn k) hq
      _ = _ := by rw [pow_succ]; ring

end GapSequence

theorem posTail_zero (x y : P) : posTail P x y 0 = probLt P x y :=
  probEvent_congr P fun L => by
    change (0 : ℤ) < (rankOf L y : ℤ) - rankOf L x ↔ rankOf L x < rankOf L y
    omega

theorem posTail_cutoff (x y : P) {k : ℕ} (hk : Fintype.card P ≤ k) : posTail P x y k = 0 := by
  rw [← probEvent_false P]
  apply probEvent_congr
  intro L
  have := rankOf_lt_card L y
  apply iff_false_intro
  change ¬ (k : ℤ) < (rankOf L y : ℤ) - rankOf L x
  omega

theorem posTail_step (x y : P) (k : ℕ) :
    posTail P x y k = pair_c P x y (k+1) + posTail P x y (k+1) := by
  let E (L : LinearExt P) := gap L x y = ((k+1 : ℕ) : ℤ)
  let T (L : LinearExt P) := ((k+1 : ℕ) : ℤ) < gap L x y
  calc
    _ = probEvent P (fun L => E L ∨ T L) := probEvent_congr P fun L => by
      change (k : ℤ) < gap L x y ↔
        gap L x y = ((k+1 : ℕ) : ℤ) ∨ ((k+1 : ℕ) : ℤ) < gap L x y
      omega
    _ = _ := probEvent_disjoint_union P E T (fun _ he ht => (ne_of_gt ht) he)

theorem posTail_partial (x y : P) (k n : ℕ) : posTail P x y k =
    (∑ j ∈ range n, pair_c P x y (k+j+1)) + posTail P x y (k+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = _ := ih
      _ = _ := by
        rw [posTail_step x y (k+n),sum_range_succ]
        exact (add_assoc _ _ _).symm

theorem tail_moment (x y : P) (k n : ℕ) (hn : Fintype.card P ≤ k+n) :
    expectation P (fun L => max ((gap L x y : ℝ) - k) 0) =
      ∑ j ∈ range n, posTail P x y (k+j) := by
  simp only [posTail, probEvent_eq_expectation, ← expectation_sum]
  apply expectation_congr
  intro L
  let d := (gap L x y - k).toNat
  have hg : gap L x y < Fintype.card P := by have := rankOf_lt_card L y; unfold gap; omega
  have hd : d ≤ n := by dsimp [d]; omega
  have filt : (range n).filter (fun j : ℕ => ((k+j : ℕ) : ℤ) < gap L x y) = range d := by
    ext j
    simp only [mem_filter,mem_range]
    dsimp [d] at *
    omega
  rw [sum_boole, filt, card_range]
  by_cases hh : (k : ℤ) ≤ gap L x y
  · have he : (d : ℤ) = gap L x y - k := by dsimp [d]; omega
    have he' : (d : ℝ) = (gap L x y : ℝ) - k := by exact_mod_cast he
    rw [← he',max_eq_left (Nat.cast_nonneg _)]
  · have he : d = 0 := by dsimp [d]; omega
    have he' : (gap L x y : ℝ) ≤ k := by exact_mod_cast (le_of_not_ge hh)
    simp [he,max_eq_right (sub_nonpos.mpr he')]

theorem posTail_sum_le_moment (x y : P) (k n : ℕ) :
    (∑ j ∈ range n, posTail P x y (k+j)) ≤ expectation P (fun L => max ((gap L x y : ℝ)-k) 0) := by
  rw [tail_moment x y k (n+Fintype.card P) (by omega), sum_range_add]
  exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => probEvent_nonneg _ _))

theorem pair_c_properties (facts : ClassicalOrderPolytopeFacts) {x y : P} (h : IsIncomp x y) :
    let b := fun k => pair_c P x y (k+1)
    (∀ k, 0 ≤ b k) ∧ (∀ k, 0 < b (k+1) → 0 < b k) ∧
      ∀ k, b k * b (k+2) ≤ b (k+1)^2 := by
  refine ⟨fun _ => probEvent_nonneg _ _, fun k he => ?_, fun k => ?_⟩
  · exact pair_c_connected h (m := k+1+1) (by omega) he
  · have lc := facts.kahn_saks_log_concave P x y h (k+2) (by omega)
    rw [show k+2-1 = k+1 by omega] at lc
    exact lc

theorem negative_hazard (facts : ClassicalOrderPolytopeFacts) {x y : P} (h : IsIncomp x y) (k : ℕ) :
    pair_beta P x y * posTail P y x k ≤ pair_p P x y * pair_b P x y (k+1) := by
  let n := Fintype.card P
  let b (j : ℕ) := pair_c P y x (j+1)
  obtain ⟨hn,hc,hl⟩ := pair_c_properties facts h.symm
  have tail (i : ℕ) : posTail P y x i = ∑ j ∈ range n, b (i+j) := by
    simpa only [posTail_cutoff y x (show Fintype.card P ≤ i+n by dsimp [n]; omega), add_zero]
      using posTail_partial y x i n
  have p0 : pair_p P x y = posTail P y x 0 := (posTail_zero y x).symm
  rw [← pair_b_one h, p0, tail k, tail 0, mul_sum, sum_mul]
  apply sum_le_sum
  intro j _
  change b 0 * b (k+j) ≤ b (0+j) * b k
  rw [Nat.zero_add,mul_comm (b j) (b k)]
  exact GapSequence.cross_shift b hn hc hl k j

theorem negative_tail_step (facts : ClassicalOrderPolytopeFacts) {x y : P} (h : IsIncomp x y)
    (k : ℕ) : posTail P y x (k+1) ≤ pair_s P x y * posTail P y x k := by
  have H := negative_hazard facts h k
  have he := posTail_step y x k
  change _ = pair_b P x y (k+1) + _ at he
  rw [show pair_b P x y (k+1) = posTail P y x k - posTail P y x (k+1) by linarith] at H
  rw [pair_s_eq_div h,div_mul_eq_mul_div]
  apply (le_div_iff₀ (pair_p_pos h)).2
  nlinarith only [H]

theorem negative_tail_geometric (facts : ClassicalOrderPolytopeFacts) {x y : P} (h : IsIncomp x y)
    (k : ℕ) : posTail P y x k ≤ pair_p P x y * pair_s P x y ^ k := by
  induction k with
  | zero => simp [posTail_zero, pair_p]
  | succ k ih =>
    refine (negative_tail_step facts h k).trans ?_
    rw [pow_succ, ← mul_assoc, mul_comm _ (pair_s P x y)]
    exact mul_le_mul_of_nonneg_left ih (pair_s_range h).1

theorem pair_b_two_lower (facts : ClassicalOrderPolytopeFacts) {x y : P} (h : IsIncomp x y) :
    pair_s P x y * pair_beta P x y ≤ pair_b P x y 2 := by
  have H := negative_hazard facts h 1
  have he := posTail_step y x 0
  rw [posTail_zero] at he
  change pair_p P x y = pair_b P x y 1 + posTail P y x 1 at he
  rw [pair_b_one h] at he
  rw [show posTail P y x 1 = pair_p P x y - pair_beta P x y by linarith] at H
  rw [pair_s_eq_div h,div_mul_eq_mul_div]
  apply (div_le_iff₀ (pair_p_pos h)).2
  nlinarith only [H]

theorem geometric_sum_bound {s : ℝ} (hs : 0 ≤ s) (h₁ : s < 1) (n : ℕ) :
    (∑ j ∈ range n, s^j) ≤ 1/(1-s) := by
  have h (m : ℕ) : (∑ j ∈ range m, s^j) * (1-s) = 1-s^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,add_mul,ih,pow_succ]; ring
  exact (le_div_iff₀ (sub_pos.mpr h₁)).2 ((h n).le.trans (sub_le_self _ (pow_nonneg hs _)))

theorem negative_moment_bound (facts : ClassicalOrderPolytopeFacts) {x y : P} (h : IsIncomp x y)
    (k : ℕ) : expectation P (fun L => max ((gap L y x : ℝ) - k) 0) ≤
      pair_p P x y * pair_s P x y^k / (1-pair_s P x y) := by
  let s := pair_s P x y
  let p := pair_p P x y
  let n := Fintype.card P
  rw [tail_moment y x k n (by dsimp [n]; omega)]
  change (∑ j ∈ range n, posTail P y x (k+j)) ≤ p*s^k/(1-s)
  calc
    _ ≤ ∑ j ∈ range n, p*s^(k+j) := sum_le_sum (fun j _ => negative_tail_geometric facts h _)
    _ = p*s^k * ∑ j ∈ range n, s^j := by simp only [pow_add, mul_assoc, mul_sum]
    _ ≤ _ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (geometric_sum_bound (pair_s_range h).1 (pair_s_range h).2 n)
        (mul_nonneg (pair_p_pos h).le (pow_nonneg (pair_s_range h).1 _))

theorem pair_N_bound (facts : ClassicalOrderPolytopeFacts) {x y : P} (h : IsIncomp x y) :
    pair_N P x y ≤ pair_p P x y * pair_s P x y^2 / (1-pair_s P x y) := by
  have eq (L : LinearExt P) : -(gap L x y : ℝ) = (gap L y x : ℝ) := by simp [gap]
  simpa only [pair_N, eq, Nat.cast_ofNat] using negative_moment_bound facts h 2

theorem pair_negMean_bound (facts : ClassicalOrderPolytopeFacts) {x y : P} (h : IsIncomp x y) :
    pair_negMean P x y ≤ pair_p P x y^2 / pair_beta P x y := by
  have eq (L : LinearExt P) : -(gap L x y : ℝ) = (gap L y x : ℝ) := by simp [gap]
  have H := negative_moment_bound facts h 0
  simp only [Nat.cast_zero,sub_zero,pow_zero,mul_one] at H
  unfold pair_negMean
  simp only [eq]
  refine H.trans_eq ?_
  rw [pair_s,sub_sub_cancel,div_div_eq_mul_div,pow_two]

theorem positive_mass_bound (facts : ClassicalOrderPolytopeFacts) {x y : P} (h : IsIncomp x y)
    {m : ℕ} (hm : 1 ≤ m) : pair_c P x y m ≤ pair_beta P x y * (2-pair_s P x y)^(m-1) := by
  obtain ⟨hn,hc,hl⟩ := pair_c_properties facts h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hh : pair_c P x y 2 ≤ (2-pair_s P x y) * pair_c P x y 1 := by
    rw [pair_c_one]
    nlinarith [pair_gap_two h, pair_b_two_lower facts h]
  have H : pair_c P x y (k+1) ≤ pair_c P x y 1 * (2-pair_s P x y)^k :=
    GapSequence.geometric_mass (fun j => pair_c P x y (j+1)) hn hc hl
      (show 0 ≤ 2-pair_s P x y by linarith [(pair_s_range h).2]) hh k
  rw [pair_c_one] at H
  exact H

theorem positive_tail_bound (facts : ClassicalOrderPolytopeFacts) {x y : P} (h : IsIncomp x y)
    (m : ℕ) : 1 - pair_p P x y * (2-pair_s P x y)^m ≤ posTail P x y m := by
  induction m with
  | zero =>
    rw [posTail_zero,pow_zero,mul_one,pair_p]
    linarith only [probLt_add_symm P h.ne]
  | succ m ih =>
    have he := posTail_step x y m
    have hm := positive_mass_bound facts h (m := m+1) (by omega)
    rw [Nat.add_sub_cancel, pair_beta_eq h] at hm
    rw [pow_succ]
    nlinarith

section Moves

def CanSlide (L : LinearExt P) (x : P) (d : ℤ) : Prop :=
  ∃ t, (rankOf L t : ℤ) = rankOf L x + d ∧ IsIncomp x t

def Slides (L K : LinearExt P) (x : P) (d : ℤ) : Prop :=
  ∃ t, (rankOf L t : ℤ) = rankOf L x + d ∧ IsIncomp x t ∧
    ∀ z, rankOf K z = rankOf L (Equiv.swap x t z)

theorem Slides.can {L K : LinearExt P} {x : P} {d : ℤ} (h : Slides L K x d) : CanSlide L x d := by
  obtain ⟨t,e,i,_⟩ := h
  exact ⟨t,e,i⟩

theorem Slides.rev {L K : LinearExt P} {x : P} {d : ℤ} (h : Slides L K x d) : Slides K L x (-d) := by
  obtain ⟨t,e,inc,hr⟩ := h
  refine ⟨t,?_,inc,fun z => by rw [hr,Equiv.swap_apply_self]⟩
  rw [hr,hr,Equiv.swap_apply_left,Equiv.swap_apply_right]
  omega

theorem Slides.unique {L K V : LinearExt P} {x : P} {d : ℤ} (h : Slides L K x d)
    (g : Slides L V x d) : K = V := by
  obtain ⟨t,e,_,hr⟩ := h
  obtain ⟨s,e',_,hr'⟩ := g
  obtain rfl : s = t := rankOf_injective L (by omega)
  exact LinearExt.ext_rank fun z => (hr z).trans (hr' z).symm

theorem CanSlide.exists {L : LinearExt P} {x : P} {d : ℤ} (h : CanSlide L x d) (hd : d = 1 ∨ d = -1) :
    ∃ K, Slides L K x d := by
  obtain ⟨t,e,inc⟩ := h
  rcases hd with rfl | rfl
  · have he : rankOf L t = rankOf L x + 1 := by omega
    exact ⟨L.swapAt inc he,t,e,inc,fun z => LinearExt.rank_swapAt L inc he z⟩
  · have he : rankOf L x = rankOf L t + 1 := by omega
    exact ⟨L.swapAt inc.symm he,t,e,inc,fun z => by rw [LinearExt.rank_swapAt,Equiv.swap_comm]⟩

theorem Slides.moved {L K : LinearExt P} {x : P} {d : ℤ} (h : Slides L K x d) :
    (rankOf K x : ℤ) = rankOf L x + d := by
  obtain ⟨t,e,_,hr⟩ := h
  simpa only [hr,Equiv.swap_apply_left] using e

theorem Slides.fixed {L K : LinearExt P} {x : P} {d : ℤ} (h : Slides L K x d)
    {z : P} (h₁ : z ≠ x) (h₂ : (rankOf L z : ℤ) ≠ rankOf L x + d) : rankOf K z = rankOf L z := by
  obtain ⟨t,e,_,hr⟩ := h
  exact (hr z).trans (congrArg (rankOf L) (Equiv.swap_apply_of_ne_of_ne h₁ (fun hz => h₂ (hz.symm ▸ e))))

theorem Slides.gap_left {L K : LinearExt P} {x y : P} {d : ℤ} (h : Slides L K x d)
    (h₀ : gap L x y ≠ 0) (hg : gap L x y ≠ d) : gap K x y = gap L x y - d := by
  have hy : y ≠ x := fun e => h₀ (by simp [gap,e])
  have hfix := h.fixed hy (by unfold gap at hg; omega)
  have := h.moved
  unfold gap
  omega

theorem gap_swap (L : LinearExt P) (x y : P) : gap L y x = -gap L x y := by unfold gap; ring

theorem Slides.far_slide {L K : LinearExt P} {x y : P} {d d' : ℤ} (h : Slides L K x d)
    (g : CanSlide L y d') (h₁ : gap L x y ≠ 0) (h₂ : gap L x y ≠ d)
    (h₃ : gap L x y + d' ≠ 0) (h₄ : gap L x y + d' ≠ d) : CanSlide K y d' := by
  obtain ⟨t,ht,inc⟩ := g
  unfold gap at *
  have hty : t ≠ x := fun e => h₃ (by rw [e] at ht; omega)
  have hyx : y ≠ x := fun e => h₁ (by rw [e]; omega)
  exact ⟨t,by rw [h.fixed hty (by omega), h.fixed hyx (by omega)]; exact ht,inc⟩

theorem probEvent_injection {E F : LinearExt P → Prop} [DecidablePred E] [DecidablePred F]
    (f : {L // E L} → {L // F L}) (hi : Function.Injective f) : probEvent P E ≤ probEvent P F := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (by simpa only [Fintype.card_subtype] using Fintype.card_le_of_injective f hi :
    (univ.filter E).card ≤ (univ.filter F).card)

open scoped Classical in
theorem slide_mass {x y : P} {d m : ℤ} (hd : d = 1 ∨ d = -1) (hm : m ≠ 0) (hm' : m ≠ d) :
    probEvent P (fun L => gap L x y = m ∧ CanSlide L x d) =
      probEvent P (fun L => gap L x y = m-d ∧ CanSlide L x (-d)) := by
  have inject (d m : ℤ) (hd : d = 1 ∨ d = -1) (hm : m ≠ 0) (hm' : m ≠ d) :
      probEvent P (fun L => gap L x y = m ∧ CanSlide L x d) ≤
        probEvent P (fun L => gap L x y = m-d ∧ CanSlide L x (-d)) := by
    let step (u : {L : LinearExt P // gap L x y = m ∧ CanSlide L x d}) := (u.2.2.exists hd).choose
    have spec (u) : Slides u.val (step u) x d := (u.2.2.exists hd).choose_spec
    apply probEvent_injection (fun u => ⟨step u,
      ((spec u).gap_left (u.2.1.symm ▸ hm) (u.2.1.symm ▸ hm')).trans (by rw [u.2.1]),(spec u).rev.can⟩)
    intro u v e
    have eq : step u = step v := congrArg Subtype.val e
    exact Subtype.ext ((spec u).rev.unique (eq.symm ▸ (spec v).rev))
  refine le_antisymm (inject d m hd hm hm') ?_
  simpa using inject (-d) (m-d) (by omega) (by omega) (by omega)

open scoped Classical in
theorem double_slide_bound {x y : P} {k : ℤ} (hk : 0 < k) :
    probEvent P (fun L => gap L x y = k ∧ CanSlide L x (-1) ∧ CanSlide L y 1) ≤
      probEvent P (fun L => gap L x y = k+2) := by
  let A := {L : LinearExt P // gap L x y = k ∧ CanSlide L x (-1) ∧ CanSlide L y 1}
  let first (u : A) := (u.2.2.1.exists (Or.inr rfl)).choose
  have h₁ (u : A) : Slides u.val (first u) x (-1) := (u.2.2.1.exists (Or.inr rfl)).choose_spec
  have can (u : A) : CanSlide (first u) y 1 :=
    (h₁ u).far_slide u.2.2.2 (by rw [u.2.1]; omega) (by rw [u.2.1]; omega)
      (by rw [u.2.1]; omega) (by rw [u.2.1]; omega)
  let second (u : A) := ((can u).exists (Or.inl rfl)).choose
  have h₂ (u : A) : Slides (first u) (second u) y 1 := ((can u).exists (Or.inl rfl)).choose_spec
  have ge (u : A) : gap (second u) x y = k+2 := by
    have e := (h₁ u).gap_left (y := y) (by rw [u.2.1]; omega) (by rw [u.2.1]; omega)
    rw [u.2.1] at e
    have f := (h₂ u).gap_left (y := x) (by rw [gap_swap,e]; omega) (by rw [gap_swap,e]; omega)
    rw [gap_swap (second u),gap_swap (first u)] at f
    omega
  apply probEvent_injection (fun u : A => ⟨second u,ge u⟩)
  intro u v e
  have eq : second u = second v := congrArg Subtype.val e
  have eq' := (h₂ u).rev.unique (eq.symm ▸ (h₂ v).rev)
  exact Subtype.ext ((h₁ u).rev.unique (eq'.symm ▸ (h₁ v).rev))

/-- Fixed outside ranks, with precisely the open interval erased. -/
def windowCode (L : LinearExt P) (x y t : P) : Option ℕ :=
  if rankOf L x < rankOf L t ∧ rankOf L t < rankOf L y then none else some (rankOf L t)

def windowSet (L : LinearExt P) (x y : P) : Finset P :=
  univ.filter fun t => rankOf L x < rankOf L t ∧ rankOf L t < rankOf L y

theorem window_card (L : LinearExt P) (x y : P) :
    (windowSet L x y).card = rankOf L y - rankOf L x - 1 := by
  let e := L.toEquiv.symm
  have hh := card_filter_equiv e (fun t => rankOf L x < rankOf L t ∧ rankOf L t < rankOf L y)
    (fun i : Fin (Fintype.card P) => L.toEquiv.symm x < i ∧ i < L.toEquiv.symm y) (fun _ => Iff.rfl)
  have f : univ.filter (fun i : Fin (Fintype.card P) => L.toEquiv.symm x < i ∧ i < L.toEquiv.symm y) =
      Ioo (L.toEquiv.symm x) (L.toEquiv.symm y) := by ext; simp
  rw [f,Fin.card_Ioo] at hh
  exact hh

section Window
variable (L : LinearExt P) (x y : P)
local notation "W" => windowSet L x y
local notation "R" => {t : P // t ∈ W}

def fillKey (A : LinearExt R) (t : P) : ℕ :=
  if ht : t ∈ W then rankOf L x + 1 + rankOf A ⟨t,ht⟩ else rankOf L t

theorem fillKey_in (A : LinearExt R) {t : P} (ht : t ∈ W) :
    fillKey L x y A t = rankOf L x + 1 + rankOf A ⟨t,ht⟩ := by simp [fillKey,ht]

theorem fillKey_out (A : LinearExt R) {t : P} (ht : t ∉ W) :
    fillKey L x y A t = rankOf L t := by simp [fillKey,ht]

theorem outside_window {t : P} (ht : t ∉ W) :
    ¬ (rankOf L x < rankOf L t ∧ rankOf L t < rankOf L y) :=
  fun h => ht (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem fillKey_between (A : LinearExt R) {t : P} (ht : t ∈ W) :
    rankOf L x < fillKey L x y A t ∧ fillKey L x y A t < rankOf L y := by
  have hk := rankOf_lt_card A ⟨t,ht⟩
  rw [Fintype.card_coe,window_card L x y] at hk
  simp only [fillKey, ht, ↓reduceDIte]
  omega

noncomputable def fillWindow (A : LinearExt R) : LinearExt P := by
  refine LinearExt.ofRanks (fillKey L x y A) ?_ ?_ ?_
  · intro t
    by_cases ht : t ∈ W
    · exact (fillKey_between L x y A ht).2.trans (rankOf_lt_card L y)
    · simpa [fillKey,ht] using rankOf_lt_card L t
  · intro t u he
    by_cases ht : t ∈ W <;> by_cases hu : u ∈ W
    · simp only [fillKey,ht,hu,↓reduceDIte,Nat.add_left_cancel_iff] at he
      exact congrArg Subtype.val (rankOf_injective A he)
    · have := fillKey_between L x y A ht
      rw [fillKey_out L x y A hu] at he
      have := outside_window L x y hu
      omega
    · have := fillKey_between L x y A hu
      rw [fillKey_out L x y A ht] at he
      have := outside_window L x y ht
      omega
    · exact rankOf_injective L (by simpa [fillKey,ht,hu] using he)
  · intro t u htu
    have hh := rankOf_strictMono L htu
    by_cases ht : t ∈ W <;> by_cases hu : u ∈ W
    · exact (by simpa [fillKey,ht,hu] using
        (rankOf_strictMono A (show (⟨t,ht⟩ : R) < ⟨u,hu⟩ from htu)))
    · obtain ⟨h₁,h₂⟩ := (mem_filter.mp ht).2
      have := fillKey_between L x y A ht
      have := outside_window L x y hu
      rw [fillKey_out L x y A hu]
      omega
    · obtain ⟨h₁,h₂⟩ := (mem_filter.mp hu).2
      have := fillKey_between L x y A hu
      have := outside_window L x y ht
      rw [fillKey_out L x y A ht]
      omega
    · simpa [fillKey,ht,hu] using hh

theorem window_code_fill (A : LinearExt R) : windowCode (fillWindow L x y A) x y = windowCode L x y := by
  have h₁ : x ∉ W := by simp [windowSet]
  have h₂ : y ∉ W := by simp [windowSet]
  funext t
  change (if fillKey L x y A x < fillKey L x y A t ∧ fillKey L x y A t < fillKey L x y A y
    then none else some (fillKey L x y A t)) = _
  rw [fillKey_out L x y A h₁,fillKey_out L x y A h₂]
  by_cases ht : t ∈ W
  · have h₃ := fillKey_between L x y A ht
    have h₄ := (mem_filter.mp ht).2
    simp [windowCode,h₃,h₄]
  · simp only [fillKey_out L x y A ht,windowCode]

noncomputable def windowRestrict (K : LinearExt P) : LinearExt R :=
  K.restrict Subtype.val Subtype.val_injective (Subtype.strictMono_coe (· ∈ W))

theorem windowRestrict_before (K : LinearExt P) (a b : R) :
    rankOf (windowRestrict L x y K) a < rankOf (windowRestrict L x y K) b ↔
      rankOf K a.val < rankOf K b.val :=
  LinearExt.restrict_before K Subtype.val Subtype.val_injective (Subtype.strictMono_coe (· ∈ W)) a b

noncomputable def windowFactor : {K : LinearExt P // windowCode K x y = windowCode L x y} ≃ LinearExt R where
  toFun K := windowRestrict L x y K.val
  invFun A := ⟨fillWindow L x y A,window_code_fill L x y A⟩
  left_inv K := by
    apply Subtype.ext
    apply LinearExt.ext_before
    intro a b
    have eq (t) := congrFun K.2 t
    have ex : rankOf K.1 x = rankOf L x := by simpa [windowCode] using eq x
    have ey : rankOf K.1 y = rankOf L y := by simpa [windowCode] using eq y
    have inside (t) (ht : t ∈ W) : rankOf L x < rankOf K.1 t ∧ rankOf K.1 t < rankOf L y := by
      have hh := (mem_filter.mp ht).2
      by_contra he
      have e := eq t
      simp [windowCode,ex,ey,hh,he] at e
    have outside (t) (ht : t ∉ W) : rankOf K.1 t = rankOf L t := by
      have hh := outside_window L x y ht
      have e := eq t
      by_cases hk : rankOf K.1 x < rankOf K.1 t ∧ rankOf K.1 t < rankOf K.1 y
      · simp [windowCode,hh,hk] at e
      · simpa [windowCode,hh,hk] using e
    let A := windowRestrict L x y K.val
    change fillKey L x y A a < fillKey L x y A b ↔ rankOf K.val a < rankOf K.val b
    by_cases ha : a ∈ W <;> by_cases hb : b ∈ W
    · rw [fillKey_in L x y A ha,fillKey_in L x y A hb,Nat.add_lt_add_iff_left]
      exact windowRestrict_before L x y K.val ⟨a,ha⟩ ⟨b,hb⟩
    · have := fillKey_between L x y A ha
      have := inside a ha
      have := outside b hb
      have : ¬(rankOf L x < rankOf L b ∧ rankOf L b < rankOf L y) := fun h => hb (mem_filter.mpr ⟨mem_univ _,h⟩)
      rw [fillKey_out L x y A hb]
      omega
    · have := fillKey_between L x y A hb
      have := inside b hb
      have := outside a ha
      have : ¬(rankOf L x < rankOf L a ∧ rankOf L a < rankOf L y) := fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩)
      rw [fillKey_out L x y A ha]
      omega
    · simp [fillKey,ha,hb,outside a ha,outside b hb]
  right_inv A := by
    apply LinearExt.ext_before
    intro a b
    refine (windowRestrict_before L x y (fillWindow L x y A) a b).trans ?_
    change fillKey L x y A a.val < fillKey L x y A b.val ↔ rankOf A a < rankOf A b
    rw [fillKey_in L x y A a.property,fillKey_in L x y A b.property,Nat.add_lt_add_iff_left]

end Window

open scoped Classical in
theorem window_moves (facts : ClassicalOrderPolytopeFacts) {x y : P} (h : IsIncomp x y)
    (L : LinearExt P) (hg : 2 ≤ gap L x y) :
    let R := {z // z ∈ windowSet L x y}
    1 ≤ probEvent R (fun A => CanSlide (fillWindow L x y A) x 1) +
      probEvent R (fun A => CanSlide (fillWindow L x y A) y (-1)) := by
  let W := windowSet L x y
  let R := {z : P // z ∈ W}
  have hc := window_card L x y
  have hpos : 0 < Fintype.card R := by
    change 0 < Fintype.card ↥W
    rw [Fintype.card_coe,show W.card = _ from hc]
    unfold gap at hg
    omega
  let : Nonempty R := Fintype.card_pos_iff.mp hpos
  let I := univ.filter (fun z : R => ¬ x ≤ z.val)
  let V := univ.filter (fun z : R => z.val ≤ y)
  have hi : IsIdeal I := by
    intro a b hb hab
    exact mem_filter.mpr ⟨mem_univ _,fun hxa => (mem_filter.mp hb).2 (hxa.trans hab)⟩
  have hv : IsIdeal V := by
    intro a b hb hab
    exact mem_filter.mpr ⟨mem_univ _,(show a.val ≤ b.val from hab).trans (mem_filter.mp hb).2⟩
  have sub : V ⊆ I := by
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _, fun e => h.1 (e.trans (mem_filter.mp ht).2)⟩
  let first (A : LinearExt R) := A.toEquiv ⟨0,hpos⟩
  let last (A : LinearExt R) := A.toEquiv ⟨Fintype.card R-1,Nat.sub_lt hpos (by decide)⟩
  have lo : probEvent R (fun A => first A ∈ I) ≤
      probEvent R (fun A => CanSlide (fillWindow L x y A) x 1) := by
    apply probEvent_mono
    intro A ha
    let t := first A
    have hz : rankOf A t = 0 := congrArg Fin.val (A.toEquiv.symm_apply_apply _)
    have tim := (mem_filter.mp t.property).2.1
    refine ⟨t.val,?_,(mem_filter.mp ha).2,fun e => tim.not_ge (L.mono _ _ e)⟩
    change (fillKey L x y A t.val : ℤ) = fillKey L x y A x + 1
    rw [fillKey_in L x y A t.property,fillKey_out L x y A (show x ∉ windowSet L x y by simp [windowSet])]
    exact_mod_cast congrArg (fun r : ℕ => rankOf L x + 1 + r) hz
  have up : probEvent R (fun A => last A ∉ V) ≤
      probEvent R (fun A => CanSlide (fillWindow L x y A) y (-1)) := by
    apply probEvent_mono
    intro A ha
    let t := last A
    have hz : rankOf A t = Fintype.card R-1 := congrArg Fin.val (A.toEquiv.symm_apply_apply _)
    have tim := (mem_filter.mp t.property).2.2
    refine ⟨t.val,?_,fun e => tim.not_ge (L.mono _ _ e),fun e => ha (mem_filter.mpr ⟨mem_univ _,e⟩)⟩
    change (fillKey L x y A t.val : ℤ) = fillKey L x y A y + (-1)
    have hcnt : Fintype.card R = rankOf L y-rankOf L x-1 := (Fintype.card_coe W).trans hc
    rw [fillKey_in L x y A t.property,fillKey_out L x y A (show y ∉ windowSet L x y by simp [windowSet])]
    rw [show rankOf A ⟨t.val,t.property⟩ = Fintype.card R - 1 from hz,hcnt]
    unfold gap at hg
    omega
  have H := (facts.ideal_endpoints R I hi).1
  have K := (facts.ideal_endpoints R V hv).2
  have subsetRatio : (V.card : ℝ)/Fintype.card R ≤ (I.card : ℝ)/Fintype.card R :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_le_card sub) (Nat.cast_nonneg _)
  rw [probEvent_compl] at up
  change (I.card : ℝ)/Fintype.card R ≤ probEvent R (fun A => first A ∈ I) at H
  change probEvent R (fun A => last A ∈ V) ≤ (V.card : ℝ)/Fintype.card R at K
  linarith

open scoped Classical in
theorem count_moves (facts : ClassicalOrderPolytopeFacts) {x y : P} (h : IsIncomp x y) {m : ℤ}
    (hm : 2 ≤ m) :
    probEvent P (fun L => gap L x y = m) ≤
      probEvent P (fun L => gap L x y = m ∧ CanSlide L x 1) +
        probEvent P (fun L => gap L x y = m ∧ CanSlide L y (-1)) := by
  let code (L : LinearExt P) := windowCode L x y
  let C := univ.image code
  have partition (f : LinearExt P → ℝ) :
      ∑ L, f L = ∑ c ∈ C, ∑ L ∈ univ.filter (fun L => code L = c), f L :=
    (sum_fiberwise_of_maps_to (fun L _ => mem_image_of_mem code (mem_univ L)) f).symm
  simp only [probEvent_eq_expectation, expectation, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [partition,partition (fun L => if gap L x y = m ∧ CanSlide L x 1 then 1 else 0),
    partition (fun L => if gap L x y = m ∧ CanSlide L y (-1) then 1 else 0), ← sum_add_distrib]
  apply sum_le_sum
  intro c hc
  obtain ⟨L,_,rfl⟩ := mem_image.mp hc
  have changeFiber (f : LinearExt P → ℝ) : ∑ T ∈ univ.filter (fun T => code T = code L), f T =
      ∑ A, f (fillWindow L x y A) := by
    rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    exact Fintype.sum_equiv (windowFactor L x y) (fun T => f T.val) (fun A => f (fillWindow L x y A)) (fun T => congrArg f
      (congrArg Subtype.val ((windowFactor L x y).symm_apply_apply T)).symm)
  have same (A) : gap (fillWindow L x y A) x y = gap L x y := by
    change (fillKey L x y A y : ℤ) - fillKey L x y A x = _
    simp [fillKey,windowSet,gap]
  simp only [changeFiber,same]
  by_cases he : gap L x y = m
  · have H := window_moves facts h L (he.symm ▸ hm)
    simp only [he, true_and, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul, mul_one]
    simp only [probEvent_eq_expectation,expectation, ← add_div] at H
    have pos : (0 : ℝ) < extCount {t // t ∈ windowSet L x y} := by exact_mod_cast extCount_pos _
    exact (by simpa only [one_mul,extCount] using (le_div_iff₀ pos).mp H)
  · simp [he]

theorem gap_three_term (facts : ClassicalOrderPolytopeFacts) {x y : P} (h : IsIncomp x y)
    {m : ℕ} (hm : 2 ≤ m) :
    pair_c P x y m ≤ pair_c P x y (m-1) + pair_c P x y (m+1) := by
  classical
  let k : ℤ := (m : ℤ)-1
  let E (L : LinearExt P) := gap L x y = k
  let A (L : LinearExt P) := CanSlide L x (-1)
  let B (L : LinearExt P) := CanSlide L y 1
  have left := slide_mass (x := x) (y := y) (d := 1) (m := (m : ℤ)) (Or.inl rfl) (by omega) (by omega)
  have right' := slide_mass (x := y) (y := x) (d := -1) (m := -(m : ℤ)) (Or.inr rfl) (by omega) (by omega)
  have right : probEvent P (fun L => gap L x y = m ∧ CanSlide L y (-1)) =
      probEvent P (fun L => E L ∧ B L) := by
    calc
      _ = probEvent P (fun L => gap L y x = -(m : ℤ) ∧ CanSlide L y (-1)) := by
        apply probEvent_congr
        intro L
        exact and_congr_left' (by rw [gap_swap L x y, neg_inj])
      _ = _ := right'.trans (probEvent_congr P (fun L => by
        change (gap L y x = -(m : ℤ)-(-1) ∧ CanSlide L y 1) ↔
          (gap L x y = (m : ℤ)-1 ∧ CanSlide L y 1)
        apply and_congr_left'
        rw [gap_swap L x y]
        omega))
  have H := count_moves facts h (m := m) (by exact_mod_cast hm)
  rw [left,right] at H
  have incl : probEvent P (fun L => E L ∧ A L) + probEvent P (fun L => E L ∧ B L) ≤
      probEvent P E + probEvent P (fun L => E L ∧ A L ∧ B L) := by
    simp only [probEvent_eq_expectation, ← expectation_add]
    apply expectation_mono
    intro L
    by_cases e : E L <;> by_cases a : A L <;> by_cases b : B L <;> simp [e,a,b]
  have ds := double_slide_bound (x := x) (y := y) (k := k) (by dsimp [k]; omega)
  refine (H.trans incl).trans (add_le_add ?_ ?_)
  · apply le_of_eq
    apply probEvent_congr
    intro L
    change gap L x y = k ↔ gap L x y = ((m-1 : ℕ) : ℤ)
    dsimp [k]; omega
  · refine ds.trans_eq (probEvent_congr P (fun L => ?_))
    change gap L x y = k+2 ↔ gap L x y = ((m+1 : ℕ) : ℤ)
    dsimp [k]; omega

theorem negative_gap_three_term (facts : ClassicalOrderPolytopeFacts) {x y : P} (h : IsIncomp x y)
    {m : ℕ} (hm : 2 ≤ m) : pair_b P x y m ≤ pair_b P x y (m-1) + pair_b P x y (m+1) :=
  gap_three_term facts h.symm hm

end Moves

theorem positive_tail_second (facts : ClassicalOrderPolytopeFacts) {x y : P} (h : IsIncomp x y)
    {m : ℕ} (hm : 2 ≤ m) : 1/2 - pair_p P x y*(2-pair_s P x y)^(m-2)*(3/2-pair_s P x y) ≤
      posTail P x y m := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  subst m
  have a := posTail_step x y k
  have b := posTail_step x y (k+1)
  have c := posTail_step x y (k+2)
  have d := gap_three_term facts h (m := k+2) (by omega)
  have e := positive_mass_bound facts h (m := k+1) (by omega)
  have f := positive_tail_bound facts h k
  have g : 0 ≤ posTail P x y (k+3) := probEvent_nonneg _ _
  simp only [show k+2-1 = k+1 by omega,Nat.add_sub_cancel,pair_beta_eq h] at d e
  rw [show 2+k = k+2 by omega,Nat.add_sub_cancel]
  nlinarith

/-- A fractional final term in the geometric sum. Multiplying the sum by the
common increment telescopes, including when the final interval has length zero. -/
theorem fractional_geometric {v : ℝ} (hv : 0 < v) (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (he : (n : ℝ) + δ = 1/v) :
    v * ((∑ j ∈ range n, (1+v)^j) + δ*(1+v)^n) ≤ Real.exp 1 - 1 := by
  have geom (k : ℕ) : v*(∑ j ∈ range k, (1+v)^j) = (1+v)^k-1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,mul_add,ih,pow_succ]; ring
  have hp : (1+v)^n ≤ Real.exp ((n : ℝ)*v) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp v]) _
  have hd : 1+δ*v ≤ Real.exp (δ*v) := by linarith [Real.add_one_le_exp (δ*v)]
  have H := mul_le_mul hp hd (by positivity : 0 ≤ 1+δ*v) (Real.exp_pos _).le
  rw [← Real.exp_add, ← add_mul,he, one_div_mul_cancel hv.ne'] at H
  rw [mul_add,geom]
  linarith

theorem large_s_posMean (facts : ClassicalOrderPolytopeFacts) {x y : P} (h : IsIncomp x y) :
    (1-(Real.exp 1-1)*pair_p P x y)/(1-pair_s P x y) ≤ pair_posMean P x y := by
  let v := 1-pair_s P x y
  let p := pair_p P x y
  have hv : 0 < v := sub_pos.mpr (pair_s_range h).2
  let n := ⌊1/v⌋₊
  let δ := 1/v-(n : ℝ)
  have hδ : 0 ≤ δ := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hd : δ ≤ 1 := by have := Nat.lt_floor_add_one (1/v); dsimp [δ,n]; linarith
  have htotal : (n : ℝ)+δ = 1/v := by dsimp [δ]; ring
  let b := 1+v
  have lower (j : ℕ) : 1-p*b^j ≤ posTail P x y j := by
    simpa only [b,v,show 1+(1-pair_s P x y) = 2-pair_s P x y by ring] using positive_tail_bound facts h j
  have last : δ*(1-p*b^n) ≤ posTail P x y n :=
    (mul_le_mul_of_nonneg_left (lower n) hδ).trans
      (mul_le_of_le_one_left (probEvent_nonneg _ _) hd)
  have H := add_le_add (sum_le_sum (s := range n) (fun j _ => lower j)) last
  have R := posTail_sum_le_moment x y 0 (n+1)
  simp only [Nat.zero_add,Nat.cast_zero,sub_zero,sum_range_succ] at R
  have D : (∑ i ∈ range n, (1-p*b^i)) + δ*(1-p*b^n) ≤ pair_posMean P x y := H.trans R
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum] at D
  have G := fractional_geometric hv n hδ htotal
  change (1-(Real.exp 1-1)*p)/v ≤ pair_posMean P x y
  apply (div_le_iff₀ hv).2
  have ht : ((n : ℝ)+δ)*v = 1 := by rw [htotal,one_div_mul_cancel hv.ne']
  change v * ((∑ j ∈ range n, b^j) + δ*b^n) ≤ _ at G
  have pp : 0 ≤ p := (pair_p_pos h).le
  nlinarith only [mul_le_mul_of_nonneg_right D hv.le, mul_le_mul_of_nonneg_left G pp, ht]

theorem pair_full_bound (facts : ClassicalOrderPolytopeFacts) {a : ℚ} (cert : NumericCertStmt a)
    {x y : P} (h : IsIncomp x y) (hp : pair_p P x y ≤ (a : ℝ)) :
    2-4*pair_p P x y + F_full a (pair_s P x y) ≤ meanRank P y - meanRank P x := by
  let s := pair_s P x y
  let p := pair_p P x y
  have hs := pair_s_range h
  have hv : 0 < 1-s := sub_pos.mpr hs.2
  have hb : 0 ≤ 2-s := by dsimp [s]; linarith [hs.2]
  have hq : 0 ≤ 3/2-s := by dsimp [s]; linarith [hs.2]
  by_cases low : s < 9/10
  · have ht (m : ℕ) (hm : 2 ≤ m) :
        max 0 (max (1-(a : ℝ)*(2-s)^m) (1/2-(a : ℝ)*(2-s)^(m-2)*(3/2-s))) ≤ posTail P x y m := by
      refine max_le (probEvent_nonneg _ _) (max_le ?_ ?_)
      · exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hp (pow_nonneg hb _)) _).trans (positive_tail_bound facts h m)
      · exact (sub_le_sub_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hp (pow_nonneg hb _)) hq) _).trans (positive_tail_second facts h hm)
    have hn := pair_N_bound facts h
    have hn' : pair_N P x y ≤ neg_r a s := hn.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) hv.le)
    have upper : (∑ j ∈ range 20, posTail P x y (2+j)) ≤ pair_excess P x y :=
      posTail_sum_le_moment x y 2 20
    have U : (∑ m ∈ Icc 2 21, max 0 (max (1-(a : ℝ)*(2-s)^(m : ℕ))
        (1/2-(a : ℝ)*(2-s)^(m-2)*(3/2-s)))) ≤ pair_excess P x y := by
      calc
        _ ≤ ∑ m ∈ Icc (2 : ℕ) 21, posTail P x y m := sum_le_sum (fun m hm => ht m (mem_Icc.mp hm).1)
        _ = ∑ j ∈ range 20, posTail P x y (j+2) := NumericGrid.sum_Icc_twenty (posTail P x y)
        _ ≤ _ := by simpa only [Nat.add_comm 2] using upper
    have correction : F_real a s ≤ pair_excess P x y - pair_N P x y := sub_le_sub U hn'
    rw [pair_excess_identity h]
    change 2-4*p + F_full a s ≤ 2-4*p + pair_excess P x y - pair_N P x y
    rw [show F_full a s = F_real a s by simp [F_full,low]]
    linarith only [correction]
  · have mid : 9/10 ≤ s := le_of_not_gt low
    have span := pair_span_difference x y
    have pos := large_s_posMean facts h
    have neg := pair_negMean_bound facts h
    have beta := pair_beta_eq h
    have hh : pair_negMean P x y ≤ p/(1-s) := neg.trans_eq (by
      rw [beta]; change p^2/(p*(1-s)) = p/(1-s)
      field_simp [(pair_p_pos h).ne',hv.ne'])
    have h₁ : (1-(11/4)*p)/(1-s) ≤ meanRank P y-meanRank P x := by
      apply (div_le_iff₀ hv).2
      have pp := (div_le_iff₀ hv).mp pos
      have nn := (le_div_iff₀ hv).mp hh
      nlinarith only [pp,nn,mul_le_mul_of_nonneg_right expBounds_verified.1.le (pair_p_pos h).le,
        congrArg (fun t : ℝ => t*(1-s)) span]
    have ha := cert.exp_margin
    have tail := cert.limit_tail
    have small : 1-s ≤ 1-9/10 := by linarith
    have smallp : 0 ≤ 1-(11/4)*p := by dsimp [p]; linarith
    have dh : (1-(11/4)*p)/(1-9/10) ≤ (1-(11/4)*p)/(1-s) :=
      div_le_div_of_nonneg_left smallp hv small
    change 2-4*p + (if s < 9/10 then F_real a s else 1) ≤ _
    simp only [low,↓reduceIte]
    refine le_trans ?_ (dh.trans h₁)
    have hp' : p ≤ (a : ℝ) := hp
    norm_num [div_eq_mul_inv] at tail ⊢
    linarith only [tail,hp']

end PosetBalance
