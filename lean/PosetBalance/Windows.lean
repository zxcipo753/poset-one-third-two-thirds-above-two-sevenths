module
public import PosetBalance.SpecGate
public import PosetBalance.NumericCert
public import PosetBalance.PosetBasics
public import PosetBalance.PivotIdeal
public import PosetBalance.PairTails

@[expose] public section

namespace PosetBalance

open scoped BigOperators Classical
open Finset

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

/-- The order relations of a D-window, with the letters listed in majority order. -/
structure IsDWindow (P : Type) [PartialOrder P] (x y z : P) : Prop where
  outer : x < z
  left : IsIncomp x y
  right : IsIncomp y z

theorem IsDWindow.dual {P : Type} [PartialOrder P] {x y z : P} (h : IsDWindow P x y z) :
    IsDWindow Pᵒᵈ (OrderDual.toDual z) (OrderDual.toDual y) (OrderDual.toDual x) :=
  ⟨h.outer, h.right, h.left⟩

variable (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]

noncomputable def edge_s (x y : P) : ℝ := if IsIncomp x y then pair_s P x y else 0

noncomputable def edge_N (x y : P) : ℝ := pair_N P x y

variable {P}

theorem edge_s_incomp {x y : P} (h : IsIncomp x y) : edge_s P x y = pair_s P x y := by
  simp [edge_s, h]

theorem edge_s_of_comparable {x y : P} (h : x ≤ y ∨ y ≤ x) : edge_s P x y = 0 := by
  have hn : ¬ IsIncomp x y := fun hi => h.elim hi.1 hi.2
  simp [edge_s, hn]

theorem edge_s_of_lt {x y : P} (h : x < y) : edge_s P x y = 0 :=
  edge_s_of_comparable (Or.inl h.le)

theorem edge_s_range (x y : P) : 0 ≤ edge_s P x y ∧ edge_s P x y < 1 := by
  by_cases hi : IsIncomp x y
  · rw [edge_s_incomp hi]
    exact pair_s_range hi
  · simp [edge_s, hi]

theorem edge_s_dual (x y : P) :
    edge_s Pᵒᵈ (OrderDual.toDual y) (OrderDual.toDual x) = edge_s P x y := by
  change (if IsIncomp x y then 1 - probAdj Pᵒᵈ (OrderDual.toDual y) (OrderDual.toDual x) /
    probLt Pᵒᵈ (OrderDual.toDual x) (OrderDual.toDual y) else 0) =
    (if IsIncomp x y then 1 - probAdj P x y / probLt P y x else 0)
  rw [probAdj_dual, probLt_dual]

theorem edge_N_of_lt {x y : P} (h : x < y) : edge_N P x y = 0 := by
  refine Eq.trans ?_ (expectation_const P 0)
  apply expectation_congr
  intro L
  apply max_eq_right
  have hn : (0 : ℤ) < gap L x y := by
    have := rankOf_strictMono L h
    unfold gap
    omega
  have hr : (0 : ℝ) < (gap L x y : ℝ) := by exact_mod_cast hn
  linarith

theorem meanRank_step_of_lt {x y : P} (h : x < y) : 1 ≤ meanRank P y - meanRank P x := by
  rw [meanRank_sub_eq_expectation, ← expectation_const P 1]
  apply expectation_mono
  intro L
  have hr : rankOf L x + 1 ≤ rankOf L y := rankOf_strictMono L h
  have : (rankOf L x : ℝ) + 1 ≤ rankOf L y := by exact_mod_cast hr
  linarith

theorem edge_rank_bound (facts : ClassicalOrderPolytopeFacts) {a : ℚ} (cert : NumericCertStmt a)
    {x y : P} (h : IsIncomp x y) (hp : probLt P y x ≤ (a : ℝ)) :
    2 - 4 * probLt P y x + F_full a (edge_s P x y) ≤ meanRank P y - meanRank P x := by
  rw [edge_s_incomp h]
  exact pair_full_bound facts cert h hp

theorem probLt_zero_iff_le (x y : P) : probLt P y x = 0 ↔ x ≤ y := by
  refine ⟨fun he => ?_, probLt_of_ge P⟩
  by_contra hn
  by_cases hy : y ≤ x
  · have hlt : y < x := lt_of_le_not_ge hy hn
    linarith [probLt_of_lt P hlt]
  · exact (probLt_pos (show IsIncomp y x from ⟨hy, hn⟩)).ne' he

theorem lt_iff_all_ranks_lt (x y : P) : x < y ↔ ∀ L : LinearExt P, rankOf L x < rankOf L y := by
  refine ⟨fun h L => rankOf_strictMono L h, fun h => ?_⟩
  obtain ⟨L⟩ := nonempty_linearExt P
  have hn : x ≠ y := fun e => (h L).ne (congrArg (rankOf L) e)
  refine lt_of_le_of_ne ?_ hn
  apply (probLt_zero_iff_le x y).mp
  calc
    probLt P y x = probEvent P (fun _ => False) :=
      probEvent_congr P fun K => iff_false_intro (h K).asymm
    _ = 0 := probEvent_false P

theorem IsDWindow.minorities {x y z : P} (w : IsDWindow P x y z) :
    probLt P z x = 0 ∧ 0 < probLt P y x ∧ 0 < probLt P z y :=
  ⟨probLt_of_ge P w.outer.le, probLt_pos w.left.symm, probLt_pos w.right.symm⟩

namespace Window

/-- Integer-valued observables are convenient for pointwise counting of rank steps. -/
noncomputable def avg (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    (f : LinearExt P → ℤ) : ℝ := expectation P fun L => (f L : ℝ)

noncomputable def bit (p : Prop) : ℤ := if p then 1 else 0

theorem avg_event (E : LinearExt P → Prop) {dE : DecidablePred E} :
    avg P (fun L => bit (E L)) = @probEvent P _ _ _ E dE := by
  let _ : DecidablePred E := dE
  rw [probEvent_eq_expectation]
  apply expectation_congr
  intro L
  by_cases h : E L <;> simp [bit, h]

theorem avg_rank (x : P) : avg P (fun L => (rankOf L x : ℤ)) = meanRank P x := by
  simp only [avg, Int.cast_natCast, expectation, meanRank]

theorem avg_excess (x y : P) :
    avg P (fun L => max (gap L x y - 2) 0) = pair_excess P x y := by
  unfold avg pair_excess
  apply expectation_congr
  intro L
  norm_cast

theorem avg_negative (x y : P) :
    avg P (fun L => max (-gap L x y - 2) 0) = pair_N P x y := by
  unfold avg pair_N
  apply expectation_congr
  intro L
  norm_cast

theorem avg_zero : avg P (fun _ => 0) = 0 := by simp [avg]
theorem avg_one : avg P (fun _ => 1) = 1 := by simp [avg]
theorem avg_two : avg P (fun _ => 2) = 2 := by simp [avg]
theorem avg_three : avg P (fun _ => 3) = 3 := by simp [avg]
theorem avg_four : avg P (fun _ => 4) = 4 := by simp [avg]

theorem avg_add {f g : LinearExt P → ℤ} {u v : ℝ} (hf : avg P f = u) (hg : avg P g = v) :
    avg P (fun L => f L + g L) = u + v := by
  subst u; subst v
  simp only [avg, Int.cast_add, expectation_add]

theorem avg_sub {f g : LinearExt P → ℤ} {u v : ℝ} (hf : avg P f = u) (hg : avg P g = v) :
    avg P (fun L => f L - g L) = u - v := by
  subst u; subst v
  simp only [avg, Int.cast_sub, expectation_sub]

theorem avg_scale2 {f : LinearExt P → ℤ} {u : ℝ} (hf : avg P f = u) :
    avg P (fun L => 2 * f L) = 2 * u := by
  subst u
  simp only [avg, Int.cast_mul, Int.cast_ofNat, expectation_mul]

theorem avg_scale3 {f : LinearExt P → ℤ} {u : ℝ} (hf : avg P f = u) :
    avg P (fun L => 3 * f L) = 3 * u := by
  subst u
  simp only [avg, Int.cast_mul, Int.cast_ofNat, expectation_mul]

theorem avg_scale4 {f : LinearExt P → ℤ} {u : ℝ} (hf : avg P f = u) :
    avg P (fun L => 4 * f L) = 4 * u := by
  subst u
  simp only [avg, Int.cast_mul, Int.cast_ofNat, expectation_mul]

theorem count_le {f g : LinearExt P → ℤ} {u v : ℝ} (hf : avg P f = u)
    (hg : avg P g = v) (h : ∀ L, f L ≤ g L) : u ≤ v := by
  rw [← hf, ← hg]
  exact expectation_mono P fun L => by exact_mod_cast h L

theorem count_eq {f g : LinearExt P → ℤ} {u v : ℝ} (hf : avg P f = u)
    (hg : avg P g = v) (h : ∀ L, f L = g L) : u = v := by
  rw [← hf, ← hg, funext h]

/-- The coordinates are the two signed rank steps, irrespective of the order of the letters. -/
noncomputable def mass (x y z : P) (E : ℤ → ℤ → Prop) : ℝ :=
  probEvent P fun L => E (gap L x y) (gap L y z)

/-- With positive indices this is the word mass Pᵢⱼ of the manuscript. -/
noncomputable def cell (x y z : P) (i j : ℤ) : ℝ := mass x y z fun u v => u = i ∧ v = j

theorem mass_dual (x y z : P) (E : ℤ → ℤ → Prop) :
    mass (P := Pᵒᵈ) (OrderDual.toDual z) (OrderDual.toDual y) (OrderDual.toDual x) E =
      mass x y z (fun i j => E j i) := by
  symm
  apply probEvent_equiv LinearExt.dual
  intro L
  unfold gap
  rw [rankOf_dual_gap, rankOf_dual_gap]

theorem probEvent_congr' {E F : LinearExt P → Prop} {dE : DecidablePred E} {dF : DecidablePred F}
    (h : ∀ L, E L ↔ F L) : @probEvent P _ _ _ E dE = @probEvent P _ _ _ F dF := by
  let _ : DecidablePred E := dE
  let _ : DecidablePred F := dF
  rw [probEvent_eq_expectation, probEvent_eq_expectation]
  apply expectation_congr
  intro L
  by_cases hE : E L
  · simp [hE, (h L).mp hE]
  · have hF : ¬ F L := fun hf => hE ((h L).mpr hf)
    simp [hE, hF]

theorem probEvent_mono' {E F : LinearExt P → Prop} {dE : DecidablePred E} {dF : DecidablePred F}
    (h : ∀ L, E L → F L) : @probEvent P _ _ _ E dE ≤ @probEvent P _ _ _ F dF := by
  let _ : DecidablePred E := dE
  let _ : DecidablePred F := dF
  rw [probEvent_eq_expectation, probEvent_eq_expectation]
  apply expectation_mono
  intro L
  by_cases hE : E L
  · simp [hE, h L hE]
  · by_cases hF : F L <;> simp [hE, hF]

end Window

open Window

/-- Lift a linear count to a pointwise identity or inequality of integers. -/
local syntax "win_eval" : tactic
local macro_rules
  | `(tactic| win_eval) => `(tactic| first
    | rfl
    | exact avg_rank _
    | exact avg_excess _ _
    | exact avg_negative _ _
    | apply avg_event
    | (apply avg_add <;> win_eval)
    | (apply avg_sub <;> win_eval)
    | (apply avg_scale2; win_eval)
    | (apply avg_scale3; win_eval)
    | (apply avg_scale4; win_eval)
    | exact avg_zero
    | exact avg_one
    | exact avg_two
    | exact avg_three
    | exact avg_four)

local macro "win_count" ty:ident L:ident : tactic => `(tactic| (
  (first | apply count_le (P := $ty) | apply count_eq (P := $ty))
  · win_eval
  · win_eval
  intro $L:term
  dsimp -failIfUnchanged only [bit, gap]))

/-- Split indicator conditions only as long as integer arithmetic still needs them. -/
local macro "word_arith" : tactic => `(tactic| (repeat' first | omega | split))

local macro "swap_arith" : tactic => `(tactic| (intros; dsimp -failIfUnchanged only at *; omega))

namespace Window

theorem cell_block (x y z : P) : cell x y z 1 1 = blockMass x y z := by
  unfold cell mass blockMass
  apply probEvent_congr'
  intro L
  unfold BlockThree gap
  omega

/-- Transport a subevent of an adjacency through the involution on adjacent extensions. -/
theorem swap_event {x y : P} (h : IsIncomp x y) (E F : LinearExt P → Prop)
    [DecidablePred E] [DecidablePred F]
    (he : ∀ L, E L → rankOf L y = rankOf L x + 1)
    (hf : ∀ L, F L → rankOf L x = rankOf L y + 1)
    (hs : ∀ L (ha : rankOf L y = rankOf L x + 1), E L ↔ F (L.swapAt h ha)) :
    probEvent P E = probEvent P F := by
  calc
    _ = probEvent P (fun L => rankOf L y = rankOf L x + 1 ∧ E L) :=
      probEvent_congr P fun L => ⟨fun e => ⟨he L e, e⟩, And.right⟩
    _ = probEvent P (fun L => rankOf L x = rankOf L y + 1 ∧ F L) :=
      probEvent_slice_equiv _ _ _ _ (swapAdj h) (fun L => hs L.val L.property)
    _ = _ := probEvent_congr P fun L => ⟨And.right, fun e => ⟨hf L e, e⟩⟩

theorem swap_left {x y z : P} (h : IsIncomp x y) (hzx : z ≠ x) (hzy : z ≠ y)
    {E F : ℤ → ℤ → Prop} (he : ∀ i j, E i j → i = 1) (hf : ∀ i j, F i j → i = -1)
    (hs : ∀ i j, i = 1 → (E i j ↔ F (-i) (i+j))) : mass x y z E = mass x y z F := by
  apply swap_event h
  · intro L hL
    have := he _ _ hL
    unfold gap at this
    omega
  · intro L hL
    have := hf _ _ hL
    unfold gap at this
    omega
  · intro L ha
    have hi : gap L x y = 1 := by unfold gap; omega
    have e₁ : gap (L.swapAt h ha) x y = -gap L x y := by
      simp only [gap, LinearExt.rank_swapAt, Equiv.swap_apply_left, Equiv.swap_apply_right]
      omega
    have e₂ : gap (L.swapAt h ha) y z = gap L x y + gap L y z := by
      simp only [gap, LinearExt.rank_swapAt, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hzx hzy]
      omega
    change E (gap L x y) (gap L y z) ↔ F (gap (L.swapAt h ha) x y) (gap (L.swapAt h ha) y z)
    rw [e₁, e₂]
    exact hs _ _ hi

theorem swap_right {x y z : P} (h : IsIncomp y z) (hxy : x ≠ y) (hxz : x ≠ z)
    {E F : ℤ → ℤ → Prop} (he : ∀ i j, E i j → j = 1) (hf : ∀ i j, F i j → j = -1)
    (hs : ∀ i j, j = 1 → (E i j ↔ F (i+j) (-j))) : mass x y z E = mass x y z F := by
  apply swap_event h
  · intro L hL
    have := he _ _ hL
    unfold gap at this
    omega
  · intro L hL
    have := hf _ _ hL
    unfold gap at this
    omega
  · intro L ha
    have hj : gap L y z = 1 := by unfold gap; omega
    have e₁ : gap (L.swapAt h ha) x y = gap L x y + gap L y z := by
      simp only [gap, LinearExt.rank_swapAt, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxy hxz]
      omega
    have e₂ : gap (L.swapAt h ha) y z = -gap L y z := by
      simp only [gap, LinearExt.rank_swapAt, Equiv.swap_apply_left, Equiv.swap_apply_right]
      omega
    change E (gap L x y) (gap L y z) ↔ F (gap (L.swapAt h ha) x y) (gap (L.swapAt h ha) y z)
    rw [e₁, e₂]
    exact hs _ _ hj

theorem swap_outer {x y z : P} (h : IsIncomp x z) (hyx : y ≠ x) (hyz : y ≠ z)
    {E F : ℤ → ℤ → Prop} (he : ∀ i j, E i j → i+j = 1) (hf : ∀ i j, F i j → i+j = -1)
    (hs : ∀ i j, i+j = 1 → (E i j ↔ F (-j) (-i))) : mass x y z E = mass x y z F := by
  apply swap_event h
  · intro L hL
    have := he _ _ hL
    unfold gap at this
    omega
  · intro L hL
    have := hf _ _ hL
    unfold gap at this
    omega
  · intro L ha
    have hij : gap L x y + gap L y z = 1 := by unfold gap; omega
    have e₁ : gap (L.swapAt h ha) x y = -gap L y z := by
      simp only [gap, LinearExt.rank_swapAt, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyx hyz]
      omega
    have e₂ : gap (L.swapAt h ha) y z = -gap L x y := by
      simp only [gap, LinearExt.rank_swapAt, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyx hyz]
      omega
    change E (gap L x y) (gap L y z) ↔ F (gap (L.swapAt h ha) x y) (gap (L.swapAt h ha) y z)
    rw [e₁, e₂]
    exact hs _ _ hij

noncomputable def outside (x y z : P) : ℝ :=
  avg P fun L => max (gap L x z - 1) 0 -
    bit (rankOf L x < rankOf L y ∧ rankOf L y < rankOf L z)

/-- The rank-step formula counts precisely the other letters in the open outer interval. -/
theorem outside_eq_card (x y z : P) :
    outside x y z = expectation P (fun L =>
      (((univ.filter (fun t => rankOf L x < rankOf L t ∧ rankOf L t < rankOf L z)).erase y).card : ℝ)) := by
  unfold outside avg
  apply expectation_congr
  intro L
  let B := univ.filter (fun t => rankOf L x < rankOf L t ∧ rankOf L t < rankOf L z)
  have count : B.card = rankOf L z - rankOf L x - 1 := by
    have h := card_filter_equiv L.toEquiv.symm
      (fun t => rankOf L x < rankOf L t ∧ rankOf L t < rankOf L z)
      (fun k => L.toEquiv.symm x < k ∧ k < L.toEquiv.symm z) (fun _ => Iff.rfl)
    have eq : univ.filter (fun k => L.toEquiv.symm x < k ∧ k < L.toEquiv.symm z) =
        Ioo (L.toEquiv.symm x) (L.toEquiv.symm z) := by ext k; simp
    rw [eq, Fin.card_Ioo] at h
    exact h
  have mem : y ∈ B ↔ rankOf L x < rankOf L y ∧ rankOf L y < rankOf L z := by simp [B]
  have point : max (gap L x z-1) 0 - bit (rankOf L x < rankOf L y ∧ rankOf L y < rankOf L z) =
      ((B.erase y).card : ℤ) := by
    unfold gap bit
    by_cases h : rankOf L x < rankOf L y ∧ rankOf L y < rankOf L z
    · rw [card_erase_of_mem (mem.mpr h)]
      omega
    · rw [erase_eq_of_notMem (fun hm => h (mem.mp hm))]
      omega
  exact_mod_cast point

end Window

noncomputable def windowZ (x y z : P) : ℝ :=
  Window.outside x y z - 2 * (1 - probLt P y x - probLt P z y - blockMass x y z)

namespace Window

theorem middle_mass {x y z : P} (w : IsDWindow P x y z) :
    probEvent P (fun L => rankOf L x < rankOf L y ∧ rankOf L y < rankOf L z) =
      1 - probLt P y x - probLt P z y := by
  win_count P L
  have := rankOf_strictMono L w.outer
  have := (rankOf_injective L).ne w.left.ne
  have := (rankOf_injective L).ne w.right.ne
  word_arith

end Window

theorem IsDWindow.corner {x y z : P} (w : IsDWindow P x y z)
    (facts : ClassicalOrderPolytopeFacts) :
    blockMass x y z * (1 - probLt P y x - probLt P z y) ≤ pair_beta P x y * pair_beta P y z := by
  have h := gap_corner facts (x := x) w.right.ne
  rw [Window.middle_mass w] at h
  have ht : probEvent P (fun L => rankOf L x + 1 = rankOf L y ∧ rankOf L y + 1 = rankOf L z) =
      blockMass x y z := probEvent_congr P fun L => by unfold BlockThree; omega
  have hl : probEvent P (fun L => rankOf L x + 1 = rankOf L y ∧ rankOf L y < rankOf L z) =
      pair_beta P x y := by
    apply probEvent_congr
    intro L
    have := rankOf_strictMono L w.outer
    have := (rankOf_injective L).ne w.right.ne
    omega
  have hr : probEvent P (fun L => rankOf L x < rankOf L y ∧ rankOf L y + 1 = rankOf L z) =
      pair_beta P y z := by
    apply probEvent_congr
    intro L
    have := rankOf_strictMono L w.outer
    have := (rankOf_injective L).ne w.left.ne
    omega
  rwa [ht, hl, hr] at h

namespace Window

theorem parameter_bounds {a : ℚ} (cert : NumericCertStmt a) :
    0 < (a : ℝ) ∧ (a : ℝ) < 1/3 ∧ 0 < 1-2*(a : ℝ) := by
  have hlo : (2:ℝ)/7 < (a:ℝ) := by
    have hq : ((2 / 7 : ℚ) : ℝ) < (a : ℝ) := Rat.cast_lt.mpr cert.parameter.1
    simpa using hq
  have hhi : (a:ℝ) < 1/3 := by
    have hq : (a : ℝ) < ((1 / 3 : ℚ) : ℝ) := Rat.cast_lt.mpr cert.parameter.2
    simpa using hq
  exact ⟨by linarith, hhi, by linarith⟩

theorem T_pos {a : ℚ} (cert : NumericCertStmt a) : 0 < T_r a :=
  mul_pos (parameter_bounds cert).1 (div_pos (parameter_bounds cert).1 (parameter_bounds cert).2.2)

theorem rebate_le {a : ℚ} (cert : NumericCertStmt a) (s : ℝ) : rebate_r a s ≤ K_r a := by
  have hh := mul_le_mul_of_nonneg_left (min_le_right s (star_r a)) (T_pos cert).le
  change T_r a * min s (star_r a) ≤ K_r a
  have hk := cert.k_range.1
  unfold k_r at hk
  linarith

end Window

theorem IsDWindow.block_bound {a : ℚ} {x y z : P} (w : IsDWindow P x y z)
    (facts : ClassicalOrderPolytopeFacts) (cert : NumericCertStmt a)
    (hp : probLt P y x ≤ (a:ℝ)) (hq : probLt P z y ≤ (a:ℝ)) :
    blockMass x y z ≤ T_r a * (1 - edge_s P x y) * (1 - edge_s P y z) := by
  rw [edge_s_incomp w.left, edge_s_incomp w.right]
  let p := pair_p P x y
  let q := pair_p P y z
  let s := pair_s P x y
  let v := pair_s P y z
  let t := blockMass x y z
  have H := w.corner facts
  rw [pair_beta_eq w.left, pair_beta_eq w.right] at H
  change t * (1-p-q) ≤ p*(1-s)*(q*(1-v)) at H
  have ha := parameter_bounds cert
  have ht : 0 ≤ t := probEvent_nonneg _ _
  have hs : 0 ≤ 1-s := sub_nonneg.mpr (pair_s_range w.left).2.le
  have hv : 0 ≤ 1-v := sub_nonneg.mpr (pair_s_range w.right).2.le
  have hp' : p ≤ (a:ℝ) := hp
  have hq' : q ≤ (a:ℝ) := hq
  have pq := mul_le_mul hp' hq' (pair_p_pos w.right).le ha.1.le
  have q1 := mul_le_mul_of_nonneg_right pq (mul_nonneg hs hv)
  have q2 := mul_le_mul_of_nonneg_left (show 1-2*(a:ℝ) ≤ 1-p-q by linarith) ht
  have hT : T_r a * (1-2*(a:ℝ)) = (a:ℝ)*(a:ℝ) := by
    unfold T_r lam_r
    rw [mul_assoc, div_mul_cancel₀ _ ha.2.2.ne']
  refine le_of_mul_le_mul_right ?_ ha.2.2
  calc
    t * (1-2*(a:ℝ)) ≤ (a:ℝ)*(a:ℝ)*((1-s)*(1-v)) := by nlinarith only [H, q1, q2]
    _ = T_r a*(1-s)*(1-v)*(1-2*(a:ℝ)) := by rw [← hT]; ring

theorem IsDWindow.span {x y z : P} (w : IsDWindow P x y z) :
    meanRank P z - meanRank P x =
      4 - 3 * (probLt P y x + probLt P z y) - 2 * blockMass x y z + windowZ x y z := by
  have mid := Window.middle_mass w
  have span : meanRank P z - meanRank P x = 1 +
      probEvent P (fun L => rankOf L x < rankOf L y ∧ rankOf L y < rankOf L z) +
      Window.outside x y z := by
    unfold Window.outside
    win_count P L
    have := rankOf_strictMono L w.outer
    word_arith
  unfold windowZ
  linarith

theorem IsDWindow.witness {x y z : P} (w : IsDWindow P x y z) :
    probEvent P (fun L => rankOf L x < rankOf L y ∧ rankOf L y < rankOf L z ∧
      rankOf L x + 3 ≤ rankOf L y) ≤ windowZ x y z := by
  let A := mass x y z fun i j => i = 1 ∧ 2 ≤ j
  let B := mass x y z fun i j => j = 1 ∧ 2 ≤ i
  let A' := mass x y z fun i j => i = -1 ∧ 3 ≤ j
  let B' := mass x y z fun i j => j = -1 ∧ 3 ≤ i
  have ea : A = A' := swap_left w.left w.outer.ne.symm w.right.ne.symm
    (by swap_arith) (by swap_arith) (by swap_arith)
  have eb : B = B' := swap_right w.right w.left.ne w.outer.ne
    (by swap_arith) (by swap_arith) (by swap_arith)
  suffices H : probEvent P (fun L => rankOf L x < rankOf L y ∧ rankOf L y < rankOf L z ∧
      rankOf L x + 3 ≤ rankOf L y) + A' + B' ≤ windowZ x y z + A + B by linarith
  unfold windowZ outside
  rw [← cell_block]
  dsimp only [A, B, A', B', cell, mass, probLt]
  win_count P L
  have := rankOf_strictMono L w.outer
  have := (rankOf_injective L).ne w.left.ne
  have := (rankOf_injective L).ne w.right.ne
  word_arith

theorem IsDWindow.excess_nonneg {x y z : P} (w : IsDWindow P x y z) : 0 ≤ windowZ x y z :=
  (probEvent_nonneg _ _).trans w.witness

theorem IsDWindow.edge_bound {x y z : P} (w : IsDWindow P x y z) :
    2 - 4 * probLt P y x + probLt P z y - blockMass x y z - edge_N P x y + edge_N P y z ≤
      meanRank P y - meanRank P x := by
  have bl := blockMass_swap_right w.right w.left.ne w.outer.ne
  have h : probLt P z y - blockMass x z y + pair_N P y z ≤ pair_excess P x y := by
    rw [← cell_block]
    dsimp only [cell, mass, probLt]
    win_count P L
    have := rankOf_strictMono L w.outer
    word_arith
  change _ - pair_N P x y + pair_N P y z ≤ _
  rw [pair_excess_identity w.left]
  change _ ≤ 2 - 4 * probLt P y x + _ - _
  linarith

namespace Window

/-- On the first third the chord from zero bounds the negative moment by a linear function. -/
theorem rebate_small {a : ℚ} (cert : NumericCertStmt a) {s v : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1/3) :
    rebate_r a v ≤ T_r a * (s+v-s*v) - neg_r a s := by
  have ha := (parameter_bounds cert).1
  have ht := (T_pos cert).le
  have hn : neg_r a s ≤ (a:ℝ)*s/2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-s)).2
    have hh : 0 ≤ (a:ℝ)*s*(1-3*s) := mul_nonneg (mul_nonneg ha.le hs) (by linarith)
    nlinarith only [hh]
  have ep : T_r a * star_r a = T_r a * (1+2*star_r a)/3 - (a:ℝ)/6 := by
    have e := cert.rebate_meeting
    rwa [show neg_r a (1/3) = (a:ℝ)/6 by unfold neg_r; ring] at e
  have h0 : rebate_r a v ≤ T_r a*v :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) ht
  have h1 : rebate_r a v ≤ T_r a*(1+2*v)/3 - (a:ℝ)/6 := by
    unfold rebate_r
    rcases le_total v (star_r a) with hh | hh
    · rw [min_eq_left hh]
      nlinarith only [ep, mul_nonneg ht (sub_nonneg.mpr hh)]
    · rw [min_eq_right hh]
      nlinarith only [ep, mul_nonneg ht (sub_nonneg.mpr hh)]
  by_cases slope : 0 ≤ T_r a*(1-v) - (a:ℝ)/2
  · nlinarith only [h0, hn, mul_nonneg hs slope]
  · nlinarith only [h1, hn, mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 1/3-s by linarith) (le_of_not_ge slope)]

theorem third_span {a : ℚ} (cert : NumericCertStmt a) {s : ℝ} (hs : 1/3 ≤ s) :
    1 ≤ 2 - 4*(a:ℝ) + F_full a s := by
  by_cases h : s < 9/10
  · simpa [F_full, h] using cert.F_third ⟨by linarith, h⟩ hs
  · simpa [F_full, h] using cert.limit_span

end Window

/-- Transfer through a D-window, in the orientation used by the displacement induction. -/
theorem dwindow_transfer (facts : ClassicalOrderPolytopeFacts) {a : ℚ} (cert : NumericCertStmt a)
    {x y z : P} (w : IsDWindow P x y z) (hp : probLt P y x ≤ (a:ℝ))
    (hq : probLt P z y ≤ (a:ℝ)) :
    1 - K_r a + rebate_r a (edge_s P y z) ≤
      meanRank P y - meanRank P x + probLt P y x - probLt P z y := by
  by_cases small : edge_s P x y ≤ 1/3
  · have t := w.block_bound facts cert hp hq
    have e := w.edge_bound
    have n : edge_N P x y ≤ neg_r a (edge_s P x y) := by
      rw [edge_s_incomp w.left]
      exact (pair_N_bound facts w.left).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) (sub_nonneg.mpr (pair_s_range w.left).2.le))
    have nn : 0 ≤ edge_N P y z := by
      exact (expectation_const P 0).symm.le.trans (expectation_mono P fun _ => le_max_right _ _)
    have b := rebate_small cert (v := edge_s P y z) (edge_s_range x y).1 small
    unfold K_r
    nlinarith only [e, t, b, n, nn, hp]
  · have e := edge_rank_bound facts cert w.left hp
    have hs := third_span cert (le_of_not_ge small)
    have hb := rebate_le cert (edge_s P y z)
    linarith

/-- Reading the same window in the dual transfers the rebate in the other direction. -/
theorem dwindow_transfer_right (facts : ClassicalOrderPolytopeFacts) {a : ℚ}
    (cert : NumericCertStmt a) {x y z : P} (w : IsDWindow P x y z)
    (hp : probLt P y x ≤ (a:ℝ)) (hq : probLt P z y ≤ (a:ℝ)) :
    1 - K_r a + rebate_r a (edge_s P x y) ≤
      meanRank P z - meanRank P y + probLt P z y - probLt P y x := by
  have h := dwindow_transfer facts cert w.dual (by rwa [probLt_dual]) (by rwa [probLt_dual])
  simpa only [edge_s_dual, meanRank_sub_dual, probLt_dual] using h

/-- All five conclusions of the transfer lemma with their shared probabilities. -/
theorem dwindow_estimates (facts : ClassicalOrderPolytopeFacts) {a : ℚ} (cert : NumericCertStmt a)
    {x y z : P} (w : IsDWindow P x y z) (hp : probLt P y x ≤ (a:ℝ))
    (hq : probLt P z y ≤ (a:ℝ)) :
    let p := probLt P y x
    let q := probLt P z y
    let t := blockMass x y z
    let g := meanRank P y - meanRank P x
    t*(1-p-q) ≤ pair_beta P x y * pair_beta P y z ∧
    t ≤ T_r a*(1-edge_s P x y)*(1-edge_s P y z) ∧
    meanRank P z - meanRank P x = 4-3*(p+q)-2*t+windowZ x y z ∧
    probEvent P (fun L => rankOf L x < rankOf L y ∧ rankOf L y < rankOf L z ∧
      rankOf L x + 3 ≤ rankOf L y) ≤ windowZ x y z ∧
    2-4*p+q-t-edge_N P x y+edge_N P y z ≤ g ∧
    1-K_r a+rebate_r a (edge_s P y z) ≤ g+p-q :=
  ⟨w.corner facts, w.block_bound facts cert hp hq, w.span, w.witness, w.edge_bound,
    dwindow_transfer facts cert w hp hq⟩

namespace Window

/-- The letter at an offset from the start of a block. Only offsets inside the extension
are used in a block comparison. -/
def letter (L : LinearExt P) (x : P) (d : ℕ) : P :=
  if h : rankOf L x + d < Fintype.card P then L.toEquiv ⟨_, h⟩ else x

theorem rank_letter (L : LinearExt P) (x : P) (d : ℕ) (h : rankOf L x + d < Fintype.card P) :
    rankOf L (letter L x d) = rankOf L x + d := by
  unfold letter
  simp only [h, ↓reduceDIte]
  exact congrArg Fin.val (L.toEquiv.symm_apply_apply ⟨rankOf L x+d, h⟩)

theorem letter_eq (L : LinearExt P) {x y : P} {d : ℕ} (h : rankOf L y = rankOf L x+d) :
    letter L x d = y := by
  apply rankOf_injective L
  rw [rank_letter L x d (h ▸ rankOf_lt_card L y), h]

/-- Replace the ranks in a contiguous block, leaving every outside rank fixed. -/
def reindex {n : ℕ} (b : ℕ) (π : Fin n → Fin n) (k : ℕ) : ℕ :=
  if h : b ≤ k ∧ k < b+n then b + (π ⟨k-b, by omega⟩).val else k

theorem reindex_at {n : ℕ} (b : ℕ) (π : Fin n → Fin n) (i : Fin n) :
    reindex b π (b+i.val) = b + (π i).val := by
  have h : b ≤ b+i.val ∧ b+i.val < b+n := by have := i.isLt; omega
  simp [reindex, h]

theorem reindex_injective {n : ℕ} (b : ℕ) {π : Fin n → Fin n} (hi : Function.Injective π) :
    Function.Injective (reindex b π) := by
  intro s t e
  unfold reindex at e
  split at e <;> split at e
  · rename_i hs ht
    have he : π ⟨s-b, by omega⟩ = π ⟨t-b, by omega⟩ := Fin.ext (by omega)
    have := congrArg Fin.val (hi he)
    dsimp only at this
    omega
  · rename_i hs ht
    have := (π ⟨s-b, by omega⟩).isLt
    omega
  · rename_i hs ht
    have := (π ⟨t-b, by omega⟩).isLt
    omega
  · exact e

/-- A single row of a word-injection table. The target rank of the distinguished first
letter recovers the start of the source block, even when that letter moved. -/
theorem block_injection {n : ℕ} (hn : 0 < n) (x : P) (π : Fin n → Fin n)
    (hi : Function.Injective π) (E F : LinearExt P → Prop) {dE : DecidablePred E} {dF : DecidablePred F}
    (hb : ∀ L, E L → rankOf L x + n ≤ Fintype.card P)
    (legal : ∀ L, E L → ∀ i j : Fin n, i < j →
      letter L x i.val < letter L x j.val → π i < π j)
    (target : ∀ L, E L → ∀ K : LinearExt P,
      (∀ t, rankOf K t = reindex (rankOf L x) π (rankOf L t)) → F K) :
    @probEvent P _ _ _ E dE ≤ @probEvent P _ _ _ F dF := by
  let _ : DecidablePred E := dE
  let _ : DecidablePred F := dF
  have build (L : {L // E L}) : ∃ K : {K // F K},
      ∀ t, rankOf K.val t = reindex (rankOf L.val x) π (rankOf L.val t) := by
    let b := rankOf L.val x
    let key (t : P) := reindex b π (rankOf L.val t)
    have bound := hb L.val L.property
    have kb (t : P) : key t < Fintype.card P := by
      dsimp only [key, reindex]
      split
      · rename_i h
        have := (π ⟨rankOf L.val t-b, by omega⟩).isLt
        change b+n ≤ Fintype.card P at bound
        omega
      · exact rankOf_lt_card L.val t
    have ki : Function.Injective key := (reindex_injective b hi).comp (rankOf_injective L.val)
    have km : StrictMono key := by
      intro s t hst
      have old := rankOf_strictMono L.val hst
      by_cases hs : b ≤ rankOf L.val s ∧ rankOf L.val s < b+n
      · let i : Fin n := ⟨rankOf L.val s-b, by omega⟩
        have esi : b+i.val = rankOf L.val s := by dsimp [i]; omega
        by_cases ht : b ≤ rankOf L.val t ∧ rankOf L.val t < b+n
        · let j : Fin n := ⟨rankOf L.val t-b, by omega⟩
          have etj : b+j.val = rankOf L.val t := by dsimp [j]; omega
          have hlt : i < j := by change i.val < j.val; omega
          have ll := legal L.val L.property i j hlt (by
            rw [letter_eq L.val esi.symm, letter_eq L.val etj.symm]; exact hst)
          change reindex b π _ < reindex b π _
          rw [← esi, ← etj, reindex_at, reindex_at]
          exact Nat.add_lt_add_left ll b
        · change reindex b π _ < reindex b π _
          rw [← esi, reindex_at]
          have out : reindex b π (rankOf L.val t) = rankOf L.val t := by simp [reindex, ht]
          rw [out]
          have := (π i).isLt
          omega
      · by_cases ht : b ≤ rankOf L.val t ∧ rankOf L.val t < b+n
        · let j : Fin n := ⟨rankOf L.val t-b, by omega⟩
          have etj : b+j.val = rankOf L.val t := by dsimp [j]; omega
          change reindex b π _ < reindex b π _
          rw [← etj, reindex_at]
          have out : reindex b π (rankOf L.val s) = rankOf L.val s := by simp [reindex, hs]
          rw [out]
          omega
        · simpa [key, reindex, hs, ht] using old
    let K := LinearExt.ofRanks key kb ki km
    exact ⟨⟨K, target L.val L.property K (fun _ => rfl)⟩, fun _ => rfl⟩
  choose f hf using build
  apply probEvent_injection f
  intro L M he
  have eqr (t : P) := (hf L t).symm.trans ((congrArg (fun k : {K // F K} => rankOf k.val t) he).trans (hf M t))
  let zero : Fin n := ⟨0, hn⟩
  have start (K : LinearExt P) : reindex (rankOf K x) π (rankOf K x) =
      rankOf K x + (π zero).val := reindex_at (rankOf K x) π zero
  have ex := eqr x
  rw [start, start] at ex
  have eb : rankOf L.val x = rankOf M.val x := by omega
  apply Subtype.ext
  apply LinearExt.ext_rank
  intro t
  apply reindex_injective (rankOf M.val x) hi
  simpa only [← eb] using eqr t

/-- Relate the block coordinates to the target ranks for a specified word. -/
theorem moved_slot {n : ℕ} {x t : P} {L K : LinearExt P} {π : Fin n → Fin n}
    (hr : ∀ b, rankOf K b = reindex (rankOf L x) π (rankOf L b)) (i : Fin n)
    (ht : rankOf L t = rankOf L x + i.val) :
    rankOf K t = rankOf L x + (π i).val := by rw [hr, ht, reindex_at]

/-- The two ways of closing a gap of length two. An arbitrary predicate on the other
gap permits summing an entire tail without a cutoff. -/
def threeClass (x y z : P) (E : ℤ → Prop) (l : Bool) (L : LinearExt P) : Prop :=
  gap L x y = 2 ∧ 0 < gap L y z ∧ E (gap L y z) ∧ decide (x < letter L x 1) = l

def allow3 (l : Bool) (i j : Fin 3) : Bool :=
  match i.val, j.val with
  | 0, 1 => l
  | 1, 2 => !l
  | _, _ => false

theorem three_move {x y z : P} (hxy : IsIncomp x y) (E : ℤ → Prop) (l : Bool)
    (π : Fin 3 → Fin 3) (hi : Function.Injective π)
    (hl : ∀ i j, allow3 l i j = true → π i < π j) :
    probEvent P (threeClass x y z E l) ≤ mass x y z (fun i j =>
      i = (π 2).val - ((π 0).val : ℤ) ∧
      0 < j + (π 2).val - 2 ∧ E (j + (π 2).val - 2)) := by
  unfold mass
  refine block_injection (by decide : 0 < 3) x π hi _ _ ?_ ?_ ?_
  · intro L h
    have e := h.1
    have := rankOf_lt_card L y
    unfold gap at e
    omega
  · intro L h i j hij hij'
    have e := h.1
    unfold gap at e
    have h0 : letter L x 0 = x := letter_eq L (by omega)
    have h2 : letter L x 2 = y := letter_eq L (by omega)
    have bitL := h.2.2.2
    apply hl
    fin_cases i <;> fin_cases j <;> try exact (absurd hij (by decide))
    · change l = true
      rw [← bitL, decide_eq_true_eq]
      simpa only [h0] using hij'
    · exact (hxy.1 (by simpa only [h0, h2] using hij'.le)).elim
    · have hn : ¬ x < letter L x 1 := fun he =>
        hxy.1 (he.trans (by simpa only [h2] using hij')).le
      simp [allow3, ← bitL, hn]
  · intro L h K hr
    have e := h.1
    unfold gap at e
    have rx := moved_slot hr (0 : Fin 3) (t := x) (by omega)
    have ry := moved_slot hr (2 : Fin 3) (t := y) (by omega)
    have hz := h.2.1
    unfold gap at hz
    have out : ¬ (rankOf L x ≤ rankOf L z ∧ rankOf L z < rankOf L x+3) := by omega
    have rz : rankOf K z = rankOf L z := by simpa [reindex, out] using hr z
    have ej : gap K y z + (π 2).val - 2 = gap L y z := by unfold gap; omega
    refine ⟨by unfold gap; omega, ?_⟩
    rw [ej]
    exact ⟨h.2.1, h.2.2.1⟩

theorem two_switch {x y z : P} (hxy : IsIncomp x y) (E : ℤ → Prop) :
    mass x y z (fun i j => i = 2 ∧ 0 < j ∧ E j) ≤
      mass x y z (fun i j => i = 1 ∧ 0 < j ∧ E j) +
      mass x y z (fun i j => i = 1 ∧ 1 < j ∧ E (j-1)) := by
  have splitMass : mass x y z (fun i j => i = 2 ∧ 0 < j ∧ E j) =
      probEvent P (threeClass x y z E false) + probEvent P (threeClass x y z E true) := by
    rw [← probEvent_disjoint_union]
    · unfold mass
      apply probEvent_congr'
      intro L
      unfold threeClass
      cases decide (x < letter L x 1) <;> simp
    · intro L h k
      exact Bool.noConfusion (h.2.2.2.symm.trans k.2.2.2)
  rw [splitMass]
  apply add_le_add
  · refine (three_move hxy E false ![1,0,2] (by decide) (by decide)).trans_eq ?_
    unfold mass
    apply probEvent_congr'
    intro L
    change (_ = (2:ℤ)-1 ∧ 0 < _ + 2 - 2 ∧ E (_ + 2 - 2)) ↔ _
    simp
  · refine (three_move hxy E true ![0,2,1] (by decide) (by decide)).trans_eq ?_
    unfold mass
    apply probEvent_congr'
    intro L
    change (_ = (1:ℤ)-0 ∧ 0 < _ + 1 - 2 ∧ E (_ + 1 - 2)) ↔ _
    simp only [sub_zero, show ∀ j : ℤ, j+1-2 = j-1 by intro j; omega]
    constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨a, by omega, c⟩

theorem two_switch_right {x y z : P} (hyz : IsIncomp y z) (E : ℤ → Prop) :
    mass x y z (fun i j => j = 2 ∧ 0 < i ∧ E i) ≤
      mass x y z (fun i j => j = 1 ∧ 0 < i ∧ E i) +
      mass x y z (fun i j => j = 1 ∧ 1 < i ∧ E (i-1)) := by
  have h := two_switch (P := Pᵒᵈ) (x := OrderDual.toDual z) (y := OrderDual.toDual y)
    (z := OrderDual.toDual x) hyz E
  simpa only [mass_dual] using h

/-- In the four-letter source word the last free letter may be forced below the endpoint. -/
def fourClass (x y z : P) (r : Bool) (L : LinearExt P) : Prop :=
  gap L x y = 1 ∧ gap L y z = 2 ∧ decide (letter L x 2 < z) = r

def allow4 (r : Bool) (i j : Fin 4) : Bool :=
  match i.val, j.val with
  | 0, 2 | 1, 2 => !r
  | 2, 3 => r
  | _, _ => false

theorem four_move {x y z : P} (hxy : IsIncomp x y) (hyz : IsIncomp y z)
    (hxz : IsIncomp x z) (r : Bool) (π : Fin 4 → Fin 4) (hi : Function.Injective π)
    (hl : ∀ i j, allow4 r i j = true → π i < π j) :
    probEvent P (fourClass x y z r) ≤ cell x y z
      ((π 1).val - ((π 0).val : ℤ)) ((π 3).val - ((π 1).val : ℤ)) := by
  unfold cell mass
  refine block_injection (by decide : 0 < 4) x π hi _ _ ?_ ?_ ?_
  · intro L h
    obtain ⟨e,f,_⟩ := h
    unfold gap at e f
    have := rankOf_lt_card L z
    omega
  · intro L h i j hij hab
    obtain ⟨e,f,br⟩ := h
    unfold gap at e f
    let v : Fin 4 → P := ![x, y, letter L x 2, z]
    have p0 : letter L x 0 = x := letter_eq L (by omega)
    have pm : letter L x 1 = y := letter_eq L (by omega)
    have pn : letter L x 3 = z := letter_eq L (by omega)
    have coords (k : Fin 4) : letter L x k.val = v k := by
      fin_cases k <;> first | exact p0 | exact pm | exact pn | rfl
    rw [coords i, coords j] at hab
    apply hl
    fin_cases i <;> fin_cases j <;> try exact (absurd hij (by decide))
    · exact (hxy.1 hab.le).elim
    · have hn : ¬ letter L x 2 < z := fun hz => hxz.1 (hab.trans hz).le
      simp [allow4, ← br, hn]
    · exact (hxz.1 hab.le).elim
    · have hn : ¬ letter L x 2 < z := fun hz => hyz.1 (hab.trans hz).le
      simp [allow4, ← br, hn]
    · exact (hyz.1 hab.le).elim
    · change r = true
      exact br.symm.trans (decide_eq_true hab)
  · intro L h K hr
    obtain ⟨e,f,_⟩ := h
    unfold gap at e f
    have := moved_slot hr (0 : Fin 4) (t := x) (by omega)
    have := moved_slot hr (1 : Fin 4) (t := y) (by omega)
    have := moved_slot hr (3 : Fin 4) (t := z) (by omega)
    constructor <;> unfold gap <;> omega

/-- The bits of the five-letter source word record the two potentially forced endpoint
comparisons. The forward comparisons below include every possible comparison in that word. -/
def fiveClass (x y z : P) (l r : Bool) (L : LinearExt P) : Prop :=
  gap L x y = 2 ∧ gap L y z = 2 ∧ decide (x < letter L x 1) = l ∧ decide (letter L x 3 < z) = r

def allow5 (l r : Bool) (i j : Fin 5) : Bool :=
  match i.val, j.val with
  | 0, 1 => l
  | 0, 3 | 2, 3 => !r
  | 1, 2 | 1, 4 => !l
  | 1, 3 => !(l && r)
  | 3, 4 => r
  | _, _ => false

theorem five_move {x y z : P} (hxy : IsIncomp x y) (hyz : IsIncomp y z)
    (hxz : IsIncomp x z) (l r : Bool) (π : Fin 5 → Fin 5) (hi : Function.Injective π)
    (hl : ∀ i j, allow5 l r i j = true → π i < π j) :
    probEvent P (fiveClass x y z l r) ≤ cell x y z
      ((π 2).val - ((π 0).val : ℤ)) ((π 4).val - ((π 2).val : ℤ)) := by
  unfold cell mass
  refine block_injection (by decide : 0 < 5) x π hi _ _ ?_ ?_ ?_
  · intro L h
    obtain ⟨e,f,_,_⟩ := h
    unfold gap at e f
    have := rankOf_lt_card L z
    omega
  · intro L h i j hij hab
    obtain ⟨e,f,bl,br⟩ := h
    unfold gap at e f
    let v : Fin 5 → P := ![x, letter L x 1, y, letter L x 3, z]
    have p0 : letter L x 0 = x := letter_eq L (by omega)
    have pm : letter L x 2 = y := letter_eq L (by omega)
    have pn : letter L x 4 = z := letter_eq L (by omega)
    have coords (k : Fin 5) : letter L x k.val = v k := by
      fin_cases k <;> first | exact p0 | exact pm | exact pn | rfl
    rw [coords i, coords j] at hab
    apply hl
    fin_cases i <;> fin_cases j <;> try exact (absurd hij (by decide))
    · change l = true
      exact bl.symm.trans (decide_eq_true hab)
    · exact (hxy.1 hab.le).elim
    · have hn : ¬ letter L x 3 < z := fun hz => hxz.1 (hab.trans hz).le
      simp [allow5, ← br, hn]
    · exact (hxz.1 hab.le).elim
    · have hn : ¬ x < letter L x 1 := fun hx => hxy.1 (hx.trans hab).le
      simp [allow5, ← bl, hn]
    · change (!(l && r)) = true
      by_cases hxu : x < letter L x 1
      · have hn : ¬ letter L x 3 < z := fun hw => hxz.1 ((hxu.trans hab).trans hw).le
        simp [← bl, ← br, hxu, hn]
      · simp [← bl, hxu]
    · have hn : ¬ x < letter L x 1 := fun hx => hxz.1 (hx.trans hab).le
      simp [allow5, ← bl, hn]
    · have hn : ¬ letter L x 3 < z := fun hz => hyz.1 (hab.trans hz).le
      simp [allow5, ← br, hn]
    · exact (hyz.1 hab.le).elim
    · change r = true
      exact br.symm.trans (decide_eq_true hab)
  · intro L h K hr
    obtain ⟨e,f,_,_⟩ := h
    unfold gap at e f
    have := moved_slot hr (0 : Fin 5) (t := x) (by omega)
    have := moved_slot hr (2 : Fin 5) (t := y) (by omega)
    have := moved_slot hr (4 : Fin 5) (t := z) (by omega)
    constructor <;> unfold gap <;> omega

noncomputable def C (x y z : P) := cell x y z 1 1
noncomputable def κ₁ (x y z : P) := cell x y z (-2) 3
noncomputable def κ₂ (x y z : P) := cell x y z 3 (-2)
noncomputable def α₁ (x y z : P) := min (C x y z) (κ₁ x y z)
noncomputable def α₂ (x y z : P) := min (C x y z) (κ₂ x y z)
noncomputable def α (x y z : P) := α₁ x y z + α₂ x y z
noncomputable def α₀ (x y z : P) := min (α₁ x y z) (α₂ x y z)
noncomputable def η (x y z : P) := cell x y z 1 2 + cell x y z 2 1
noncomputable def A (x y z : P) := mass x y z fun i j => 0 < i ∧ 0 < j
noncomputable def arm₁ (x y z : P) := mass x y z fun i j => i = 1 ∧ 0 < j
noncomputable def arm₂ (x y z : P) := mass x y z fun i j => j = 1 ∧ 0 < i
noncomputable def R (x y z : P) := arm₁ x y z + arm₂ x y z
noncomputable def m₁ (x y z : P) := mass x y z fun i j => i ≤ -2 ∧ 0 < i+j
noncomputable def m₂ (x y z : P) := mass x y z fun i j => j ≤ -2 ∧ 0 < i+j
noncomputable def ω (x y z : P) := mass x y z fun i j => i+j < 0 ∧ (0 < i ∨ 0 < j)
noncomputable def ν (x y z : P) := (mass x y z fun i j => i < 0 ∧ j < 0) - C x y z
noncomputable def ι (x y z : P) := (mass x y z fun i j => i ≤ -2 ∧ j < 0) +
  mass x y z fun i j => i < 0 ∧ j ≤ -2
noncomputable def r₁ (x y : P) := probLt P y x * edge_s P x y
noncomputable abbrev r₂ (y z : P) : ℝ := r₁ y z
noncomputable def rSum (x y z : P) := r₁ x y + r₂ y z
noncomputable def σ (x y z : P) := probLt P y x + probLt P z y
noncomputable def χ (x y z : P) := (1-edge_s P x y)*r₁ x y + (1-edge_s P y z)*r₂ y z
noncomputable def J (x y z : P) := pair_excess P x y + pair_excess P y z
noncomputable def T₀ (x y z : P) := probLt P y x * edge_s P x y ^ 2 / (1-edge_s P x y) +
  probLt P z y * edge_s P y z ^ 2 / (1-edge_s P y z)

theorem cell12 {x y z : P} (hx : IsIncomp x y) (hy : IsIncomp y z) (hz : IsIncomp x z) :
    cell x y z 1 2 ≤ C x y z + α₁ x y z := by
  have eq : cell x y z 1 2 = probEvent P (fourClass x y z false) + probEvent P (fourClass x y z true) := by
    rw [← probEvent_disjoint_union]
    · unfold cell mass
      apply probEvent_congr'
      intro L
      unfold fourClass
      cases decide (letter L x 2 < z) <;> simp
    · intro L h k
      exact Bool.noConfusion (h.2.2.symm.trans k.2.2)
  rw [eq]
  exact add_le_add (four_move hx hy hz false ![0,1,3,2] (by decide) (by decide))
    (le_min (four_move hx hy hz true ![1,2,0,3] (by decide) (by decide))
      (four_move hx hy hz true ![2,0,1,3] (by decide) (by decide)))

theorem cell_transpose (x y z : P) (i j : ℤ) :
    cell (P := Pᵒᵈ) (OrderDual.toDual z) (OrderDual.toDual y) (OrderDual.toDual x) i j =
      cell x y z j i := by
  unfold cell
  rw [mass_dual]
  unfold mass
  exact probEvent_congr' fun _ => and_comm

theorem cell21 {x y z : P} (hx : IsIncomp x y) (hy : IsIncomp y z) (hz : IsIncomp x z) :
    cell x y z 2 1 ≤ C x y z + α₂ x y z := by
  have h := cell12 (P := Pᵒᵈ) (x := OrderDual.toDual z) (y := OrderDual.toDual y)
    (z := OrderDual.toDual x) hy hx hz
  simpa only [α₁, α₂, C, κ₁, κ₂, cell_transpose] using h

theorem cell22 {x y z : P} (hx : IsIncomp x y) (hy : IsIncomp y z) (hz : IsIncomp x z) :
    cell x y z 2 2 ≤ C x y z + α x y z + α₀ x y z := by
  let M (l r : Bool) := probEvent P (fiveClass x y z l r)
  have partition : cell x y z 2 2 = M false false + M false true + M true false + M true true := by
    have p1 : probEvent P (fun L => fiveClass x y z false false L ∨ fiveClass x y z false true L) =
        M false false + M false true :=
      probEvent_disjoint_union P _ _ fun _ h k => Bool.noConfusion (h.2.2.2.symm.trans k.2.2.2)
    have p2 : probEvent P (fun L => fiveClass x y z true false L ∨ fiveClass x y z true true L) =
        M true false + M true true :=
      probEvent_disjoint_union P _ _ fun _ h k => Bool.noConfusion (h.2.2.2.symm.trans k.2.2.2)
    have p3 : cell x y z 2 2 =
        probEvent P (fun L => fiveClass x y z false false L ∨ fiveClass x y z false true L) +
        probEvent P (fun L => fiveClass x y z true false L ∨ fiveClass x y z true true L) := by
      rw [← probEvent_disjoint_union]
      · unfold cell mass
        apply probEvent_congr'
        intro L
        unfold fiveClass
        cases decide (x < letter L x 1) <;> cases decide (letter L x 3 < z) <;> simp
      · intro L h k
        rcases h with h | h <;> rcases k with k | k <;>
          exact Bool.noConfusion (h.2.2.1.symm.trans k.2.2.1)
    linarith only [p1, p2, p3]
  have a0 : M false false ≤ C x y z := five_move hx hy hz false false ![1,0,2,4,3] (by decide) (by decide)
  have a1 : M false true ≤ α₁ x y z := le_min
    (five_move hx hy hz false true ![2,0,3,1,4] (by decide) (by decide))
    (five_move hx hy hz false true ![3,0,1,2,4] (by decide) (by decide))
  have a2 : M true false ≤ α₂ x y z := le_min
    (five_move hx hy hz true false ![0,3,1,4,2] (by decide) (by decide))
    (five_move hx hy hz true false ![0,2,3,4,1] (by decide) (by decide))
  have c3 := five_move hx hy hz true true ![1,4,2,0,3] (by decide) (by decide)
  have a3 : M true true ≤ α₀ x y z := le_min
    (le_min c3 (five_move hx hy hz true true ![2,4,0,1,3] (by decide) (by decide)))
    (le_min c3 (five_move hx hy hz true true ![1,3,4,0,2] (by decide) (by decide)))
  unfold α
  linarith only [partition, a0, a1, a2, a3]

theorem nonadj_mass {x y : P} (h : IsIncomp x y) :
    r₁ x y = probEvent P (fun L => gap L x y ≤ -2) := by
  have splitMass : probLt P y x = probAdj P y x + probEvent P (fun L => gap L x y ≤ -2) := by
    dsimp only [probLt, probAdj]
    win_count P L
    word_arith
  have b := pair_beta_eq h
  change probAdj P x y = probLt P y x * (1-pair_s P x y) at b
  rw [probAdj_symm h] at b
  unfold r₁
  rw [edge_s_incomp h]
  nlinarith only [splitMass, b]

/-- An intervening letter forces a nonadjacent reversal, as used on a past crossing. -/
theorem intervening_reversal {x y t : P} (h : IsIncomp x y) (E : LinearExt P → Prop)
    [DecidablePred E] (between : ∀ L, E L → rankOf L y < rankOf L t ∧ rankOf L t < rankOf L x) :
    probEvent P E ≤ probLt P y x * edge_s P x y := by
  change probEvent P E ≤ r₁ x y
  rw [nonadj_mass h]
  apply probEvent_mono
  intro L e
  have := between L e
  unfold gap
  omega

theorem A_count {x y z : P} (hx : x ≠ y) (hy : y ≠ z) :
    A x y z = 1-σ x y z+C x y z+ν x y z := by
  unfold ν
  suffices e : A x y z = 1 - σ x y z + mass x y z (fun i j => i < 0 ∧ j < 0) by linarith
  dsimp only [A, mass, σ, probLt]
  win_count P L
  have := (rankOf_injective L).ne hx
  have := (rankOf_injective L).ne hy
  word_arith

theorem reversal_count {x y z : P} (hx : IsIncomp x y) (hy : IsIncomp y z) (hz : x ≠ z) :
    rSum x y z = m₁ x y z + m₂ x y z + ω x y z + ι x y z := by
  rw [rSum, r₂, nonadj_mass hx, nonadj_mass hy]
  dsimp only [m₁, m₂, ω, ι, mass]
  win_count P L
  have := (rankOf_injective L).ne hx.ne
  have := (rankOf_injective L).ne hy.ne
  have := (rankOf_injective L).ne hz
  word_arith

theorem arm_count {x y z : P} (hx : IsIncomp x y) (hy : IsIncomp y z) (hz : x ≠ z) :
    R x y z = σ x y z - rSum x y z - 2*(C x y z + ν x y z) + ι x y z := by
  have l : arm₁ x y z = mass x y z (fun i j => i = -1 ∧ 0 < i+j) :=
    swap_left hx hz.symm hy.ne.symm (by swap_arith) (by swap_arith) (by swap_arith)
  have r : arm₂ x y z = mass x y z (fun i j => j = -1 ∧ 0 < i+j) :=
    swap_right hy hx.ne hz (by swap_arith) (by swap_arith) (by swap_arith)
  rw [R, l, r, rSum, r₂, nonadj_mass hx, nonadj_mass hy]
  dsimp only [ν, ι, C, cell, mass, σ, probLt]
  win_count P L
  have := (rankOf_injective L).ne hx.ne
  have := (rankOf_injective L).ne hy.ne
  have := (rankOf_injective L).ne hz
  word_arith

/-- The other five contiguous words, obtained by adjacent transpositions. -/
theorem contiguous {x y z : P} (hx : IsIncomp x y) (hy : IsIncomp y z) (hz : IsIncomp x z) :
    C x y z = cell x y z (-1) 2 ∧ C x y z = cell x y z 2 (-1) ∧
    C x y z = cell x y z (-2) 1 ∧ C x y z = cell x y z 1 (-2) ∧ C x y z = cell x y z (-1) (-1) := by
  have l : C x y z = cell x y z (-1) 2 := by
    unfold C cell
    exact swap_left hx hz.ne.symm hy.ne.symm (by swap_arith) (by swap_arith) (by swap_arith)
  have r : C x y z = cell x y z 2 (-1) := by
    unfold C cell
    exact swap_right hy hx.ne hz.ne (by swap_arith) (by swap_arith) (by swap_arith)
  have ll : C x y z = cell x y z (-2) 1 := by
    refine l.trans ?_
    unfold cell
    exact swap_outer hz hx.ne.symm hy.ne (by swap_arith) (by swap_arith) (by swap_arith)
  have rr : C x y z = cell x y z 1 (-2) := by
    refine r.trans ?_
    unfold cell
    exact swap_outer hz hx.ne.symm hy.ne (by swap_arith) (by swap_arith) (by swap_arith)
  have lr : C x y z = cell x y z (-1) (-1) := by
    refine ll.trans ?_
    unfold cell
    exact swap_right hy hx.ne hz.ne (by swap_arith) (by swap_arith) (by swap_arith)
  exact ⟨l, r, ll, rr, lr⟩

theorem iota_bounds {x y z : P} (hx : IsIncomp x y) (hy : IsIncomp y z) (hz : IsIncomp x z) :
    ν x y z ≤ ι x y z ∧ ι x y z ≤ 2*ν x y z := by
  rw [ν, (contiguous hx hy hz).2.2.2.2]
  dsimp only [ι, cell, mass]
  constructor <;> win_count P L <;> word_arith

theorem r_kappa {x y z : P} (hx : IsIncomp x y) (hy : IsIncomp y z) (hz : IsIncomp x z) :
    C x y z + 2*κ₁ x y z ≤ r₁ x y ∧ C x y z + 2*κ₂ x y z ≤ r₁ y z := by
  have e := contiguous hx hy hz
  have l : κ₁ x y z = cell x y z (-3) 2 := by
    unfold κ₁ cell
    exact swap_outer hz hx.ne.symm hy.ne (by swap_arith) (by swap_arith) (by swap_arith)
  have r : κ₂ x y z = cell x y z 2 (-3) := by
    unfold κ₂ cell
    exact swap_outer hz hx.ne.symm hy.ne (by swap_arith) (by swap_arith) (by swap_arith)
  constructor
  · rw [two_mul, e.2.2.1, nonadj_mass hx]
    nth_rw 2 [l]
    dsimp only [κ₁, cell, mass]
    win_count P L
    word_arith
  · rw [two_mul, e.2.2.2.1, nonadj_mass hy]
    nth_rw 2 [r]
    dsimp only [κ₂, cell, mass]
    win_count P L
    word_arith

theorem mass_congr (x y z : P) {E F : ℤ → ℤ → Prop} (h : ∀ i j, E i j ↔ F i j) :
    mass x y z E = mass x y z F := probEvent_congr P fun L => h (gap L x y) (gap L y z)

local macro "mass_arith" : tactic => `(tactic| (apply mass_congr; intro i j; dsimp -failIfUnchanged only; omega))

theorem cell2j {x y z : P} (hx : IsIncomp x y) (j : ℤ) (hj : 0 < j) :
    cell x y z 2 j ≤ cell x y z 1 j + cell x y z 1 (j+1) := by
  calc
    _ = mass x y z (fun i t => i = 2 ∧ 0 < t ∧ t = j) := by mass_arith
    _ ≤ _ := two_switch hx (fun t => t = j)
    _ = _ := congrArg₂ (· + ·) (by mass_arith) (by mass_arith)

theorem celli2 {x y z : P} (hy : IsIncomp y z) (i : ℤ) (hi : 0 < i) :
    cell x y z i 2 ≤ cell x y z i 1 + cell x y z (i+1) 1 := by
  have h := cell2j (P := Pᵒᵈ) (x := OrderDual.toDual z) (y := OrderDual.toDual y)
    (z := OrderDual.toDual x) hy i hi
  simpa only [cell_transpose] using h

noncomputable def seconds (x y z : P) := (mass x y z fun i j => i = 2 ∧ 0 < j) +
  mass x y z fun i j => j = 2 ∧ 0 < i

theorem seconds_bound {x y z : P} (hx : IsIncomp x y) (hy : IsIncomp y z) :
    seconds x y z ≤ 2*R x y z - 4*C x y z := by
  have h1 : seconds x y z = η x y z + ((mass x y z fun i j => i = 2 ∧ 0 < j ∧ 2 ≤ j) +
      mass x y z fun i j => j = 2 ∧ 0 < i ∧ 2 ≤ i) := by
    dsimp only [seconds, η, cell, mass]
    win_count P L
    word_arith
  have h2 := add_le_add_left (add_le_add (two_switch (z := z) hx (fun j => 2 ≤ j))
      (two_switch_right (x := x) hy (fun i => 2 ≤ i))) (η x y z)
  have h3 : η x y z + ((mass x y z (fun i j => i = 1 ∧ 0 < j ∧ 2 ≤ j) +
        mass x y z (fun i j => i = 1 ∧ 1 < j ∧ 2 ≤ j - 1)) +
      (mass x y z (fun i j => j = 1 ∧ 0 < i ∧ 2 ≤ i) +
        mass x y z (fun i j => j = 1 ∧ 1 < i ∧ 2 ≤ i - 1))) = 2*R x y z - 4*C x y z := by
    have hlhs : avg P (fun L =>
        (bit (gap L x y = 1 ∧ gap L y z = 2) + bit (gap L x y = 2 ∧ gap L y z = 1)) +
        ((bit (gap L x y = 1 ∧ 0 < gap L y z ∧ 2 ≤ gap L y z) +
          bit (gap L x y = 1 ∧ 1 < gap L y z ∧ 2 ≤ gap L y z - 1)) +
         (bit (gap L y z = 1 ∧ 0 < gap L x y ∧ 2 ≤ gap L x y) +
          bit (gap L y z = 1 ∧ 1 < gap L x y ∧ 2 ≤ gap L x y - 1)))) =
        η x y z + ((mass x y z (fun i j => i = 1 ∧ 0 < j ∧ 2 ≤ j) +
          mass x y z (fun i j => i = 1 ∧ 1 < j ∧ 2 ≤ j - 1)) +
        (mass x y z (fun i j => j = 1 ∧ 0 < i ∧ 2 ≤ i) +
          mass x y z (fun i j => j = 1 ∧ 1 < i ∧ 2 ≤ i - 1))) := by
      simp only [η, cell, mass, avg, Int.cast_add, expectation_add, ← avg_event]
    have hrhs : avg P (fun L =>
        2 * (bit (gap L x y = 1 ∧ 0 < gap L y z) + bit (gap L y z = 1 ∧ 0 < gap L x y)) -
        4 * bit (gap L x y = 1 ∧ gap L y z = 1)) = 2 * R x y z - 4 * C x y z := by
      simp only [R, arm₁, arm₂, C, cell, mass, avg, Int.cast_sub, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, expectation_sub, expectation_add, expectation_mul, ← avg_event]
    refine count_eq hlhs hrhs (fun L => ?_)
    generalize gap L x y = i
    generalize gap L y z = j
    have bands (d : ℤ) : d ≤ 0 ∨ d = 1 ∨ d = 2 ∨ 3 ≤ d := by omega
    rcases bands i with hi | rfl | rfl | hi
    · have hi1 : i ≠ 1 := by omega
      have hi2 : i ≠ 2 := by omega
      have hi3 : ¬ 0 < i := by omega
      have hi4 : ¬ 1 < i := by omega
      simp only [bit, hi1, hi2, hi3, hi4, false_and, and_false, ↓reduceIte]
      omega
    · rcases bands j with hj | rfl | rfl | hj
      · have hj1 : j ≠ 1 := by omega
        have hj2 : j ≠ 2 := by omega
        have hj3 : ¬ 0 < j := by omega
        have hj4 : ¬ 1 < j := by omega
        simp only [bit, hj1, hj2, hj3, hj4, false_and, and_false, ↓reduceIte]
        omega
      · simp only [bit]; norm_num
      · simp only [bit]; norm_num
      · have hj1 : j ≠ 1 := by omega
        have hj2 : j ≠ 2 := by omega
        have hj3 : 0 < j := by omega
        have hj4 : 1 < j := by omega
        have hj5 : 2 ≤ j := by omega
        have hj6 : 2 ≤ j - 1 := by omega
        simp only [bit, hj1, hj2, hj3, hj4, hj5, hj6, false_and, and_false, and_true, ↓reduceIte]
        norm_num
    · rcases bands j with hj | rfl | rfl | hj
      · have hj1 : j ≠ 1 := by omega
        have hj2 : j ≠ 2 := by omega
        have hj3 : ¬ 0 < j := by omega
        have hj4 : ¬ 1 < j := by omega
        simp only [bit, hj1, hj2, hj3, hj4, false_and, and_false, ↓reduceIte]
        omega
      · simp only [bit]; norm_num
      · simp only [bit]; norm_num
      · have hj1 : j ≠ 1 := by omega
        have hj2 : j ≠ 2 := by omega
        simp only [bit, hj1, hj2, false_and, and_false, ↓reduceIte]
        norm_num
    · have hi1 : i ≠ 1 := by omega
      have hi2 : i ≠ 2 := by omega
      have hi3 : 0 < i := by omega
      have hi4 : 1 < i := by omega
      have hi5 : 2 ≤ i := by omega
      have hi6 : 2 ≤ i - 1 := by omega
      rcases bands j with hj | rfl | rfl | hj
      · have hj1 : j ≠ 1 := by omega
        have hj2 : j ≠ 2 := by omega
        have hj3 : ¬ 0 < j := by omega
        have hj4 : ¬ 1 < j := by omega
        simp only [bit, hi1, hi2, hj1, hj2, hj3, hj4, false_and, and_false, ↓reduceIte]
        omega
      · simp only [bit, hi1, hi2, hi3, hi4, hi5, hi6, false_and, and_true, ↓reduceIte]
        norm_num
      · simp only [bit, hi1, hi2, false_and, ↓reduceIte]
        norm_num
      · have hj1 : j ≠ 1 := by omega
        have hj2 : j ≠ 2 := by omega
        simp only [bit, hi1, hi2, hj1, hj2, false_and, and_false, ↓reduceIte]
        norm_num
  linarith only [h1, h2, h3]

/-- The kth level on the two adjacent arms and its image on the reversed orders. -/
noncomputable def arms (x y z : P) (k : ℤ) := (mass x y z fun i j => i = 1 ∧ k ≤ j) +
  mass x y z fun i j => j = 1 ∧ k ≤ i

theorem arms_swapped {x y z : P} (hx : IsIncomp x y) (hy : IsIncomp y z) (hz : x ≠ z) (k : ℤ) :
    arms x y z k = (mass x y z fun i j => i = -1 ∧ k ≤ i+j) +
      mass x y z fun i j => j = -1 ∧ k ≤ i+j := by
  exact congrArg₂ (· + ·)
    (swap_left hx hz.symm hy.ne.symm (by swap_arith) (by swap_arith) (by swap_arith))
    (swap_right hy hx.ne hz (by swap_arith) (by swap_arith) (by swap_arith))

theorem arms_levels (x y z : P) :
    arms x y z 2 = R x y z - 2*C x y z ∧ arms x y z 3 = R x y z - 2*C x y z - η x y z := by
  dsimp only [arms, R, arm₁, arm₂, C, η, cell, mass]
  constructor <;> win_count P L <;> word_arith

noncomputable def middle_excess (x y z : P) := avg P fun L =>
  let i := gap L x y
  let j := gap L y z
  if 0 < i ∧ 0 < j then max (i-2) 0 + max (j-2) 0 else 0

theorem grouped_excess {x y z : P} (hx : IsIncomp x y) (hy : IsIncomp y z) (hz : x ≠ z) :
    middle_excess x y z + arms x y z 2 + arms x y z 3 + 2*(m₁ x y z + m₂ x y z) -
      (κ₁ x y z + κ₂ x y z) ≤ J x y z := by
  rw [arms_swapped hx hy hz, arms_swapped hx hy hz]
  dsimp only [middle_excess, m₁, m₂, κ₁, κ₂, cell, mass, J]
  win_count P L
  word_arith

theorem exceptional_credit (x y z : P) :
    α x y z ≤ 2*(m₁ x y z + m₂ x y z) - (κ₁ x y z + κ₂ x y z) := by
  have l : κ₁ x y z ≤ m₁ x y z := by
    unfold κ₁ cell m₁ mass
    exact probEvent_mono' fun L h => by obtain ⟨e,f⟩ := h; constructor <;> omega
  have r : κ₂ x y z ≤ m₂ x y z := by
    unfold κ₂ cell m₂ mass
    exact probEvent_mono' fun L h => by obtain ⟨e,f⟩ := h; constructor <;> omega
  have hα := add_le_add (min_le_right (C x y z) (κ₁ x y z)) (min_le_right (C x y z) (κ₂ x y z))
  change α x y z ≤ κ₁ x y z + κ₂ x y z at hα
  linarith

theorem eta_bound {x y z : P} (hx : IsIncomp x y) (hy : IsIncomp y z) (hz : IsIncomp x z) :
    η x y z ≤ 2*C x y z + α x y z := by
  unfold η α
  linarith only [cell12 hx hy hz, cell21 hx hy hz]

/-- First count of the positive excess, including the nonadjacent reversals. -/
theorem credit_I {x y z : P} (hx : IsIncomp x y) (hy : IsIncomp y z) (hz : IsIncomp x z) :
    2 - 3*σ x y z + rSum x y z + 2*C x y z + 4*ν x y z - ι x y z ≤ J x y z := by
  have mid : 2*A x y z - R x y z - seconds x y z ≤ middle_excess x y z := by
    dsimp only [A, R, arm₁, arm₂, seconds, middle_excess, mass]
    win_count P L
    word_arith
  obtain ⟨l,r⟩ := arms_levels x y z
  linarith only [mid, seconds_bound hx hy, l, r, exceptional_credit x y z,
    grouped_excess hx hy hz.ne, eta_bound hx hy hz, A_count (z := z) hx.ne hy.ne,
    arm_count hx hy hz.ne]

/-- Second count, including the two deficit cells covered by transposed short-gap switches. -/
theorem credit_II {x y z : P} (hx : IsIncomp x y) (hy : IsIncomp y z) (hz : IsIncomp x z) :
    2 - 2*σ x y z - 4*C x y z - 2*α x y z - 2*α₀ x y z + 2*ν x y z ≤ J x y z := by
  have groups : 2*A x y z - 2*C x y z - 2*cell x y z 2 2 - η x y z -
      cell x y z 2 3 - cell x y z 3 2 + cell x y z 1 3 + cell x y z 1 4 +
      cell x y z 3 1 + cell x y z 4 1 ≤ middle_excess x y z + arms x y z 2 + arms x y z 3 := by
    let b (p : Prop) : ℤ := bit p
    have hlhs : avg P (fun L =>
        2 * bit (0 < gap L x y ∧ 0 < gap L y z) - 2 * bit (gap L x y = 1 ∧ gap L y z = 1) -
        2 * bit (gap L x y = 2 ∧ gap L y z = 2) -
        (bit (gap L x y = 1 ∧ gap L y z = 2) + bit (gap L x y = 2 ∧ gap L y z = 1)) -
        bit (gap L x y = 2 ∧ gap L y z = 3) - bit (gap L x y = 3 ∧ gap L y z = 2) +
        bit (gap L x y = 1 ∧ gap L y z = 3) + bit (gap L x y = 1 ∧ gap L y z = 4) +
        bit (gap L x y = 3 ∧ gap L y z = 1) + bit (gap L x y = 4 ∧ gap L y z = 1)) =
        2*A x y z - 2*C x y z - 2*cell x y z 2 2 - η x y z -
        cell x y z 2 3 - cell x y z 3 2 + cell x y z 1 3 + cell x y z 1 4 +
        cell x y z 3 1 + cell x y z 4 1 := by
      simp only [A, C, η, cell, mass, avg, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
        expectation_add, expectation_sub, expectation_mul, ← avg_event]
    have hrhs : avg P (fun L =>
        (if 0 < gap L x y ∧ 0 < gap L y z then max (gap L x y - 2) 0 + max (gap L y z - 2) 0 else 0) +
        (bit (gap L x y = 1 ∧ 2 ≤ gap L y z) + bit (gap L y z = 1 ∧ 2 ≤ gap L x y)) +
        (bit (gap L x y = 1 ∧ 3 ≤ gap L y z) + bit (gap L y z = 1 ∧ 3 ≤ gap L x y))) =
        middle_excess x y z + arms x y z 2 + arms x y z 3 := by
      simp only [middle_excess, arms, mass, avg, Int.cast_add, expectation_add, ← avg_event]
    have pt (i j : ℤ) :
        2 * b (0 < i ∧ 0 < j) - 2 * b (i = 1 ∧ j = 1) - 2 * b (i = 2 ∧ j = 2) -
        (b (i = 1 ∧ j = 2) + b (i = 2 ∧ j = 1)) - b (i = 2 ∧ j = 3) - b (i = 3 ∧ j = 2) +
        b (i = 1 ∧ j = 3) + b (i = 1 ∧ j = 4) + b (i = 3 ∧ j = 1) + b (i = 4 ∧ j = 1) ≤
        (if 0 < i ∧ 0 < j then max (i - 2) 0 + max (j - 2) 0 else 0) +
        (b (i = 1 ∧ 2 ≤ j) + b (j = 1 ∧ 2 ≤ i)) +
        (b (i = 1 ∧ 3 ≤ j) + b (j = 1 ∧ 3 ≤ i)) := by
      have b0 {p : Prop} (h : ¬ p) : b p = 0 := by simp [b, bit, h]
      have b1 {p : Prop} (h : p) : b p = 1 := by simp [b, bit, h]
      by_cases hp : 0 < i ∧ 0 < j
      · rw [b1 hp]
        simp only [hp]
        have hi : (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) ∨ 5 ≤ i := by omega
        have hj : (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) ∨ 5 ≤ j := by omega
        rcases hi with (rfl | rfl | rfl | rfl) | hi
        · rcases hj with (rfl | rfl | rfl | rfl) | hj
          · simp only [b, bit]; norm_num
          · simp only [b, bit]; norm_num
          · simp only [b, bit]; norm_num
          · simp only [b, bit]; norm_num
          · have h1 : j ≠ 1 := by omega
            have h2 : j ≠ 2 := by omega
            have h3 : j ≠ 3 := by omega
            have h4 : j ≠ 4 := by omega
            have h5 : 2 ≤ j := by omega
            have h6 : 3 ≤ j := by omega
            simp only [b, bit, h1, h2, h3, h4, h5, h6, false_and, and_false, and_true, ↓reduceIte]
            norm_num; omega
        · rcases hj with (rfl | rfl | rfl | rfl) | hj
          · simp only [b, bit]; norm_num
          · simp only [b, bit]; norm_num
          · simp only [b, bit]; norm_num
          · simp only [b, bit]; norm_num
          · have h1 : j ≠ 1 := by omega
            have h2 : j ≠ 2 := by omega
            have h3 : j ≠ 3 := by omega
            have h4 : j ≠ 4 := by omega
            simp only [b, bit, h1, h2, h3, h4, false_and, and_false, ↓reduceIte]
            norm_num; omega
        · rcases hj with (rfl | rfl | rfl | rfl) | hj
          · simp only [b, bit]; norm_num
          · simp only [b, bit]; norm_num
          · simp only [b, bit]; norm_num
          · simp only [b, bit]; norm_num
          · have h1 : j ≠ 1 := by omega
            have h2 : j ≠ 2 := by omega
            have h3 : j ≠ 3 := by omega
            have h4 : j ≠ 4 := by omega
            simp only [b, bit, h1, h2, h3, h4, false_and, and_false, ↓reduceIte]
            norm_num; omega
        · rcases hj with (rfl | rfl | rfl | rfl) | hj
          · simp only [b, bit]; norm_num
          · simp only [b, bit]; norm_num
          · simp only [b, bit]; norm_num
          · simp only [b, bit]; norm_num
          · have h1 : j ≠ 1 := by omega
            have h2 : j ≠ 2 := by omega
            have h3 : j ≠ 3 := by omega
            have h4 : j ≠ 4 := by omega
            simp only [b, bit, h1, h2, h3, h4, false_and, and_false, ↓reduceIte]
            norm_num
        · have g1 : i ≠ 1 := by omega
          have g2 : i ≠ 2 := by omega
          have g3 : i ≠ 3 := by omega
          have g4 : i ≠ 4 := by omega
          have g5 : 2 ≤ i := by omega
          have g6 : 3 ≤ i := by omega
          rcases hj with (rfl | rfl | rfl | rfl) | hj
          · simp only [b, bit, g1, g2, g3, g4, g5, g6, false_and, and_true, ↓reduceIte]
            norm_num; omega
          · simp only [b, bit, g1, g2, g3, g4, false_and, ↓reduceIte]
            norm_num; omega
          · simp only [b, bit, g1, g2, g3, g4, false_and, ↓reduceIte]
            norm_num; omega
          · simp only [b, bit, g1, g2, g3, g4, false_and, ↓reduceIte]
            norm_num
          · have h1 : j ≠ 1 := by omega
            have h2 : j ≠ 2 := by omega
            have h3 : j ≠ 3 := by omega
            have h4 : j ≠ 4 := by omega
            simp only [b, bit, g1, g2, g3, g4, h1, h2, h3, h4, false_and, and_false, ↓reduceIte]
            rw [max_eq_left (by omega : (0 : ℤ) ≤ i - 2), max_eq_left (by omega : (0 : ℤ) ≤ j - 2)]
            norm_num; omega
      · rw [b0 hp]
        simp only [hp]
        have h1 : ∀ p : Prop, (p → 0 < i ∧ 0 < j) → b p = 0 := fun _ h => b0 (fun e => hp (h e))
        rw [h1 _ (by omega), h1 _ (by omega), h1 _ (by omega), h1 _ (by omega),
          h1 _ (by omega), h1 _ (by omega), h1 _ (by omega), h1 _ (by omega),
          h1 _ (by omega), h1 _ (by omega), h1 _ (by omega), h1 _ (by omega),
          h1 _ (by omega), h1 _ (by omega)]
        norm_num
    exact count_le hlhs hrhs (fun L => pt (gap L x y) (gap L y z))
  have l : cell x y z 2 3 ≤ cell x y z 1 3 + cell x y z 1 4 := cell2j hx 3 (by decide)
  have r : cell x y z 3 2 ≤ cell x y z 3 1 + cell x y z 4 1 := celli2 hy 3 (by decide)
  linarith only [groups, l, r, exceptional_credit x y z, grouped_excess hx hy hz.ne,
    eta_bound hx hy hz, cell22 hx hy hz, A_count (z := z) hx.ne hy.ne]

theorem third_tail (facts : ClassicalOrderPolytopeFacts) {x y : P} (h : IsIncomp x y) :
    1 - 4*probLt P y x + 3*r₁ x y + (1-edge_s P x y)*r₁ x y ≤ posTail P x y 2 := by
  have p0 := posTail_step x y 0
  rw [posTail_zero, pair_c_one] at p0
  have p1 := posTail_step x y 1
  have u := pair_gap_two h
  have v := pair_b_two_lower facts h
  have b := pair_beta_eq h
  change pair_beta P x y = probLt P y x * (1-pair_s P x y) at b
  rw [b] at v u p0
  unfold r₁
  rw [edge_s_incomp h]
  nlinarith only [v, u, p0, p1, probLt_add_symm P h.ne]

theorem credit_III (facts : ClassicalOrderPolytopeFacts) {x y z : P}
    (hx : IsIncomp x y) (hy : IsIncomp y z) (hz : IsIncomp x z) :
    2 - 3*σ x y z + 2*rSum x y z + χ x y z - 8*C x y z + ι x y z - 2*ν x y z ≤ J x y z := by
  have tail : posTail P x y 2 + posTail P y z 2 + arms x y z 3 ≤ J x y z := by
    rw [arms_swapped hx hy hz.ne]
    dsimp only [posTail, mass, J]
    win_count P L
    word_arith
  have plus : 2-4*σ x y z+3*rSum x y z+χ x y z ≤ posTail P x y 2 + posTail P y z 2 := by
    unfold σ rSum χ r₂
    linarith only [third_tail facts hx, third_tail facts hy]
  have ee := eta_bound hx hy hz
  unfold α α₁ α₂ at ee
  linarith only [tail, plus, (arms_levels x y z).2, arm_count hx hy hz.ne, ee,
    min_le_left (C x y z) (κ₁ x y z), min_le_left (C x y z) (κ₂ x y z)]

theorem alpha_limits {x y z : P} (hx : IsIncomp x y) (hy : IsIncomp y z) (hz : IsIncomp x z) :
    let b := 2*α x y z + 2*α₀ x y z
    b ≤ 6*C x y z ∧ b ≤ 3*(rSum x y z-2*C x y z)/2 ∧ b ≤ 2*min (r₁ x y) (r₁ y z) ∧
      C x y z ≤ min (r₁ x y) (r₁ y z) := by
  dsimp only
  have e := r_kappa hx hy hz
  have l := e.1
  have r := e.2
  have h1 : α₁ x y z ≤ C x y z := min_le_left _ _
  have h2 : α₂ x y z ≤ C x y z := min_le_left _ _
  have k1 : α₁ x y z ≤ κ₁ x y z := min_le_right _ _
  have k2 : α₂ x y z ≤ κ₂ x y z := min_le_right _ _
  have h01 : α₀ x y z ≤ α₁ x y z := min_le_left _ _
  have h02 : α₀ x y z ≤ α₂ x y z := min_le_right _ _
  have n1 : 0 ≤ κ₁ x y z := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have n2 : 0 ≤ κ₂ x y z := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold α rSum r₂
  refine ⟨by linarith, by linarith, ?_, le_min (by linarith) (by linarith)⟩
  rcases le_total (r₁ x y) (r₁ y z) with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

theorem span_with_moments (facts : ClassicalOrderPolytopeFacts) {x y z : P}
    (hx : IsIncomp x y) (hy : IsIncomp y z) :
    4-4*σ x y z+J x y z ≤ meanRank P z - meanRank P x + T₀ x y z := by
  have a := pair_excess_identity hx
  have b := pair_excess_identity hy
  unfold T₀ σ J
  rw [edge_s_incomp hx, edge_s_incomp hy]
  unfold pair_p at a b
  linarith only [a, b, show pair_N P x y ≤ probLt P y x * pair_s P x y ^ 2 / (1-pair_s P x y)
    from pair_N_bound facts hx, show pair_N P y z ≤ probLt P z y * pair_s P y z ^ 2 / (1-pair_s P y z)
    from pair_N_bound facts hy]

structure FiveBounds (g σ r₁ r₂ χ : ℝ) : Prop where
  first : 6 - 41*σ/6 + 5*(r₁+r₂)/6 ≤ g
  second : 6 - 19*σ/3 - 2*(r₁+r₂)/3 ≤ g
  third : 6 - 20*σ/3 + 2*max r₁ r₂/3 ≤ g
  fourth : 6 - 6*σ - 6*min r₁ r₂ ≤ g
  fifth : 6 - 7*σ + (6*(r₁+r₂)+χ)/5 ≤ g

/-- The five convex combinations of the three excess counts. -/
theorem five_bounds (facts : ClassicalOrderPolytopeFacts) {x y z : P} (hx : IsIncomp x y)
    (hy : IsIncomp y z) (hz : IsIncomp x z) :
    FiveBounds (meanRank P z-meanRank P x+T₀ x y z) (σ x y z) (r₁ x y) (r₁ y z) (χ x y z) := by
  obtain ⟨b₁,b₂,b₃,cm⟩ := alpha_limits hx hy hz
  obtain ⟨n₁,n₂⟩ := iota_bounds hx hy hz
  have h1 := credit_I hx hy hz
  have h2 := credit_II hx hy hz
  have h3 := credit_III facts hx hy hz
  have g := span_with_moments facts hx hy
  have mm : max (r₁ x y) (r₁ y z) + min (r₁ x y) (r₁ y z) = r₁ x y + r₁ y z := by
    rcases le_total (r₁ x y) (r₁ y z) with h | h
    · rw [max_eq_right h, min_eq_left h, add_comm]
    · rw [max_eq_left h, min_eq_right h]
  unfold rSum r₂ at b₂ h1 h3
  exact ⟨by linarith only [g,h1,h2,b₁,n₁,n₂],
    by linarith only [g,h1,h2,b₂,n₁,n₂],
    by linarith only [g,h1,h2,b₃,n₁,n₂,mm],
    by linarith only [g,h2,b₃,cm,n₁,n₂],
    by linarith only [g,h1,h3,n₁,n₂]⟩

/-- Replacing both minority masses by their common upper bound pays for the extra
subtraction in the first test of the forcing lemma. -/
theorem FiveBounds.specialize {a : ℚ} {p q s v g : ℝ} (hp : p ≤ (a:ℝ)) (hq : q ≤ (a:ℝ))
    (hs : 0 ≤ s ∧ s ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (rows : FiveBounds g (p+q) (p*s) (q*v) ((1-s)*(p*s)+(1-v)*(q*v))) :
    linearC a s v ≤ g-((a:ℝ)-p) := by
  let d := ((a:ℝ)-p)+((a:ℝ)-q)
  have ds : ((a:ℝ)-p)*s ≤ (a:ℝ)-p := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hp)
  have dv : ((a:ℝ)-q)*v ≤ (a:ℝ)-q := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.mpr hq)
  have rs : (a:ℝ)*(s+v) ≤ p*s+q*v+d := by dsimp [d]; linarith only [ds,dv]
  have rt : p*s+q*v ≤ (a:ℝ)*(s+v) := by
    linarith only [mul_le_mul_of_nonneg_right hp hs.1, mul_le_mul_of_nonneg_right hq hv.1]
  have conc (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) : t*(1-t) ≤ 1 := by nlinarith only [ht.2,sq_nonneg t]
  have rc : (a:ℝ)*(s*(1-s)+v*(1-v)) ≤ (1-s)*(p*s)+(1-v)*(q*v)+d := by
    dsimp [d]
    linarith only [mul_le_mul_of_nonneg_left (conc s hs) (sub_nonneg.mpr hp),
      mul_le_mul_of_nonneg_left (conc v hv) (sub_nonneg.mpr hq)]
  have mx : (a:ℝ)*max s v ≤ max (p*s) (q*v)+d := by
    dsimp [d]
    rcases le_total s v with h | h
    · rw [max_eq_right h]
      linarith only [le_max_right (p*s) (q*v), dv, hp]
    · rw [max_eq_left h]
      linarith only [le_max_left (p*s) (q*v), ds, hq]
  have mn : min (p*s) (q*v) ≤ (a:ℝ)*min s v := by
    rcases le_total s v with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hp hs.1)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right hq hv.1)
  dsimp only [d] at rs rc mx
  unfold linearC linearRows
  refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
  · linarith only [rows.first, rs, hp, hq]
  · linarith only [rows.second, rt, hp, hq]
  · linarith only [rows.third, mx, hp, hq]
  · linarith only [rows.fourth, mn, hp, hq]
  · linarith only [rows.fifth, rs, rc, hp, hq]

theorem fork_bound {x y z : P} (hx : IsIncomp x y) (hy : y < z) (hz : x < z) :
    3 - 3*probLt P y x ≤ meanRank P z - meanRank P x := by
  have count : 3-2*probLt P y x-probAdj P x y ≤ meanRank P z-meanRank P x := by
    dsimp only [probLt, probAdj]
    win_count P L
    have := rankOf_strictMono L hy
    have := rankOf_strictMono L hz
    have := (rankOf_injective L).ne hx.ne
    word_arith
  have u := (probAdj_symm hx).le.trans (probAdj_le_probLt P y x)
  linarith

theorem mixed_second {x y z : P} (hx : IsIncomp x y) (hy : y < z) (hz : IsIncomp x z) :
    1 + probLt P y x * max (1-edge_s P x y) (2-3*edge_s P x y) ≤
      meanRank P z - meanRank P y := by
  let p := probLt P y x
  let v := probLt P z x
  let s := edge_s P x y
  let ex := mass x y z fun i j => i < 0 ∧ i+j = 1
  have ev : ex ≤ v := by
    have hh : ex = mass x y z (fun i j => 0 < j ∧ i+j = -1) :=
      swap_outer hz hx.ne.symm hy.ne (by swap_arith) (by swap_arith) (by swap_arith)
    rw [hh]
    unfold mass
    dsimp only [v, probLt]
    apply probEvent_mono'
    intro L h
    obtain ⟨_,e⟩ := h
    unfold gap at e
    omega
  have vs : v ≤ p*s := by
    change v ≤ r₁ x y
    rw [nonadj_mass hx]
    apply probEvent_mono
    intro L h
    have := rankOf_strictMono L hy
    change rankOf L z < rankOf L x at h
    unfold gap
    omega
  have u : 1+p-v ≤ meanRank P z-meanRank P y := by
    dsimp only [p, v, probLt]
    win_count P L
    have := rankOf_strictMono L hy
    have := (rankOf_injective L).ne hz.ne
    word_arith
  have w : 1+2*(p-v)-ex ≤ meanRank P z-meanRank P y := by
    dsimp only [p, v, ex, probLt, mass]
    win_count P L
    have := rankOf_strictMono L hy
    have := (rankOf_injective L).ne hz.ne
    word_arith
  change 1+p*max (1-s) (2-3*s) ≤ _
  rcases le_total (1-s) (2-3*s) with h | h
  · rw [max_eq_right h]
    linarith only [w, ev, vs]
  · rw [max_eq_left h]
    linarith only [u, vs]

theorem full_levels {a : ℚ} (cert : NumericCertStmt a) {s : ℝ} (hs : 0 ≤ s) :
    3/50 ≤ F_full a s ∧ (3/5 ≤ s → 19/50 ≤ F_full a s) := by
  by_cases low : s < 9/10
  · simpa only [F_full, low, ↓reduceIte] using
      And.intro (cert.F_basic ⟨hs,low⟩) (cert.F_large ⟨hs,low⟩)
  · rw [F_full]
    simp only [low, ↓reduceIte]
    exact ⟨cert.cutoff_levels.1.trans cert.cutoff_levels.2, fun _ => cert.cutoff_levels.2⟩

theorem mixed_test {a : ℚ} (cert : NumericCertStmt a) {s : ℝ} (hs : 0 ≤ s ∧ s < 1) :
    cap_r a s < 3-4*(a:ℝ)+F_full a s+(a:ℝ)*max (1-s) (2-3*s) := by
  by_cases low : s < 9/10
  · simpa [F_full, low] using cert.mixed_window ⟨hs.1,low⟩
  · have cap := NumericGrid.cap_r_antitone (T_pos cert).le (le_of_not_gt low)
    have m : 0 ≤ max (1-s) (2-3*s) := (sub_nonneg.mpr hs.2.le).trans (le_max_left _ _)
    simp only [F_full, low, ↓reduceIte]
    linarith only [cap, cert.limit_cap, mul_nonneg (parameter_bounds cert).1.le m]

theorem mixed_excludes (facts : ClassicalOrderPolytopeFacts) {a : ℚ} (cert : NumericCertStmt a)
    {x y z : P} (hx : IsIncomp x y) (hy : y < z) (hz : IsIncomp x z) (hp : probLt P y x ≤ (a:ℝ)) :
    cap_r a (edge_s P x y) < meanRank P z - meanRank P x - ((a:ℝ)-probLt P y x) := by
  let s := edge_s P x y
  let m := max (1-s) (2-3*s)
  have hm : m ≤ 2 := max_le (by dsimp [s]; linarith [(edge_s_range x y).1])
    (by dsimp [s]; linarith [(edge_s_range x y).1])
  have slack : 0 ≤ ((a:ℝ)-probLt P y x)*(3-m) := mul_nonneg (sub_nonneg.mpr hp) (by linarith)
  change 0 ≤ ((a:ℝ)-probLt P y x)*(3-max (1-edge_s P x y) (2-3*edge_s P x y)) at slack
  linarith only [slack, mixed_test cert (edge_s_range x y), mixed_second hx hy hz,
    edge_rank_bound facts cert hx hp]

theorem antichain_excludes (facts : ClassicalOrderPolytopeFacts) {a : ℚ} (cert : NumericCertStmt a)
    {x y z : P} (hx : IsIncomp x y) (hy : IsIncomp y z) (hz : IsIncomp x z)
    (hp : probLt P y x ≤ (a:ℝ)) (hq : probLt P z y ≤ (a:ℝ)) :
    cap_r a (edge_s P x y) < meanRank P z-meanRank P x-((a:ℝ)-probLt P y x) := by
  let s := edge_s P x y
  let v := edge_s P y z
  let G := meanRank P z-meanRank P x-((a:ℝ)-probLt P y x)
  have hs : 0 ≤ s ∧ s < 1 := edge_s_range x y
  have hv : 0 ≤ v ∧ v < 1 := edge_s_range y z
  have pair : 4-8*(a:ℝ)+F_full a s+F_full a v ≤ G := by
    dsimp only [G,s,v]
    linarith only [edge_rank_bound facts cert hx hp, edge_rank_bound facts cert hy hq, hp, hq]
  change cap_r a s < G
  by_cases big : 3/5 ≤ s ∨ 3/5 ≤ v
  · have b := (NumericGrid.cap_r_antitone (T_pos cert).le hs.1).trans_lt cert.large_pair
    rcases big with l | r
    · linarith only [b, pair, (full_levels cert hs.1).2 l, (full_levels cert hv.1).1]
    · linarith only [b, pair, (full_levels cert hs.1).1, (full_levels cert hv.1).2 r]
  · have box : 0 ≤ s ∧ s ≤ 3/5 ∧ 0 ≤ v ∧ v ≤ 3/5 :=
      ⟨hs.1, le_of_lt (lt_of_not_ge fun h => big (Or.inl h)), hv.1,
        le_of_lt (lt_of_not_ge fun h => big (Or.inr h))⟩
    obtain h | h := cert.caseC_alternative box
    · have ls : s < 9/10 := by linarith [box.2.1]
      have lv : v < 9/10 := by linarith [box.2.2.2]
      rw [show F_full a s = F_real a s by simp [F_full, ls],
        show F_full a v = F_real a v by simp [F_full, lv]] at pair
      exact h.trans_le pair
    · have rows := five_bounds facts hx hy hz
      change FiveBounds _ (probLt P y x + probLt P z y) (probLt P y x*s) (probLt P z y*v)
        ((1-s)*(probLt P y x*s)+(1-v)*(probLt P z y*v)) at rows
      have lin := rows.specialize hp hq ⟨hs.1,hs.2.le⟩ ⟨hv.1,hv.2.le⟩
      have t : T₀ x y z ≤ neg_r a s + neg_r a v := add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp (sq_nonneg s)) (sub_nonneg.mpr hs.2.le))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq (sq_nonneg v)) (sub_nonneg.mpr hv.2.le))
      dsimp only [G]
      linarith only [h, lin, t]

theorem majority_cases {a : ℚ} (cert : NumericCertStmt a) {x y : P} (hne : x ≠ y)
    (hp : probLt P y x ≤ (a:ℝ)) : x < y ∨ IsIncomp x y := by
  by_cases h : x ≤ y
  · exact Or.inl (lt_of_le_of_ne h hne)
  · refine Or.inr ⟨h, fun e => ?_⟩
    have hh := probLt_of_lt P (lt_of_le_of_ne e hne.symm)
    linarith only [hh, hp, (parameter_bounds cert).2.1]

end Window

/-- Forcing the window. Both upper tests use the same mean span and only the first
one includes the incoming minority slack. -/
theorem force_window (facts : ClassicalOrderPolytopeFacts) {a : ℚ} (cert : NumericCertStmt a)
    {x y z : P} (hx : IsIncomp x y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hp : probLt P y x ≤ (a:ℝ)) (hq : probLt P z y ≤ (a:ℝ)) (hu : probLt P z x ≤ (a:ℝ))
    (span : meanRank P z-meanRank P x ≤ 2+2*K_r a+((a:ℝ)-probLt P y x)-rebate_r a (edge_s P x y) ∨
      meanRank P z-meanRank P x ≤ 2+K_r a+dmax_r a) : IsDWindow P x y z := by
  have cap : meanRank P z-meanRank P x-((a:ℝ)-probLt P y x) ≤ cap_r a (edge_s P x y) := by
    unfold cap_r
    rcases span with h | h
    · exact le_trans (by linarith only [h]) (le_max_left _ _)
    · exact le_trans (by linarith only [h, hp]) (le_max_right _ _)
  rcases majority_cases cert hxz hu with outer | outer
  · rcases majority_cases cert hyz hq with inner | inner
    · have f := fork_bound hx inner outer
      have c := (NumericGrid.cap_r_antitone (T_pos cert).le (edge_s_range x y).1).trans_lt cert.fork
      exfalso
      linarith only [f, c, cap, hp]
    · exact ⟨outer, hx, inner⟩
  · rcases majority_cases cert hyz hq with inner | inner
    · exact (cap.not_gt (mixed_excludes facts cert hx inner outer hp)).elim
    · exact (cap.not_gt (antichain_excludes facts cert hx inner outer hp hq)).elim

theorem force_window_of_majority (facts : ClassicalOrderPolytopeFacts) {a : ℚ}
    (cert : NumericCertStmt a) {x y z : P} (h : IsIncomp x y)
    (xy : majLt P a x y) (yz : majLt P a y z) (xz : majLt P a x z)
    (span : meanRank P z - meanRank P x ≤
        2+2*K_r a+((a:ℝ)-probLt P y x)-rebate_r a (edge_s P x y) ∨
      meanRank P z - meanRank P x ≤ 2+K_r a+dmax_r a) : IsDWindow P x y z :=
  force_window facts cert h yz.1 xz.1 xy.2 yz.2 xz.2 span

end PosetBalance
