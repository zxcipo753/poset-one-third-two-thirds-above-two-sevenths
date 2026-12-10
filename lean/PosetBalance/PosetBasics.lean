module
public import PosetBalance.SpecGate

@[expose] public section

namespace PosetBalance

open scoped BigOperators
open Finset

variable {P Q : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
  [PartialOrder Q] [Fintype Q] [DecidableEq Q]

theorem rankOf_lt_card (L : LinearExt P) (x : P) : rankOf L x < Fintype.card P :=
  (L.toEquiv.symm x).isLt

theorem rankOf_injective (L : LinearExt P) : Function.Injective (rankOf L) :=
  fun _ _ h => L.toEquiv.symm.injective (Fin.ext h)

theorem rankOf_strictMono (L : LinearExt P) : StrictMono (rankOf L) := by
  intro x y h
  exact lt_of_le_of_ne (show rankOf L x ≤ rankOf L y from L.mono x y h.le) (fun e => h.ne (rankOf_injective L e))

theorem card_filter_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    (p : A → Prop) (q : B → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x ↔ q (e x)) : (univ.filter p).card = (univ.filter q).card :=
  Finset.card_equiv e (fun x => by simpa only [mem_filter, mem_univ, true_and] using h x)

theorem rankOf_eq_card_before (L : LinearExt P) (x : P) :
    rankOf L x = (univ.filter (fun y => rankOf L y < rankOf L x)).card := by
  have hc := card_filter_equiv L.toEquiv.symm (fun y => rankOf L y < rankOf L x)
    (fun i => i.val < rankOf L x) (fun _ => Iff.rfl)
  exact (hc.trans ((Fin.card_filter_val_lt (n := Fintype.card P) (m := rankOf L x)).trans
    (min_eq_right (rankOf_lt_card L x).le))).symm

namespace LinearExt

theorem ext_rank {L K : LinearExt P} (h : ∀ x, rankOf L x = rankOf K x) : L = K := by
  apply LinearExt.ext P
  exact Equiv.symm_bijective.injective (Equiv.ext (fun x => Fin.ext (h x)))

theorem ext_before {L K : LinearExt P}
    (h : ∀ x y, rankOf L x < rankOf L y ↔ rankOf K x < rankOf K y) : L = K := by
  apply ext_rank
  intro y
  rw [rankOf_eq_card_before L, rankOf_eq_card_before K]
  congr 1
  ext x
  simpa only [mem_filter, mem_univ, true_and] using h x y

/-- Enumerate the values attained by a key in their own linear order. -/
noncomputable def keyOrder {ι A : Type} [Fintype ι] [LinearOrder A] (k : ι → A)
    (hi : Function.Injective k) : Fin (Fintype.card ι) ≃o Set.range k :=
  Fintype.orderIsoFinOfCardEq (Set.range k) (Fintype.card_congr (Equiv.ofInjective k hi)).symm

/-- Sort by an injective key extending the given strict order. -/
noncomputable def ofKey {A : Type} [LinearOrder A] (k : P → A)
    (hi : Function.Injective k) (hm : StrictMono k) : LinearExt P :=
  let f := Equiv.ofInjective k hi
  let e := keyOrder k hi
  ⟨e.toEquiv.trans f.symm, fun x y h => e.symm.monotone (show f x ≤ f y from hm.monotone h)⟩

theorem ofKey_before {A : Type} [LinearOrder A] (k : P → A)
    (hi : Function.Injective k) (hm : StrictMono k) (x y : P) :
    rankOf (ofKey k hi hm) x < rankOf (ofKey k hi hm) y ↔ k x < k y :=
  (keyOrder k hi).symm.lt_iff_lt (x := (Equiv.ofInjective k hi) x) (y := (Equiv.ofInjective k hi) y)

noncomputable def restrict (L : LinearExt P) (f : Q → P) (hi : Function.Injective f)
    (hm : StrictMono f) : LinearExt Q :=
  ofKey (rankOf L ∘ f) ((rankOf_injective L).comp hi) ((rankOf_strictMono L).comp hm)

theorem restrict_before (L : LinearExt P) (f : Q → P) (hi : Function.Injective f)
    (hm : StrictMono f) (x y : Q) :
    rankOf (L.restrict f hi hm) x < rankOf (L.restrict f hi hm) y ↔
      rankOf L (f x) < rankOf L (f y) :=
  ofKey_before _ ((rankOf_injective L).comp hi) ((rankOf_strictMono L).comp hm) x y

/-- An already contiguous array of ranks needs no sorting. -/
noncomputable def ofRanks (k : P → ℕ) (hb : ∀ x, k x < Fintype.card P)
    (hi : Function.Injective k) (hm : StrictMono k) : LinearExt P :=
  let f : P → Fin (Fintype.card P) := fun x => ⟨k x, hb x⟩
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨fun _ _ h => hi (congrArg Fin.val h), (Fintype.card_fin _).symm⟩)
  ⟨e.symm, fun _ _ h => hm.monotone h⟩

@[simp] theorem rankOf_ofRanks (k : P → ℕ) (hb : ∀ x, k x < Fintype.card P)
    (hi : Function.Injective k) (hm : StrictMono k) (x : P) :
    rankOf (ofRanks k hb hi hm) x = k x := rfl

end LinearExt

variable (P) in
theorem nonempty_linearExt : Nonempty (LinearExt P) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card P = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing P with
  | h n ih =>
    rcases isEmpty_or_nonempty P with he | he
    · let : IsEmpty P := he
      let k : P → ℕ := fun x => isEmptyElim x
      exact ⟨LinearExt.ofKey k (fun x => isEmptyElim x) (fun {x} => isEmptyElim x)⟩
    · let : Nonempty P := he
      obtain ⟨v, hv⟩ := Finset.exists_minimal (s := (univ : Finset P)) univ_nonempty
      let R := {z : P // z ≠ v}
      have hcard : Fintype.card R < n := hn ▸ Fintype.card_subtype_lt (x := v) (by simp)
      obtain ⟨L⟩ := ih _ hcard R rfl
      let k (z : P) := if h : z = v then 0 else rankOf L ⟨z, h⟩ + 1
      refine ⟨LinearExt.ofKey k ?_ ?_⟩
      · intro x y h
        by_cases hx : x = v
        · by_cases hy : y = v
          · exact hx.trans hy.symm
          · simp [k,hx,hy] at h
        · by_cases hy : y = v
          · simp [k,hx,hy] at h
          · have eq : rankOf L (⟨x,hx⟩ : R) = rankOf L ⟨y,hy⟩ := by
              simpa [k,hx,hy] using h
            exact congrArg Subtype.val (rankOf_injective L eq)
      · intro x y h
        have hy : y ≠ v := by rintro rfl; exact h.not_ge (hv.2 (mem_univ x) h.le)
        by_cases hx : x = v
        · simp [k, hx, hy]
        · simpa [k, hx, hy] using
            (rankOf_strictMono L (show (⟨x, hx⟩ : R) < ⟨y, hy⟩ from h))

variable (P) in
theorem extCount_pos : 0 < extCount P := Fintype.card_pos_iff.mpr (nonempty_linearExt P)

namespace LinearExt

noncomputable def mapIso (e : P ≃o Q) (L : LinearExt P) : LinearExt Q where
  toEquiv := ((Fin.castOrderIso (Fintype.card_congr e.toEquiv).symm).toEquiv.trans
    L.toEquiv).trans e.toEquiv
  mono x y h := L.mono (e.symm x) (e.symm y) (e.symm.monotone h)

@[simp] theorem rankOf_mapIso (e : P ≃o Q) (L : LinearExt P) (z : Q) :
    rankOf (mapIso e L) z = rankOf L (e.symm z) := rfl

noncomputable def congr (e : P ≃o Q) : LinearExt P ≃ LinearExt Q where
  toFun := mapIso e
  invFun := mapIso e.symm
  left_inv L := ext_rank (fun _ => by simp)
  right_inv L := ext_rank (fun _ => by simp)

def reverse (L : LinearExt P) : LinearExt Pᵒᵈ where
  toEquiv := (Fin.revPerm.trans L.toEquiv).trans OrderDual.toDual
  mono _ _ h := Fin.rev_le_rev.mpr (L.mono _ _ h)

def dual : LinearExt P ≃ LinearExt Pᵒᵈ where
  toFun := reverse
  invFun := reverse (P := Pᵒᵈ)
  left_inv L := ext_rank (fun x => congrArg Fin.val (Fin.rev_rev (L.toEquiv.symm x)))
  right_inv L := ext_rank (fun x => congrArg Fin.val (Fin.rev_rev (L.toEquiv.symm x)))

theorem rankOf_dual (L : LinearExt P) (x : P) :
    rankOf (dual L) (OrderDual.toDual x) = Fintype.card P - 1 - rankOf L x := by
  change Fintype.card P - (rankOf L x + 1) = Fintype.card P - 1 - rankOf L x
  omega

end LinearExt

noncomputable def expectation (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    (f : LinearExt P → ℝ) : ℝ := (∑ L, f L) / (extCount P : ℝ)

section Probability

variable (P)

theorem expectation_congr {f g : LinearExt P → ℝ} (h : ∀ L, f L = g L) :
    expectation P f = expectation P g := by simp only [expectation, funext h]

theorem expectation_mono {f g : LinearExt P → ℝ} (h : ∀ L, f L ≤ g L) :
    expectation P f ≤ expectation P g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)

@[simp] theorem expectation_const (c : ℝ) : expectation P (fun _ => c) = c := by
  have hn : (extCount P : ℝ) ≠ 0 := by exact_mod_cast (extCount_pos P).ne'
  change (∑ _ : LinearExt P, c) / (extCount P : ℝ) = c
  rw [sum_const, card_univ, nsmul_eq_mul]
  change (extCount P : ℝ)*c / extCount P = c
  field_simp [hn]

theorem expectation_add (f g : LinearExt P → ℝ) :
    expectation P (fun L => f L + g L) = expectation P f + expectation P g := by
  simp only [expectation, sum_add_distrib, add_div]

theorem expectation_sub (f g : LinearExt P → ℝ) :
    expectation P (fun L => f L - g L) = expectation P f - expectation P g := by
  simp only [expectation, sum_sub_distrib, sub_div]

theorem expectation_mul (c : ℝ) (f : LinearExt P → ℝ) :
    expectation P (fun L => c * f L) = c * expectation P f := by
  simp only [expectation, ← mul_sum, mul_div_assoc]

theorem expectation_sum {ι : Type} (s : Finset ι) (f : ι → LinearExt P → ℝ) :
    expectation P (fun L => ∑ i ∈ s, f i L) = ∑ i ∈ s, expectation P (f i) := by
  unfold expectation
  rw [Finset.sum_comm, Finset.sum_div]

theorem probEvent_eq_expectation (E : LinearExt P → Prop) [DecidablePred E] :
    probEvent P E = expectation P (fun L => if E L then 1 else 0) := by
  simp [probEvent, expectation]

theorem probEvent_nonneg (E : LinearExt P → Prop) [DecidablePred E] : 0 ≤ probEvent P E :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem probEvent_le_one (E : LinearExt P → Prop) [DecidablePred E] : probEvent P E ≤ 1 := by
  rw [probEvent_eq_expectation]
  calc
    _ ≤ expectation P (fun _ => 1) := expectation_mono P (fun L => by split <;> norm_num)
    _ = _ := expectation_const P 1

theorem probEvent_mono {E F : LinearExt P → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ L, E L → F L) : probEvent P E ≤ probEvent P F := by
  have hs : univ.filter E ⊆ univ.filter F := Finset.monotone_filter_right univ (fun L _ => h L)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hs)) (Nat.cast_nonneg _)

theorem probEvent_congr {E F : LinearExt P → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ L, E L ↔ F L) : probEvent P E = probEvent P F :=
  le_antisymm (probEvent_mono P fun L => (h L).mp) (probEvent_mono P fun L => (h L).mpr)

theorem probEvent_pos_iff (E : LinearExt P → Prop) [DecidablePred E] :
    0 < probEvent P E ↔ ∃ L, E L := by
  have hp : (0 : ℝ) < extCount P := by exact_mod_cast extCount_pos P
  rw [probEvent, lt_div_iff₀ hp, zero_mul, Nat.cast_pos, Finset.card_pos]
  simp [Finset.Nonempty]

theorem probEvent_true : probEvent P (fun _ => True) = 1 := by
  rw [probEvent_eq_expectation]
  simp

theorem probEvent_false : probEvent P (fun _ => False) = 0 := by simp [probEvent]

theorem probEvent_union_le (E F : LinearExt P → Prop) [DecidablePred E] [DecidablePred F] :
    probEvent P (fun L => E L ∨ F L) ≤ probEvent P E + probEvent P F := by
  simp only [probEvent_eq_expectation, ← expectation_add]
  apply expectation_mono
  intro L
  by_cases he : E L <;> by_cases hf : F L <;> simp [he, hf]

theorem probEvent_disjoint_union (E F : LinearExt P → Prop) [DecidablePred E] [DecidablePred F]
    (h : ∀ L, E L → ¬ F L) :
    probEvent P (fun L => E L ∨ F L) = probEvent P E + probEvent P F := by
  simp only [probEvent_eq_expectation, ← expectation_add]
  apply expectation_congr
  intro L
  by_cases he : E L
  · simp [he, h L he]
  · simp [he]

theorem probEvent_compl (E : LinearExt P → Prop) [DecidablePred E] :
    probEvent P (fun L => ¬ E L) = 1 - probEvent P E := by
  simp only [probEvent_eq_expectation]
  calc
    _ = expectation P (fun L => 1 - (if E L then 1 else 0)) :=
      expectation_congr P (fun L => by by_cases he : E L <;> simp [he])
    _ = _ := by rw [expectation_sub,expectation_const]

theorem probLt_add_symm {x y : P} (h : x ≠ y) : probLt P x y + probLt P y x = 1 := by
  rw [probLt, probLt, ← probEvent_disjoint_union _ _ _ (fun _ h₁ h₂ => h₁.asymm h₂),
    ← probEvent_true P]
  apply probEvent_congr
  intro L
  exact iff_true_intro (lt_or_gt_of_ne (fun e => h (rankOf_injective L e)))

theorem probLt_of_lt {x y : P} (h : x < y) : probLt P x y = 1 := by
  rw [← probEvent_true P]
  exact probEvent_congr P fun L => iff_true_intro (rankOf_strictMono L h)

@[simp] theorem probLt_self (x : P) : probLt P x x = 0 := by simp [probLt, probEvent]

theorem probLt_of_ge {x y : P} (h : y ≤ x) : probLt P x y = 0 := by
  rw [← probEvent_false P]
  exact probEvent_congr P fun L => iff_false_intro (not_lt_of_ge (L.mono _ _ h))

theorem probAdj_le_probLt (x y : P) : probAdj P x y ≤ probLt P x y :=
  probEvent_mono P (E := fun L => rankOf L y = rankOf L x + 1)
    (fun L h => (Nat.lt_succ_self (rankOf L x)).trans_eq h.symm)

theorem meanRank_sub_eq_expectation (x y : P) :
    meanRank P y - meanRank P x = expectation P (fun L => (rankOf L y : ℝ) - rankOf L x) :=
  (expectation_sub P _ _).symm

theorem meanRank_sub_eq_sum_probGap (x y : P) :
    meanRank P y - meanRank P x =
      ∑ m ∈ Icc (-(Fintype.card P : ℤ)) (Fintype.card P : ℤ), (m : ℝ) * probGap P x y m := by
  classical
  simp only [meanRank_sub_eq_expectation, probGap, probEvent_eq_expectation,
    ← expectation_mul, ← expectation_sum]
  apply expectation_congr
  intro L
  let d : ℤ := (rankOf L y : ℤ) - rankOf L x
  have hmem : d ∈ Icc (-(Fintype.card P : ℤ)) (Fintype.card P : ℤ) := by
    have := rankOf_lt_card L x
    have := rankOf_lt_card L y
    simp only [mem_Icc, d]
    omega
  change (rankOf L y : ℝ) - rankOf L x =
    ∑ m ∈ Icc (-(Fintype.card P : ℤ)) (Fintype.card P : ℤ), (m : ℝ) * (if d = m then 1 else 0)
  calc
    _ = (d : ℝ) := by simp [d]
    _ = _ := by simp [mul_ite, hmem]

end Probability

theorem probEvent_equiv (e : LinearExt P ≃ LinearExt Q) (E : LinearExt P → Prop)
    (F : LinearExt Q → Prop) [DecidablePred E] [DecidablePred F]
    (h : ∀ L, E L ↔ F (e L)) : probEvent P E = probEvent Q F := by
  unfold probEvent extCount
  rw [card_filter_equiv e E F h, Fintype.card_congr e]

theorem expectation_equiv (e : LinearExt P ≃ LinearExt Q)
    (f : LinearExt P → ℝ) (g : LinearExt Q → ℝ) (h : ∀ L, f L = g (e L)) :
    expectation P f = expectation Q g := by
  unfold expectation extCount
  rw [Fintype.sum_equiv e f g h, Fintype.card_congr e]

theorem extCount_iso (e : P ≃o Q) : extCount P = extCount Q :=
  Fintype.card_congr (LinearExt.congr e)

theorem probEvent_iso (e : P ≃o Q) (E : LinearExt Q → Prop) [DecidablePred E] :
    probEvent P (fun L => E (LinearExt.congr e L)) = probEvent Q E :=
  probEvent_equiv _ _ _ (fun _ => Iff.rfl)

theorem probLt_iso (e : P ≃o Q) (x y : P) : probLt Q (e x) (e y) = probLt P x y :=
  (probEvent_equiv (LinearExt.congr e) _ _ (fun _ => by simp [LinearExt.congr])).symm

theorem probAdj_iso (e : P ≃o Q) (x y : P) : probAdj Q (e x) (e y) = probAdj P x y :=
  (probEvent_equiv (LinearExt.congr e) _ _ (fun _ => by simp [LinearExt.congr])).symm

theorem probGap_iso (e : P ≃o Q) (x y : P) (m : ℤ) :
    probGap Q (e x) (e y) m = probGap P x y m :=
  (probEvent_equiv (LinearExt.congr e) _ _ (fun _ => by simp [LinearExt.congr])).symm

theorem meanRank_iso (e : P ≃o Q) (x : P) : meanRank Q (e x) = meanRank P x :=
  (expectation_equiv (LinearExt.congr e) _ _ (fun _ => by simp [LinearExt.congr])).symm

variable (P) in
theorem extCount_dual : extCount Pᵒᵈ = extCount P := (Fintype.card_congr LinearExt.dual).symm

theorem rankOf_dual_gap (L : LinearExt P) (x y : P) :
    (rankOf (LinearExt.dual L) (OrderDual.toDual y) : ℤ) -
      rankOf (LinearExt.dual L) (OrderDual.toDual x) = (rankOf L x : ℤ) - rankOf L y := by
  simp only [LinearExt.rankOf_dual]
  have := rankOf_lt_card L x
  have := rankOf_lt_card L y
  omega

theorem probLt_dual (x y : P) :
    probLt Pᵒᵈ (OrderDual.toDual x) (OrderDual.toDual y) = probLt P y x := by
  symm
  apply probEvent_equiv LinearExt.dual
  intro L
  have H := rankOf_dual_gap L x y
  change rankOf L y < rankOf L x ↔
    rankOf (LinearExt.dual L) (OrderDual.toDual x) < rankOf (LinearExt.dual L) (OrderDual.toDual y)
  omega

theorem probAdj_dual (x y : P) :
    probAdj Pᵒᵈ (OrderDual.toDual x) (OrderDual.toDual y) = probAdj P y x := by
  symm
  apply probEvent_equiv LinearExt.dual
  intro L
  have H := rankOf_dual_gap L x y
  change rankOf L x = rankOf L y + 1 ↔
    rankOf (LinearExt.dual L) (OrderDual.toDual y) = rankOf (LinearExt.dual L) (OrderDual.toDual x) + 1
  omega

theorem probGap_dual (x y : P) (m : ℤ) :
    probGap Pᵒᵈ (OrderDual.toDual x) (OrderDual.toDual y) m = probGap P y x m := by
  symm
  apply probEvent_equiv LinearExt.dual
  intro L
  rw [rankOf_dual_gap L x y]

theorem probGap_neg (x y : P) (m : ℤ) : probGap P y x m = probGap P x y (-m) :=
  probEvent_congr P (fun _ => by omega)

theorem meanRank_sub_dual (x y : P) :
    meanRank Pᵒᵈ (OrderDual.toDual y) - meanRank Pᵒᵈ (OrderDual.toDual x) =
      meanRank P x - meanRank P y := by
  rw [meanRank_sub_eq_expectation, meanRank_sub_eq_expectation]
  apply Eq.symm
  apply expectation_equiv LinearExt.dual
  intro L
  exact_mod_cast (rankOf_dual_gap L x y).symm

structure OrdSum (P Q : Type) where
  val : P ⊕ Q
  deriving DecidableEq

namespace OrdSum

def equivSum (P Q : Type) : OrdSum P Q ≃ P ⊕ Q := ⟨val, mk, fun _ => rfl, fun _ => rfl⟩

instance {A B : Type} [Fintype A] [Fintype B] : Fintype (OrdSum A B) :=
  Fintype.ofEquiv _ (equivSum A B).symm

instance {A B : Type} [PartialOrder A] [PartialOrder B] : PartialOrder (OrdSum A B) :=
  PartialOrder.lift (fun s => toLex s.val : OrdSum A B → A ⊕ₗ B) (equivSum A B).injective

def inl (x : P) : OrdSum P Q := ⟨Sum.inl x⟩
def inr (y : Q) : OrdSum P Q := ⟨Sum.inr y⟩

section
omit [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

@[simp] theorem inl_le_inl {x y : P} : (inl x : OrdSum P Q) ≤ inl y ↔ x ≤ y :=
  Sum.Lex.inl_le_inl_iff
@[simp] theorem inr_le_inr {x y : Q} : (inr x : OrdSum P Q) ≤ inr y ↔ x ≤ y :=
  Sum.Lex.inr_le_inr_iff
@[simp] theorem inl_lt_inl {x y : P} : (inl x : OrdSum P Q) < inl y ↔ x < y :=
  Sum.Lex.inl_lt_inl_iff
@[simp] theorem inr_lt_inr {x y : Q} : (inr x : OrdSum P Q) < inr y ↔ x < y :=
  Sum.Lex.inr_lt_inr_iff
theorem inl_lt_inr (x : P) (y : Q) : inl x < (inr y : OrdSum P Q) := Sum.Lex.inl_lt_inr _ _
@[simp] theorem not_inr_le_inl (y : Q) (x : P) : ¬ inr y ≤ (inl x : OrdSum P Q) :=
  (inl_lt_inr x y).not_ge

end

omit [PartialOrder P] [DecidableEq P] [PartialOrder Q] [DecidableEq Q] in
@[simp] theorem card : Fintype.card (OrdSum P Q) = Fintype.card P + Fintype.card Q :=
  (Fintype.card_congr (equivSum P Q)).trans Fintype.card_sum

noncomputable def join (L : LinearExt P) (R : LinearExt Q) : LinearExt (OrdSum P Q) := by
  let k : OrdSum P Q → ℕ := fun z => z.val.elim (rankOf L) (fun y => Fintype.card P + rankOf R y)
  refine LinearExt.ofRanks k ?_ ?_ ?_
  · rintro ⟨x | y⟩ <;> rw [card]
    · exact lt_of_lt_of_le (rankOf_lt_card L x) (Nat.le_add_right ..)
    · exact Nat.add_lt_add_left (rankOf_lt_card R y) _
  · rintro ⟨x | x⟩ ⟨y | y⟩ h
    · exact congrArg inl (rankOf_injective L h)
    · have := rankOf_lt_card L x; dsimp [k] at h; omega
    · have := rankOf_lt_card L y; dsimp [k] at h; omega
    · exact congrArg inr (rankOf_injective R (Nat.add_left_cancel h))
  · rintro ⟨x | x⟩ ⟨y | y⟩ h
    · exact rankOf_strictMono L (inl_lt_inl.mp h)
    · exact lt_of_lt_of_le (rankOf_lt_card L x) (Nat.le_add_right ..)
    · exact ((inl_lt_inr y x).asymm h).elim
    · exact Nat.add_lt_add_left (rankOf_strictMono R (inr_lt_inr.mp h)) _

@[simp] theorem rank_join_inl (L : LinearExt P) (R : LinearExt Q) (x : P) :
    rankOf (join L R) (inl x) = rankOf L x := rfl
@[simp] theorem rank_join_inr (L : LinearExt P) (R : LinearExt Q) (y : Q) :
    rankOf (join L R) (inr y) = Fintype.card P + rankOf R y := rfl

noncomputable def leftExt (L : LinearExt (OrdSum P Q)) : LinearExt P :=
  L.restrict inl (fun _ _ h => Sum.inl.inj (congrArg val h)) (fun _ _ => inl_lt_inl.mpr)
noncomputable def rightExt (L : LinearExt (OrdSum P Q)) : LinearExt Q :=
  L.restrict inr (fun _ _ h => Sum.inr.inj (congrArg val h)) (fun _ _ => inr_lt_inr.mpr)

theorem left_before (L : LinearExt (OrdSum P Q)) (x y : P) :
    rankOf (leftExt L) x < rankOf (leftExt L) y ↔ rankOf L (inl x) < rankOf L (inl y) :=
  LinearExt.restrict_before ..
theorem right_before (L : LinearExt (OrdSum P Q)) (x y : Q) :
    rankOf (rightExt L) x < rankOf (rightExt L) y ↔ rankOf L (inr x) < rankOf L (inr y) :=
  LinearExt.restrict_before ..

noncomputable def extensions : LinearExt (OrdSum P Q) ≃ LinearExt P × LinearExt Q where
  toFun L := (leftExt L, rightExt L)
  invFun E := join E.1 E.2
  left_inv L := by
    apply LinearExt.ext_before
    rintro ⟨x | x⟩ ⟨y | y⟩
    · exact left_before L _ _
    · exact iff_of_true (rankOf_strictMono _ (inl_lt_inr x y)) (rankOf_strictMono _ (inl_lt_inr x y))
    · exact iff_of_false (rankOf_strictMono _ (inl_lt_inr y x)).not_gt
        (rankOf_strictMono _ (inl_lt_inr y x)).not_gt
    · exact (Nat.add_lt_add_iff_left).trans (right_before L x y)
  right_inv := by
    rintro ⟨L,R⟩
    exact Prod.ext (LinearExt.ext_before (left_before (join L R))) (LinearExt.ext_before
      (fun x y => (right_before (join L R) x y).trans (Nat.add_lt_add_iff_left)))

theorem extCount_ordSum : extCount (OrdSum P Q) = extCount P * extCount Q :=
  (Fintype.card_congr extensions).trans (Fintype.card_prod _ _)

theorem probLt_inl (x y : P) : probLt (OrdSum P Q) (inl x) (inl y) = probLt P x y := by
  classical
  let A := univ.filter (fun L : LinearExt P => rankOf L x < rankOf L y)
  have hc : (univ.filter (fun L : LinearExt (OrdSum P Q) =>
      rankOf L (inl x) < rankOf L (inl y))).card = (A ×ˢ (univ : Finset (LinearExt Q))).card := by
    apply Finset.card_equiv extensions
    intro L
    simpa [A, extensions] using (left_before L x y).symm
  have hn : (extCount Q : ℝ) ≠ 0 := by exact_mod_cast (extCount_pos Q).ne'
  unfold probLt probEvent
  rw [hc, card_product, card_univ, extCount_ordSum, Nat.cast_mul, Nat.cast_mul]
  change (_ * (extCount Q : ℝ)) / (_ * (extCount Q : ℝ)) = _
  exact mul_div_mul_right _ _ hn

theorem probLt_inr (x y : Q) : probLt (OrdSum P Q) (inr x) (inr y) = probLt Q x y := by
  classical
  let A := univ.filter (fun L : LinearExt Q => rankOf L x < rankOf L y)
  have hc : (univ.filter (fun L : LinearExt (OrdSum P Q) =>
      rankOf L (inr x) < rankOf L (inr y))).card = ((univ : Finset (LinearExt P)) ×ˢ A).card := by
    apply Finset.card_equiv extensions
    intro L
    simpa [A, extensions] using (right_before L x y).symm
  have hn : (extCount P : ℝ) ≠ 0 := by exact_mod_cast (extCount_pos P).ne'
  unfold probLt probEvent
  rw [hc, card_product, card_univ, extCount_ordSum, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_left _ _ hn

theorem probLt_cross (x : P) (y : Q) :
    probLt (OrdSum P Q) (inl x) (inr y) = 1 ∧ probLt (OrdSum P Q) (inr y) (inl x) = 0 :=
  ⟨probLt_of_lt _ (inl_lt_inr x y), probLt_of_ge _ (inl_lt_inr x y).le⟩

theorem minority_bound {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ x y : P, min (probLt P x y) (probLt P y x) ≤ a)
    (hq : ∀ x y : Q, min (probLt Q x y) (probLt Q y x) ≤ a) :
    ∀ x y : OrdSum P Q, min (probLt _ x y) (probLt _ y x) ≤ a := by
  rintro ⟨x | x⟩ ⟨y | y⟩
  · change min (probLt _ (inl x) (inl y)) (probLt _ (inl y) (inl x)) ≤ a
    rw [probLt_inl,probLt_inl]
    exact hp x y
  · exact (min_le_right _ _).trans ((probLt_cross x y).2.le.trans ha)
  · exact (min_le_left _ _).trans ((probLt_cross y x).2.le.trans ha)
  · change min (probLt _ (inr x) (inr y)) (probLt _ (inr y) (inr x)) ≤ a
    rw [probLt_inr,probLt_inr]
    exact hq x y

end OrdSum

abbrev PadPoset (P : Type) := OrdSum (OrdSum (Fin 5) P) (Fin 10)

omit [Fintype P] [DecidableEq P] in
theorem pad_notTotal (h : IsNotTotalOrder P) : IsNotTotalOrder (PadPoset P) := by
  obtain ⟨x,y,hx,hy⟩ := h
  exact ⟨OrdSum.inl (OrdSum.inr x), OrdSum.inl (OrdSum.inr y),
    fun e => hx (OrdSum.inr_le_inr.mp (OrdSum.inl_le_inl.mp e)),
    fun e => hy (OrdSum.inr_le_inr.mp (OrdSum.inl_le_inl.mp e))⟩

theorem pad_minority_bound {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x y : P, min (probLt P x y) (probLt P y x) ≤ a) :
    ∀ x y : PadPoset P, min (probLt _ x y) (probLt _ y x) ≤ a := by
  have chain (n : ℕ) (x y : Fin n) : min (probLt _ x y) (probLt _ y x) ≤ a := by
    rcases le_total x y with hh | hh
    · exact (min_le_right _ _).trans ((probLt_of_ge _ hh).le.trans ha)
    · exact (min_le_left _ _).trans ((probLt_of_ge _ hh).le.trans ha)
  exact OrdSum.minority_bound ha (OrdSum.minority_bound ha (chain 5) h) (chain 10)

omit [Fintype P] [DecidableEq P] in
theorem IsIncomp.symm {x y : P} (h : IsIncomp x y) : IsIncomp y x := ⟨h.2,h.1⟩

omit [Fintype P] [DecidableEq P] in
theorem IsIncomp.ne {x y : P} (h : IsIncomp x y) : x ≠ y := fun e => h.1 (le_of_eq e)

namespace LinearExt

/-- Relabel two consecutive ranks. The only comparison reversed by this permutation
is between the two specified letters. -/
def swapAt (L : LinearExt P) {x y : P} (h : IsIncomp x y)
    (hadj : rankOf L y = rankOf L x + 1) : LinearExt P where
  toEquiv := L.toEquiv.trans (Equiv.swap x y)
  mono a b hab := by
    change rankOf L (Equiv.swap x y a) ≤ rankOf L (Equiv.swap x y b)
    rcases eq_or_lt_of_le hab with rfl | hab
    · exact le_rfl
    have hl := rankOf_strictMono L hab
    have hi (u v : P) : rankOf L u = rankOf L v ↔ u = v := (rankOf_injective L).eq_iff
    by_cases ax : a = x <;> by_cases ay : a = y <;>
      by_cases bx : b = x <;> by_cases by' : b = y
    all_goals simp_all [Equiv.swap_apply_def, IsIncomp]
    all_goals grind

theorem rank_swapAt (L : LinearExt P) {x y : P} (h : IsIncomp x y)
    (hadj : rankOf L y = rankOf L x + 1) (z : P) :
    rankOf (L.swapAt h hadj) z = rankOf L (Equiv.swap x y z) := rfl

end LinearExt

def swapAdj {x y : P} (h : IsIncomp x y) :
    {L : LinearExt P // rankOf L y = rankOf L x + 1} ≃
    {L : LinearExt P // rankOf L x = rankOf L y + 1} where
  toFun L := ⟨L.1.swapAt h L.2, by simpa only [LinearExt.rank_swapAt, Equiv.swap_apply_left,
    Equiv.swap_apply_right] using L.2⟩
  invFun L := ⟨L.1.swapAt h.symm L.2, by simpa only [LinearExt.rank_swapAt, Equiv.swap_apply_left,
    Equiv.swap_apply_right] using L.2⟩
  left_inv L := Subtype.ext (LinearExt.ext_rank (fun z => by
    simp only [LinearExt.rank_swapAt, Equiv.swap_comm y x, Equiv.swap_apply_self]))
  right_inv L := Subtype.ext (LinearExt.ext_rank (fun z => by
    simp only [LinearExt.rank_swapAt, Equiv.swap_comm y x, Equiv.swap_apply_self]))

theorem probAdj_symm {x y : P} (h : IsIncomp x y) : probAdj P x y = probAdj P y x := by
  unfold probAdj probEvent
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, Fintype.card_congr (swapAdj h)]

theorem adjacent_iff_no_between (L : LinearExt P) (x y : P) :
    rankOf L y = rankOf L x + 1 ↔ rankOf L x < rankOf L y ∧
      ∀ t, ¬ (rankOf L x < rankOf L t ∧ rankOf L t < rankOf L y) := by
  constructor
  · intro e
    exact ⟨by omega, fun _ => by omega⟩
  · rintro ⟨hlt,h⟩
    by_contra hn
    let i : Fin (Fintype.card P) := ⟨rankOf L x + 1, by have := rankOf_lt_card L y; omega⟩
    have hi : rankOf L (L.toEquiv i) = rankOf L x + 1 := congrArg Fin.val (L.toEquiv.symm_apply_apply i)
    exact h (L.toEquiv i) (by omega)

structure Contract {P : Type} [PartialOrder P] (x y : P) (_inc : IsIncomp x y) where
  val : P
  kept : val ≠ y

namespace Contract

def equivKept (x y : P) (h : IsIncomp x y) : Contract x y h ≃ {z : P // z ≠ y} :=
  ⟨fun z => ⟨z.val,z.kept⟩, fun z => ⟨z.val,z.property⟩, fun _ => rfl, fun _ => rfl⟩

instance {x y : P} {h : IsIncomp x y} : DecidableEq (Contract x y h) :=
  (equivKept x y h).decidableEq

instance {x y : P} {h : IsIncomp x y} : Fintype (Contract x y h) := Fintype.ofEquiv _ (equivKept x y h).symm

def Below (x y z : P) : Prop := z ≤ x ∨ z ≤ y
def Above (x y z : P) : Prop := x ≤ z ∨ y ≤ z

omit [Fintype P] [DecidableEq P] in
theorem at_block {x y : P} (h : IsIncomp x y) (z : Contract x y h)
    (hb : Below x y z.val) (ha : Above x y z.val) : z.val = x := by
  rcases hb with hx | hy <;> rcases ha with hx' | hy'
  · exact le_antisymm hx hx'
  · exact (h.2 (hy'.trans hx)).elim
  · exact (h.1 (hx'.trans hy)).elim
  · exact (z.kept (le_antisymm hy hy')).elim

/-- The second clause records paths through the identified vertex. -/
instance order {x y : P} (h : IsIncomp x y) : PartialOrder (Contract x y h) where
  le a b := a.val ≤ b.val ∨ Below x y a.val ∧ Above x y b.val
  le_refl _ := Or.inl le_rfl
  le_trans a b c h₁ h₂ := by
    rcases h₁ with hab | ⟨ha,hb₁⟩ <;> rcases h₂ with hbc | ⟨hb,hc⟩
    · exact Or.inl (hab.trans hbc)
    · exact Or.inr ⟨hb.elim (fun t => Or.inl (hab.trans t)) (fun t => Or.inr (hab.trans t)), hc⟩
    · exact Or.inr ⟨ha,hb₁.elim (fun t => Or.inl (t.trans hbc)) (fun t => Or.inr (t.trans hbc))⟩
    · exact Or.inr ⟨ha,hc⟩
  le_antisymm a b h₁ h₂ := by
    apply (equivKept x y h).injective
    apply Subtype.ext
    change a.val = b.val
    rcases h₁ with hab | ⟨ha,hb⟩ <;> rcases h₂ with hba | ⟨hb',ha'⟩
    · exact le_antisymm hab hba
    · have ba : Below x y a.val := hb'.elim (fun t => Or.inl (hab.trans t)) (fun t => Or.inr (hab.trans t))
      have ab : Above x y b.val := ha'.elim (fun t => Or.inl (t.trans hab)) (fun t => Or.inr (t.trans hab))
      exact (at_block h a ba ha').trans (at_block h b hb' ab).symm
    · have bb : Below x y b.val := ha.elim (fun t => Or.inl (hba.trans t)) (fun t => Or.inr (hba.trans t))
      have aa : Above x y a.val := hb.elim (fun t => Or.inl (t.trans hba)) (fun t => Or.inr (t.trans hba))
      exact (at_block h a ha aa).trans (at_block h b bb hb).symm
    · exact (at_block h a ha ha').trans (at_block h b hb' hb).symm

def collapse {x y : P} (h : IsIncomp x y) (t : P) : Contract x y h :=
  if e : t = y then ⟨x,h.ne⟩ else ⟨t,e⟩

omit [Fintype P] in
theorem collapse_eq {x y : P} (h : IsIncomp x y) (s t : P) :
    collapse h s = collapse h t ↔ s = t ∨ s = x ∧ t = y ∨ s = y ∧ t = x := by
  by_cases hs : s = y <;> by_cases ht : t = y
  all_goals simp [collapse, hs, ht, Contract.mk.injEq]
  all_goals grind

omit [Fintype P] in
theorem collapse_mono {x y : P} (h : IsIncomp x y) :
    Monotone (collapse h) := by
  intro a b hab
  change (collapse h a).val ≤ (collapse h b).val ∨ _
  by_cases ha : a = y <;> by_cases hb : b = y <;>
    simp_all [collapse, Below, Above]

section Expand
variable {x y : P} (h : IsIncomp x y)

def expandKey (R : LinearExt (Contract x y h)) (z : P) : ℕ :=
  2 * rankOf R (collapse h z) + if z = y then 1 else 0

theorem expandKey_inj (R : LinearExt (Contract x y h)) : Function.Injective (expandKey h R) := by
  intro a b eq
  have k : rankOf R (collapse h a) = rankOf R (collapse h b) := by
    unfold expandKey at eq
    split at eq <;> split at eq <;> omega
  rcases (collapse_eq h a b).mp (rankOf_injective R k) with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact e
  · simp [expandKey, h.ne, collapse] at eq
  · simp [expandKey, h.ne, collapse] at eq

theorem expandKey_mono (R : LinearExt (Contract x y h)) : StrictMono (expandKey h R) := by
  intro a b hab
  have hn : collapse h a ≠ collapse h b := by
    rw [ne_eq, collapse_eq]
    rintro (e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact hab.ne e
    · exact h.1 hab.le
    · exact h.2 hab.le
  have hr := rankOf_strictMono R (lt_of_le_of_ne (collapse_mono h hab.le) hn)
  unfold expandKey
  split <;> split <;> omega

noncomputable def expand (R : LinearExt (Contract x y h)) : LinearExt P :=
  LinearExt.ofKey (expandKey h R) (expandKey_inj h R) (expandKey_mono h R)

theorem expand_adjacent (R : LinearExt (Contract x y h)) :
    rankOf (expand h R) y = rankOf (expand h R) x + 1 := by
  have he : expandKey h R y = expandKey h R x + 1 := by simp [expandKey, collapse, h.ne]
  rw [adjacent_iff_no_between]
  simp only [expand, LinearExt.ofKey_before]
  exact ⟨by omega, fun _ => by omega⟩

theorem expand_before (R : LinearExt (Contract x y h)) (s t : P) :
    rankOf (expand h R) s < rankOf (expand h R) t ↔
      rankOf R (collapse h s) < rankOf R (collapse h t) ∨
        collapse h s = collapse h t ∧ s ≠ y ∧ t = y := by
  have same : collapse h s = collapse h t ↔
      rankOf R (collapse h s) = rankOf R (collapse h t) := (rankOf_injective R).eq_iff.symm
  rw [expand, LinearExt.ofKey_before, same]
  by_cases hs : s = y <;> by_cases ht : t = y
  all_goals simp [expandKey, hs, ht]
  all_goals omega

theorem compressKey_injective (K : LinearExt P) :
    Function.Injective (fun a : Contract x y h => rankOf K a.val) :=
  fun _ _ e => (equivKept x y h).injective (Subtype.ext (rankOf_injective K e))

theorem compressKey_strictMono (K : LinearExt P) (he : rankOf K y = rankOf K x + 1) :
    StrictMono (fun a : Contract x y h => rankOf K a.val) := by
  intro a b hab
  apply lt_of_le_of_ne _ ((compressKey_injective h K).ne hab.ne)
  rcases hab.le with le | ⟨ha,hb⟩
  · exact K.mono _ _ le
  · have ra : rankOf K a.val ≤ rankOf K x := by
      rcases ha with le | le
      · exact K.mono _ _ le
      · have := rankOf_strictMono K (lt_of_le_of_ne le a.kept)
        omega
    rcases hb with le | le
    · exact ra.trans (K.mono _ _ le)
    · exact ra.trans ((show rankOf K x ≤ rankOf K y by omega).trans (K.mono _ _ le))

noncomputable def compress (K : LinearExt P) (he : rankOf K y = rankOf K x + 1) :
    LinearExt (Contract x y h) :=
  LinearExt.ofKey (fun a : Contract x y h => rankOf K a.val)
    (compressKey_injective h K) (compressKey_strictMono h K he)

theorem compress_before (K : LinearExt P) (he : rankOf K y = rankOf K x+1)
    (a b : Contract x y h) : rankOf (compress h K he) a < rankOf (compress h K he) b ↔
      rankOf K a.val < rankOf K b.val :=
  LinearExt.ofKey_before _ (compressKey_injective h K) (compressKey_strictMono h K he) a b

/-- Uniform extensions of the contracted poset correspond to uniform ordered blocks.
For the ordered block starting with the second letter, apply this to the reversed pair. -/
noncomputable def blockEquiv :
    LinearExt (Contract x y h) ≃ {K : LinearExt P // rankOf K y = rankOf K x+1} where
  toFun R := ⟨expand h R,expand_adjacent h R⟩
  invFun K := compress h K.val K.2
  left_inv R := by
    apply LinearExt.ext_before
    intro a b
    rw [compress_before,expand_before]
    simp [collapse,a.kept,b.kept]
  right_inv K := by
    apply Subtype.ext
    apply LinearExt.ext_before
    intro a b
    rw [expand_before,compress_before,collapse_eq]
    have he := K.2
    have inj (u v : P) : rankOf K.val u = rankOf K.val v ↔ u = v := (rankOf_injective K.val).eq_iff
    by_cases ha : a = y <;> by_cases hb : b = y
    all_goals simp_all [collapse]
    all_goals grind

end Expand
end Contract

theorem probAdj_pos {x y : P} (h : IsIncomp x y) : 0 < probAdj P x y := by
  obtain ⟨R⟩ := nonempty_linearExt (Contract x y h)
  exact (probEvent_pos_iff P _).2 ⟨Contract.expand h R, Contract.expand_adjacent h R⟩

theorem probLt_pos {x y : P} (h : IsIncomp x y) : 0 < probLt P x y :=
  (probAdj_pos h).trans_le (probAdj_le_probLt P x y)

def majLt (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (a : ℝ) (x y : P) : Prop :=
  x ≠ y ∧ probLt P y x ≤ a

section Majority
variable {a : ℝ} (ha : a < 1 / 3)
  (bound : ∀ x y : P, min (probLt P x y) (probLt P y x) ≤ a)

include bound in
theorem majLt_total {x y : P} (h : x ≠ y) : majLt P a x y ∨ majLt P a y x := by
  rcases min_le_iff.mp (bound x y) with hx | hy
  · exact Or.inr ⟨h.symm,hx⟩
  · exact Or.inl ⟨h,hy⟩

include ha in
theorem majLt_asymm {x y : P} (h : majLt P a x y) : ¬ majLt P a y x := by
  intro g
  linarith [probLt_add_symm P h.1, h.2, g.2]

theorem probLt_triangle (x y z : P) :
    probLt P z x ≤ probLt P z y + probLt P y x := by
  refine le_trans (probEvent_mono P (E := fun L => rankOf L z < rankOf L x)
    (F := fun L => rankOf L z < rankOf L y ∨ rankOf L y < rankOf L x) ?_)
    (probEvent_union_le P _ _)
  intro L h
  omega

include ha bound in
theorem majLt_trans {x y z : P} (h : majLt P a x y) (g : majLt P a y z) : majLt P a x z := by
  have hxz : x ≠ z := by rintro rfl; exact majLt_asymm ha h g
  rcases majLt_total bound hxz with hh | hh
  · exact hh
  · exfalso
    linarith [probLt_triangle x y z, probLt_add_symm P hxz, h.2, g.2, hh.2]

noncomputable def majorityIndex (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    (a : ℝ) (x : P) : ℕ := by
  classical
  exact (univ.filter (fun t => majLt P a t x)).card

include ha bound in
theorem majorityIndex_lt {x y : P} (h : majLt P a x y) :
    majorityIndex P a x < majorityIndex P a y := by
  classical
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · exact monotone_filter_right _ fun _ _ g => majLt_trans ha bound g h
  · intro e
    have hx : x ∈ univ.filter (fun t => majLt P a t y) := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [← e] at hx
    exact (mem_filter.mp hx).2.1 rfl

include ha bound in
noncomputable def majorityOrder : Fin (Fintype.card P) ≃ P := by
  classical
  let k := majorityIndex P a
  have hb (x : P) : k x < Fintype.card P := by
    change (univ.filter _).card < Fintype.card P
    rw [← card_univ]
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩
    intro e
    have hx := Finset.eq_univ_iff_forall.mp e x
    exact (mem_filter.mp hx).2.1 rfl
  let f (x : P) : Fin (Fintype.card P) := ⟨k x,hb x⟩
  refine (Equiv.ofBijective f ?_).symm
  apply (Fintype.bijective_iff_injective_and_card f).2
  refine ⟨?_, (Fintype.card_fin _).symm⟩
  intro x y eq
  by_contra hn
  have he : k x = k y := congrArg Fin.val eq
  rcases majLt_total bound hn with hh | hh
  · exact (majorityIndex_lt ha bound hh).ne he
  · exact (majorityIndex_lt ha bound hh).ne he.symm

theorem majorityOrder_spec (i j : Fin (Fintype.card P)) (hij : i < j) :
    let v := majorityOrder ha bound
    probLt P (v j) (v i) ≤ a ∧ 1 - a ≤ probLt P (v i) (v j) := by
  let v := majorityOrder ha bound
  have hk (z : P) : (v.symm z).val = majorityIndex P a z := rfl
  have hij' : majorityIndex P a (v i) < majorityIndex P a (v j) := by
    rw [← hk, ← hk, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hij
  have hn := v.injective.ne hij.ne
  rcases majLt_total bound hn with h | h
  · exact ⟨h.2, by linarith [h.2, probLt_add_symm P hn]⟩
  · exact (hij'.asymm (majorityIndex_lt ha bound h)).elim

end Majority

section Cuts
variable {n : ℕ} (v : Fin n ≃ P)

noncomputable def d_val (i : Fin n) : ℝ := meanRank P (v i) - i.val

theorem meanRank_eq_sum_probLt (x : P) : meanRank P x = ∑ k, probLt P (v k) x := by
  change expectation P _ = _
  simp only [probLt, probEvent_eq_expectation, ← expectation_sum]
  apply expectation_congr
  intro L
  rw [sum_boole]
  have hc := card_filter_equiv v (fun i => rankOf L (v i) < rankOf L x)
    (fun y => rankOf L y < rankOf L x) (fun _ => Iff.rfl)
  exact_mod_cast (rankOf_eq_card_before L x).trans hc.symm

noncomputable def inversionTerm (i k : Fin n) : ℝ :=
  probLt P (v k) (v i) - if k < i then 1 else 0

theorem inversionTerm_skew (i k : Fin n) : inversionTerm v i k = -inversionTerm v k i := by
  unfold inversionTerm
  rcases lt_trichotomy i k with h | rfl | h
  · simp [h, h.not_gt]
    linarith [probLt_add_symm P (v.injective.ne h.ne)]
  · simp
  · simp [h, h.not_gt]
    linarith [probLt_add_symm P (v.injective.ne h.ne)]

theorem d_val_eq_sum (i : Fin n) : d_val v i = ∑ k, inversionTerm v i k := by
  rw [d_val, meanRank_eq_sum_probLt v]
  have hi : (univ.filter (fun k : Fin n => k < i)).card = i.val :=
    (Fin.card_filter_val_lt (n := n) (m := i.val)).trans (min_eq_right i.isLt.le)
  simp only [inversionTerm, sum_sub_distrib, sum_boole, hi]

theorem internal_inversions_cancel (S : Finset (Fin n)) :
    ∑ i ∈ S, ∑ k ∈ S, inversionTerm v i k = 0 := by
  have h : (∑ i ∈ S, ∑ k ∈ S, inversionTerm v i k) =
      -(∑ i ∈ S, ∑ k ∈ S, inversionTerm v i k) := calc
    _ = ∑ i ∈ S, ∑ k ∈ S, -inversionTerm v k i :=
      sum_congr rfl (fun i _ => sum_congr rfl (fun k _ => inversionTerm_skew v i k))
    _ = _ := by simp only [sum_neg_distrib]; exact congrArg Neg.neg (Finset.sum_comm)
  linarith

theorem cut_inversion (j : Fin n) :
    ∑ i ∈ univ.filter (· ≤ j), d_val v i =
      ∑ i ∈ univ.filter (· ≤ j), ∑ k ∈ univ.filter (j < ·), probLt P (v k) (v i) := by
  let S := univ.filter (· ≤ j)
  let T := univ.filter (j < ·)
  have splitSum (i : Fin n) : d_val v i =
      (∑ k ∈ S, inversionTerm v i k) + ∑ k ∈ T, inversionTerm v i k := by
    rw [d_val_eq_sum]
    simpa only [S, T, not_le] using
      (sum_filter_add_sum_filter_not univ (fun k => k ≤ j) (inversionTerm v i)).symm
  change ∑ i ∈ S, d_val v i = ∑ i ∈ S, ∑ k ∈ T, probLt P (v k) (v i)
  rw [sum_congr rfl (fun i (_ : i ∈ S) => splitSum i), sum_add_distrib,
    internal_inversions_cancel v S, zero_add]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro k hk
  have hik := lt_of_le_of_lt (mem_filter.mp hi).2 (mem_filter.mp hk).2
  simp [inversionTerm, hik.not_gt]

theorem cut_inversion_nonneg (j : Fin n) : 0 ≤ ∑ i ∈ univ.filter (· ≤ j), d_val v i := by
  rw [cut_inversion]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => probEvent_nonneg _ _

theorem sum_d_val : ∑ i, d_val v i = 0 := by
  simp only [d_val_eq_sum]
  exact internal_inversions_cancel v univ

theorem exists_positive_d_val (hnt : IsNotTotalOrder P) : ∃ i, 0 < d_val v i := by
  obtain ⟨x,y,h⟩ := hnt
  have step (i k : Fin n) (hik : i < k) (hp : 0 < probLt P (v k) (v i)) :
      ∃ t, 0 < d_val v t := by
    by_contra! hf
    have hi : i ∈ univ.filter (· ≤ i) := by simp
    have hk : k ∈ univ.filter (i < ·) := by simpa using hik
    have h₁ := single_le_sum (f := fun k => probLt P (v k) (v i))
      (fun _ _ => probEvent_nonneg _ _) hk
    have h₂ := single_le_sum (f := fun t => ∑ k ∈ univ.filter (i < ·), probLt P (v k) (v t))
      (fun _ _ => sum_nonneg fun _ _ => probEvent_nonneg _ _) hi
    rw [← cut_inversion] at h₂
    exact (hp.trans_le (h₁.trans h₂)).not_ge (sum_nonpos fun t _ => hf t)
  rcases lt_or_gt_of_ne (v.symm.injective.ne h.ne) with hi | hi
  · apply step _ _ hi
    simpa using probLt_pos h.symm
  · apply step _ _ hi
    simpa using probLt_pos h

theorem exists_rightmost_maximizer (hnt : IsNotTotalOrder P) :
    ∃ i : Fin n, 0 < d_val v i ∧ (∀ k, d_val v k ≤ d_val v i) ∧
      ∀ k, i < k → d_val v k < d_val v i := by
  classical
  obtain ⟨j,hj⟩ := exists_positive_d_val v hnt
  obtain ⟨m,_,hm⟩ := univ.exists_max_image (d_val v) ⟨j,mem_univ _⟩
  let S := univ.filter (fun k => d_val v k = d_val v m)
  have hS : S.Nonempty := ⟨m,by simp [S]⟩
  let i := S.max' hS
  have he := (mem_filter.mp (S.max'_mem hS)).2
  have hei : d_val v i = d_val v m := he
  refine ⟨i, hei.symm ▸ hj.trans_le (hm _ (mem_univ _)), fun k => hei.symm ▸ hm k (mem_univ _), ?_⟩
  intro k hik
  rw [show d_val v i = d_val v m from he]
  exact lt_of_le_of_ne (hm _ (mem_univ _)) (fun h => hik.not_ge
    (S.le_max' k (mem_filter.mpr ⟨mem_univ _,h⟩)))

end Cuts

theorem rankOf_fin {n : ℕ} (L : LinearExt (Fin n)) (x : Fin n) : rankOf L x = x.val := by
  have hf : univ.filter (fun y => rankOf L y < rankOf L x) =
      univ.filter (fun y : Fin n => y.val < x.val) :=
    Finset.filter_congr (fun _ _ => (rankOf_strictMono L).lt_iff_lt)
  exact (rankOf_eq_card_before L x).trans ((congrArg Finset.card hf).trans
    ((Fin.card_filter_val_lt (n := n) (m := x.val)).trans (min_eq_right x.isLt.le)))

def padBottom (P : Type) (i : Fin 5) : PadPoset P := OrdSum.inl (OrdSum.inl i)
def padTop (P : Type) (i : Fin 10) : PadPoset P := OrdSum.inr i

theorem rank_padBottom (L : LinearExt (PadPoset P)) (i : Fin 5) :
    rankOf L (padBottom P i) = i.val := by
  obtain ⟨⟨A,B⟩,rfl⟩ := OrdSum.extensions.symm.surjective L
  obtain ⟨⟨C,D⟩,rfl⟩ := OrdSum.extensions.symm.surjective A
  exact rankOf_fin C i

theorem rank_padTop (L : LinearExt (PadPoset P)) (i : Fin 10) :
    rankOf L (padTop P i) = 5 + Fintype.card P + i.val := by
  obtain ⟨⟨A,B⟩,rfl⟩ := OrdSum.extensions.symm.surjective L
  change Fintype.card (OrdSum (Fin 5) P) + rankOf B i = _
  rw [OrdSum.card, Fintype.card_fin, rankOf_fin]

theorem majorityExtension {a : ℝ} (ha : a < 1 / 3) (v : Fin (Fintype.card P) ≃ P)
    (hv : ∀ i j, i < j → probLt P (v j) (v i) ≤ a) : ∀ x y : P, x ≤ y → v.symm x ≤ v.symm y := by
  intro x y h
  by_contra! hg
  have hh := hv _ _ hg
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, probLt_of_lt P
    (lt_of_le_of_ne h (fun e => hg.ne (congrArg v.symm e.symm)))] at hh
  linarith

theorem padded_majority_positions {a : ℝ} (ha : a < 1 / 3)
    (v : Fin (Fintype.card (PadPoset P)) ≃ PadPoset P)
    (hv : ∀ i j, i < j → probLt _ (v j) (v i) ≤ a) :
    (∀ b : Fin 5, (v.symm (padBottom P b)).val = b.val ∧ d_val v (v.symm (padBottom P b)) = 0) ∧
    (∀ t : Fin 10, (v.symm (padTop P t)).val = 5 + Fintype.card P + t.val ∧
      d_val v (v.symm (padTop P t)) = 0) := by
  let L : LinearExt (PadPoset P) := ⟨v, majorityExtension ha v hv⟩
  have fixed (z : PadPoset P) (k : ℕ) (h : ∀ R : LinearExt (PadPoset P), rankOf R z = k) :
      (v.symm z).val = k ∧ d_val v (v.symm z) = 0 := by
    have hk : (v.symm z).val = k := h L
    refine ⟨hk, ?_⟩
    rw [d_val, Equiv.apply_symm_apply, hk, sub_eq_zero]
    change expectation _ _ = _
    calc
      expectation _ (fun R => (rankOf R z : ℝ)) = expectation _ (fun _ => (k : ℝ)) :=
        expectation_congr _ (fun R => by rw [h R])
      _ = _ := expectation_const _ _
  exact ⟨fun b => fixed _ _ (fun R => rank_padBottom R b),
    fun t => fixed _ _ (fun R => rank_padTop R t)⟩

theorem pad_displacements {a : ℝ} (ha : a < 1/3)
    (v : Fin (Fintype.card (PadPoset P)) ≃ PadPoset P)
    (hv : ∀ i j, i < j → probLt _ (v j) (v i) ≤ a) (i : Fin (Fintype.card (PadPoset P))) :
    (∀ hi : i.val < 5, v i = padBottom P ⟨i.val,hi⟩ ∧ d_val v i = 0) ∧
    (Fintype.card (PadPoset P)-10 ≤ i.val →
      ∃ t : Fin 10, v i = padTop P t ∧ d_val v i = 0) := by
  obtain ⟨bot,top⟩ := padded_majority_positions ha v hv
  constructor
  · intro hi
    let b : Fin 5 := ⟨i.val,hi⟩
    have e : v.symm (padBottom P b) = i := Fin.ext (bot b).1
    exact ⟨(v.symm_apply_eq.mp e).symm,e ▸ (bot b).2⟩
  · intro hi
    have n : Fintype.card (PadPoset P) = 5+Fintype.card P+10 := by
      simp only [PadPoset,OrdSum.card,Fintype.card_fin]
    have h := i.isLt
    let t : Fin 10 := ⟨i.val-(5+Fintype.card P),by omega⟩
    have e : v.symm (padTop P t) = i := Fin.ext (by rw [(top t).1]; dsimp [t]; omega)
    exact ⟨t,(v.symm_apply_eq.mp e).symm,e ▸ (top t).2⟩

end PosetBalance
