module
public import PosetBalance.SpecGate
public import PosetBalance.YoungDiagrams
public import PosetBalance.NumericCert
public import PosetBalance.PosetBasics
public import PosetBalance.PivotIdeal
public import PosetBalance.PairTails
public import PosetBalance.FiberSorting

@[expose] public section

namespace PosetBalance

open Finset
open scoped BigOperators Classical

set_option maxHeartbeats 3000000

variable {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]

/-- The first gap of the ordered short triple contains at least two letters. -/
def CrossingLongGap (x b c : P) (L : LinearExt P) : Prop :=
  rankOf L x < rankOf L b ∧ rankOf L b < rankOf L c ∧ rankOf L x + 3 ≤ rankOf L b

/-- The exceptional first gap, restricted to extensions in which the outer pair is forward. -/
def CrossingException (x b y : P) (L : LinearExt P) : Prop :=
  rankOf L b < rankOf L x ∧ rankOf L x < rankOf L y ∧ rankOf L b + 2 ≤ rankOf L x

noncomputable def crossingXi (x b y : P) : ℝ := probEvent P (CrossingException x b y)

/-- The surplus of the short triple, in the equivalent mean-span form of (4.3). -/
noncomputable def crossingZ (x b c : P) : ℝ :=
  meanRank P c - meanRank P x -
    (4 - 3 * (pair_p P x b + pair_p P b c) - 2 * blockMass x b c)

noncomputable def crossingD (a : ℚ) (x y : P) : ℝ :=
  2 * (4 * (a : ℝ) - 1 - pair_p P x y - pair_beta P x y)

/-- Difference of corrected displacements at local positions two and zero.
The incoming reversal probability is the only data needed from the preceding position. -/
noncomputable def crossingDrop (x b c y : P) (incoming : ℝ) : ℝ :=
  meanRank P c - meanRank P x - 2 + pair_p P b c - pair_p P c y - incoming + pair_p P x b

/-- Local majority and order data for the four positions of Theorem 5.1. -/
structure CrossingWindow (a : ℚ) (x b c y : P) (incoming : ℝ) : Prop where
  first_lt_third : x < c
  second_lt_fourth : b < y
  first_incomp : IsIncomp x b
  middle_incomp : IsIncomp b c
  outer_incomp : IsIncomp x y
  incoming_le : incoming ≤ (a : ℝ)
  first_le : pair_p P x b ≤ (a : ℝ)
  middle_le : pair_p P b c ≤ (a : ℝ)
  last_le : pair_p P c y ≤ (a : ℝ)

structure CrossingBudget (a : ℚ) (x b c y : P) (incoming delta : ℝ) : Prop where
  drop_bound :
    2 * (((a : ℝ) - pair_p P x b) + ((a : ℝ) - pair_p P b c)) +
      ((a : ℝ) - incoming) + ((a : ℝ) - pair_p P c y) + delta + crossingZ x b c <
        2 * (3 * (a : ℝ) - 1 + blockMass x b c)
  upper :
    2 * (3 * (a : ℝ) - 1 + blockMass x b c) ≤
      min (crossingD a x y) (2 * lam_r a * (u0_r a - pair_p P x y - crossingXi x b y))

namespace Crossing

noncomputable def mark (p : Prop) : ℝ := if p then 1 else 0

theorem mark_nonneg (p : Prop) : 0 ≤ mark p := by
  by_cases hp : p <;> simp [mark, hp]

theorem mark_expect (E : LinearExt P → Prop) [DecidablePred E] :
    expectation P (fun L => mark (E L)) = probEvent P E := by
  rw [probEvent_eq_expectation]
  apply expectation_congr
  intro L
  by_cases h : E L <;> simp [mark, h]

/-- A unit of surplus is transferred across each singly adjacent end of a
noncontiguous ordered triple. The two partner events have opposite reversed edges. -/
theorem longGap_le_surplus {x b c : P} (hxc : x < c) (hxb : IsIncomp x b)
    (hbc : IsIncomp b c) : probEvent P (CrossingLongGap x b c) ≤ crossingZ x b c := by
  let A (L : LinearExt P) := rankOf L b = rankOf L x + 1 ∧ rankOf L b + 2 ≤ rankOf L c
  let A' (L : LinearExt P) := rankOf L x = rankOf L b + 1 ∧ rankOf L x + 2 ≤ rankOf L c
  let B (L : LinearExt P) := rankOf L c = rankOf L b + 1 ∧ rankOf L x + 2 ≤ rankOf L b
  let B' (L : LinearExt P) := rankOf L b = rankOf L c + 1 ∧ rankOf L x + 2 ≤ rankOf L c
  have hA : probEvent P A = probEvent P A' := by
    apply probEvent_slice_equiv _ _ _ _ (swapAdj hxb)
    intro L
    change rankOf L.val b + 2 ≤ rankOf L.val c ↔
      rankOf (L.val.swapAt hxb L.2) x + 2 ≤ rankOf (L.val.swapAt hxb L.2) c
    simp only [LinearExt.rank_swapAt, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hxc.ne.symm hbc.ne.symm]
  have hB : probEvent P B = probEvent P B' := by
    apply probEvent_slice_equiv _ _ _ _ (swapAdj hbc)
    intro L
    change rankOf L.val x + 2 ≤ rankOf L.val b ↔
      rankOf (L.val.swapAt hbc L.2) x + 2 ≤ rankOf (L.val.swapAt hbc L.2) c
    simp only [LinearExt.rank_swapAt,
      Equiv.swap_apply_of_ne_of_ne hxb.ne hxc.ne, Equiv.swap_apply_right]
  let i (p : Prop) : ℤ := if p then 1 else 0
  have cast_i (p : Prop) : ((i p : ℤ) : ℝ) = mark p := by
    by_cases hp : p <;> simp [i, mark, hp]
  have point (L : LinearExt P) :
      4 - 3 * (i (rankOf L b < rankOf L x) + i (rankOf L c < rankOf L b)) -
        2 * i (BlockThree L x b c) + i (CrossingLongGap x b c L) -
        i (A L) - i (B L) + i (A' L) + i (B' L) ≤ (rankOf L c : ℤ) - rankOf L x := by
    have hc := rankOf_strictMono L hxc
    have hb := (rankOf_injective L).ne hxb.ne
    have hd := (rankOf_injective L).ne hbc.ne
    dsimp only [i, A, B, A', B', BlockThree, CrossingLongGap]
    split_ifs <;> omega
  have h := expectation_mono P (fun L => (Int.cast_le (R := ℝ)).2 (point L))
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    cast_i, expectation_add, expectation_sub, expectation_mul, expectation_const, mark_expect] at h
  change 4 - 3 * (probLt P b x + probLt P c b) - 2 * blockMass x b c +
    probEvent P (CrossingLongGap x b c) - probEvent P A - probEvent P B +
    probEvent P A' + probEvent P B' ≤ meanRank P c - meanRank P x at h
  rw [hA, hB] at h
  unfold crossingZ
  change probEvent P (CrossingLongGap x b c) ≤
    meanRank P c - meanRank P x - (4 - 3 * (probLt P b x + probLt P c b) - 2 * blockMass x b c)
  linarith only [h]

theorem lambda_pos {a : ℚ} (cert : NumericCertStmt a) : 0 < lam_r a := by
  have h₁ : (2 : ℝ) / 7 < (a : ℝ) := by
    have hq : ((2 / 7 : ℚ) : ℝ) < (a : ℝ) := Rat.cast_lt.mpr cert.parameter.1
    simpa using hq
  have h₂ : (a : ℝ) < 1 / 3 := by
    have hq : (a : ℝ) < ((1 / 3 : ℚ) : ℝ) := Rat.cast_lt.mpr cert.parameter.2
    simpa using hq
  exact div_pos (by linarith) (by linarith)

theorem cutoff_mul {a : ℚ} (cert : NumericCertStmt a) :
    lam_r a * u0_r a = 3 * (a : ℝ) - 1 + lam_r a * a := by
  rw [u0_r, mul_div_cancel₀ _ (lambda_pos cert).ne']
  unfold K_r T_r
  ring

/-- The three disjoint pieces of the short reversed edge separate the exceptional gap
from the outer reversal. The ordered corner inequality then bounds the other arm. -/
theorem short_triple {a : ℚ} {x b c y : P} {incoming : ℝ}
    (facts : ClassicalOrderPolytopeFacts) (cert : NumericCertStmt a)
    (H : CrossingWindow a x b c y incoming) :
    blockMass x b c + pair_p P x y + pair_beta P x y ≤ pair_p P x b ∧
    blockMass x b c ≤ lam_r a * ((a : ℝ) - pair_p P x y - crossingXi x b y) := by
  let p := pair_p P x b
  let q := pair_p P b c
  let u := pair_p P x y
  let β := pair_beta P x y
  let ξ := crossingXi x b y
  let τ := blockMass x b c
  have order (L : LinearExt P) := rankOf_strictMono L H.first_lt_third
  have pred (L : LinearExt P) := rankOf_strictMono L H.second_lt_fourth
  have ne (L : LinearExt P) := (rankOf_injective L).ne H.outer_incomp.ne
  have bn (L : LinearExt P) := (rankOf_injective L).ne H.first_incomp.ne
  have cn (L : LinearExt P) := (rankOf_injective L).ne H.middle_incomp.ne
  have cy : c ≠ y := fun e => H.outer_incomp.1 (e ▸ H.first_lt_third.le)
  have cyn (L : LinearExt P) := (rankOf_injective L).ne cy
  have disj (L : LinearExt P) :
      mark (BlockThree L b x c) + mark (rankOf L y < rankOf L x) +
        mark (rankOf L y = rankOf L x + 1) ≤ mark (rankOf L b < rankOf L x) := by
    have := pred L
    have := cyn L
    have := bn L
    unfold mark BlockThree
    split_ifs <;> norm_num <;> omega
  have hd := expectation_mono P disj
  simp only [expectation_add, mark_expect] at hd
  change blockMass b x c + u + β ≤ p at hd
  rw [← blockMass_swap_left H.first_incomp H.first_lt_third.ne.symm H.middle_incomp.ne.symm] at hd
  refine ⟨hd, ?_⟩
  have pieces (L : LinearExt P) :
      mark (rankOf L x = rankOf L b + 1) + mark (rankOf L y < rankOf L x) +
      mark (CrossingException x b y L) = mark (rankOf L b < rankOf L x) := by
    have := pred L
    have := ne L
    unfold mark CrossingException
    split_ifs <;> norm_num <;> omega
  have hp := expectation_congr P pieces
  simp only [expectation_add, mark_expect] at hp
  change probAdj P b x + u + ξ = p at hp
  have ordered (L : LinearExt P) :
      mark (rankOf L x < rankOf L b ∧ rankOf L b < rankOf L c) +
        mark (rankOf L b < rankOf L x) + mark (rankOf L c < rankOf L b) = 1 := by
    have := order L
    have := bn L
    have := cn L
    unfold mark
    split_ifs <;> norm_num <;> omega
  have ho := expectation_congr P ordered
  simp only [expectation_add, mark_expect, expectation_const] at ho
  let Q := probEvent P (fun L => rankOf L x < rankOf L b ∧ rankOf L b < rankOf L c)
  change Q + p + q = 1 at ho
  have corner := gap_corner (x := x) facts H.middle_incomp.ne
  have flip : probEvent P (fun L => rankOf L x + 1 = rankOf L b ∧ rankOf L b + 1 = rankOf L c) = τ :=
    probEvent_congr P (fun _ => and_congr eq_comm eq_comm)
  rw [flip] at corner
  let A := probEvent P (fun L => rankOf L x + 1 = rankOf L b ∧ rankOf L b < rankOf L c)
  let B := probEvent P (fun L => rankOf L x < rankOf L b ∧ rankOf L b + 1 = rankOf L c)
  change τ * Q ≤ A * B at corner
  have hA : A = probAdj P b x := calc
    A = probAdj P x b := by
      apply probEvent_congr
      intro L
      have := order L
      have := cn L
      omega
    _ = _ := probAdj_symm H.first_incomp
  have hB : B ≤ q := calc
    B ≤ probAdj P b c := probEvent_mono P
      (E := fun L => rankOf L x < rankOf L b ∧ rankOf L b + 1 = rankOf L c)
      (F := fun L => rankOf L c = rankOf L b + 1) (fun _ he => he.2.symm)
    _ = probAdj P c b := probAdj_symm H.middle_incomp
    _ ≤ q := probAdj_le_probLt P c b
  have hB₀ : 0 ≤ B := probEvent_nonneg P _
  have hp₀ : 0 ≤ probAdj P b x := probEvent_nonneg P _
  have hτ : 0 ≤ τ := probEvent_nonneg P _
  have h₁ : p ≤ (a : ℝ) := H.first_le
  have h₂ : q ≤ (a : ℝ) := H.middle_le
  have ha : (a : ℝ) < 1 / 3 := by
    have hq : (a : ℝ) < ((1 / 3 : ℚ) : ℝ) := Rat.cast_lt.mpr cert.parameter.2
    simpa using hq
  have hden : 0 < 1 - 2 * (a : ℝ) := by linarith
  have hprod := corner.trans (mul_le_mul hA.le (hB.trans h₂) hB₀ hp₀)
  have hq : 1 - 2 * (a : ℝ) ≤ Q := by linarith
  have ha₀ : 0 ≤ (a : ℝ) := (probEvent_nonneg P _ : 0 ≤ pair_p P x b).trans h₁
  have hlast : τ * (1 - 2 * (a : ℝ)) ≤ ((a : ℝ) - u - ξ) * a :=
    (mul_le_mul_of_nonneg_left hq hτ).trans
      (hprod.trans (mul_le_mul_of_nonneg_right (by linarith : probAdj P b x ≤ (a : ℝ) - u - ξ) ha₀))
  change τ ≤ ((a : ℝ) / (1 - 2 * (a : ℝ))) * ((a : ℝ) - u - ξ)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hden).2 (by linarith only [hlast])

end Crossing

theorem crossingZ_span (x b c : P) :
    meanRank P c - meanRank P x =
      4 - 3 * (pair_p P x b + pair_p P b c) - 2 * blockMass x b c + crossingZ x b c := by
  unfold crossingZ
  ring

theorem crossingD_eq (a : ℚ) (x y : P) :
    crossingD a x y = 4 * (U_r a - pair_p P x y) + 2 * (pair_p P x y - pair_beta P x y) := by
  unfold crossingD U_r
  ring

/-- Reflecting the five positions in the past-crossing argument exchanges the
incoming and outgoing edge probabilities and preserves the displacement drop. -/
theorem crossingDrop_dual (past x b c future : P) :
    crossingDrop (P := Pᵒᵈ) (OrderDual.toDual c) (OrderDual.toDual b)
      (OrderDual.toDual x) (OrderDual.toDual past) (pair_p P c future) =
    crossingDrop x b c future (pair_p P past x) := by
  unfold crossingDrop pair_p
  rw [meanRank_sub_dual c x, probLt_dual x b, probLt_dual past x, probLt_dual b c]
  ring

theorem crossing_minority_dual {a : ℚ}
    (bound : ∀ x y : P, min (probLt P x y) (probLt P y x) ≤ (a : ℝ)) (x y : Pᵒᵈ) :
    min (probLt Pᵒᵈ x y) (probLt Pᵒᵈ y x) ≤ (a : ℝ) := by
  change min (probLt Pᵒᵈ (OrderDual.toDual (OrderDual.ofDual x)) (OrderDual.toDual (OrderDual.ofDual y)))
    (probLt Pᵒᵈ (OrderDual.toDual (OrderDual.ofDual y)) (OrderDual.toDual (OrderDual.ofDual x))) ≤ _
  rw [probLt_dual (OrderDual.ofDual x) (OrderDual.ofDual y),
    probLt_dual (OrderDual.ofDual y) (OrderDual.ofDual x)]
  exact bound _ _

theorem crossing_budget {a : ℚ} {x b c y : P} {incoming delta : ℝ}
    (facts : ClassicalOrderPolytopeFacts) (cert : NumericCertStmt a)
    (H : CrossingWindow a x b c y incoming) (hdrop : crossingDrop x b c y incoming < -delta) :
    CrossingBudget a x b c y incoming delta := by
  obtain ⟨hd, ht⟩ := Crossing.short_triple facts cert H
  constructor
  · unfold crossingDrop at hdrop
    linarith only [hdrop, crossingZ_span x b c]
  · apply le_min
    · unfold crossingD
      linarith only [hd, H.first_le]
    · linarith only [ht, Crossing.cutoff_mul cert]

namespace Crossing

theorem consequences {a : ℚ} {x b c y : P} {incoming delta : ℝ}
    (cert : NumericCertStmt a) (H : CrossingWindow a x b c y incoming) (hδ : 0 ≤ delta)
    (B : CrossingBudget a x b c y incoming delta) :
    0 < pair_p P x y ∧ pair_p P x y ≤ (a : ℝ) ∧ pair_p P x y < u0_r a ∧
    0 < crossingD a x y ∧ crossingD a x y < 4 * U_r a ∧
    2 * (pair_p P x y - U_r a) < pair_p P x y - pair_beta P x y ∧
    crossingXi x b y + crossingZ x b c / (2 * lam_r a) < u0_r a - pair_p P x y := by
  have hZ := (probEvent_nonneg P _).trans (longGap_le_surplus H.first_lt_third H.first_incomp H.middle_incomp)
  have hξ : 0 ≤ crossingXi x b y := probEvent_nonneg P _
  have hu := pair_p_pos H.outer_incomp
  have hb := pair_beta_pos H.outer_incomp
  have hlam := lambda_pos cert
  have hD := B.drop_bound.trans_le (B.upper.trans (min_le_left _ _))
  have hcut := B.drop_bound.trans_le (B.upper.trans (min_le_right _ _))
  have hz : crossingZ x b c < 2 * lam_r a * (u0_r a - pair_p P x y - crossingXi x b y) := by
    linarith only [H.incoming_le, H.first_le, H.middle_le, H.last_le, hδ, hcut]
  have hz' : crossingZ x b c / (2 * lam_r a) < u0_r a - pair_p P x y - crossingXi x b y := by
    apply (div_lt_iff₀ (by linarith only [hlam] : 0 < 2 * lam_r a)).2
    linarith only [hz]
  have hd : 0 < crossingD a x y := by
    linarith only [H.incoming_le, H.first_le, H.middle_le, H.last_le, hδ, hZ, hD]
  have hu_le : pair_p P x y ≤ pair_p P x b := probEvent_mono P
    (fun L (h : rankOf L y < rankOf L x) => (rankOf_strictMono L H.second_lt_fourth).trans h)
  have hdiv := div_nonneg hZ (by linarith only [hlam] : 0 ≤ 2 * lam_r a)
  refine ⟨hu, hu_le.trans H.first_le, by linarith, hd, ?_, ?_, by linarith⟩
  · linarith only [crossingD_eq a x y, hu, hb]
  · linarith only [crossingD_eq a x y, hd]

/-- Integrate over the bases on the original extension scale. Its total mass is β. -/
noncomputable def weight {x y : P} (f : Bases x y → ℝ) : ℝ :=
  (∑ L, f L) / extCount P

theorem weight_mono {x y : P} {f g : Bases x y → ℝ} (h : ∀ L, f L ≤ g L) :
    weight f ≤ weight g := div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)

theorem weight_add {x y : P} (f g : Bases x y → ℝ) :
    weight (fun L => f L + g L) = weight f + weight g := by
  simp only [weight, sum_add_distrib, add_div]

theorem weight_sub {x y : P} (f g : Bases x y → ℝ) :
    weight (fun L => f L - g L) = weight f - weight g := by
  simp only [weight, sum_sub_distrib, sub_div]

theorem weight_sum {x y : P} {A : Type} [Fintype A] (f : A → Bases x y → ℝ) :
    weight (fun L => ∑ t, f t L) = ∑ t, weight (f t) := by
  unfold weight
  rw [sum_comm, sum_div]

theorem weight_one {x y : P} (h : IsIncomp x y) :
    weight (fun _ : Bases x y => 1) = pair_beta P x y := by
  simpa [weight] using base_count_mass h

theorem weight_loss {x y : P} (h : IsIncomp x y) :
    weight (fun L : Bases x y => baseLoss L) = pair_beta P x y * L_star x y := by
  have e := base_count_mass h
  have he : (0 : ℝ) < extCount P := Nat.cast_pos.mpr (extCount_pos P)
  have hb := pair_beta_pos h
  rw [← e] at hb ⊢
  exact (div_mul_div_cancel₀' ((div_pos_iff_of_pos_right he).mp hb).ne' _ _).symm

theorem weight_card {x y : P} (p : Bases x y → Prop) [DecidablePred p] :
    weight (fun L => mark (p L)) = ((univ.filter p).card : ℝ) / extCount P := by
  unfold weight
  congr 1
  calc
    _ = ∑ L, (if p L then (1 : ℝ) else 0) := by
      apply sum_congr rfl
      intro L _
      by_cases h : p L <;> simp [mark, h]
    _ = _ := by rw [sum_boole]

theorem weight_injection {x y : P} (p : Bases x y → Prop) (q : LinearExt P → Prop)
    [DecidablePred p] [DecidablePred q]
    (f : {L : Bases x y // p L} → {K : LinearExt P // q K}) (hf : Function.Injective f) :
    weight (fun L => mark (p L)) ≤ probEvent P q := by
  rw [weight_card, probEvent]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (by simpa only [Fintype.card_subtype] using Fintype.card_le_of_injective f hf :
    (univ.filter p).card ≤ (univ.filter q).card)

/-- Bases are the ordered block y,x, so the first argument of blockEquiv is y. -/
theorem weight_contract {x y : P} (h : IsIncomp x y) (p : Bases x y → Prop)
    (q : LinearExt (Contract y x h.symm) → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ L, p L ↔ q ((Contract.blockEquiv h.symm).symm L)) :
    weight (fun L => mark (p L)) = pair_beta P x y * probEvent (Contract y x h.symm) q := by
  let e : Bases x y ≃ LinearExt (Contract y x h.symm) := (Contract.blockEquiv h.symm).symm
  have hc := @card_filter_equiv (Bases x y) (LinearExt (Contract y x h.symm))
    inferInstance (LinearExt.fintype _) e p q inferInstance inferInstance hpq
  have hn : (Fintype.card (Bases x y) : ℝ) = extCount (Contract y x h.symm) := by
    exact_mod_cast (@Fintype.card_congr (Bases x y) (LinearExt (Contract y x h.symm))
      inferInstance (LinearExt.fintype _) e)
  have hpos : (extCount (Contract y x h.symm) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (extCount_pos _) : (0 : ℝ) < _).ne'
  rw [weight_card, hc, ← base_count_mass h, hn, probEvent]
  exact (div_mul_div_cancel₀' hpos _ _).symm

/-- None of the ranks up to and including y changes when its successor x is deleted. -/
theorem compressed_rank {x y : P} (h : IsIncomp x y) (L : Bases x y)
    (z : Contract y x h.symm) (hz : rankOf L.val z.val ≤ rankOf L.val y) :
    rankOf ((Contract.blockEquiv h.symm).symm L) z = rankOf L.val z.val := by
  let R := (Contract.blockEquiv h.symm).symm L
  have before (t : Contract y x h.symm) :
      rankOf R t < rankOf R z ↔ rankOf L.val t.val < rankOf L.val z.val :=
    Contract.compress_before h.symm L.val L.2 t z
  rw [rankOf_eq_card_before _ z, rankOf_eq_card_before L.val z.val]
  apply card_bij (fun (t : Contract y x h.symm) _ => t.val)
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _, (before t).1 (mem_filter.mp ht).2⟩
  · intro t _ s _ e
    exact (Contract.equivKept y x h.symm).injective (Subtype.ext e)
  · intro t ht
    have hh := (mem_filter.mp ht).2
    have base : rankOf L.val x = rankOf L.val y + 1 := L.2
    have tx : t ≠ x := fun e => by subst t; omega
    let t' : Contract y x h.symm := ⟨t, tx⟩
    exact ⟨t', mem_filter.mpr ⟨mem_univ _, (before t').2 hh⟩, rfl⟩

def pivot {x y : P} (h : IsIncomp x y) : Contract y x h.symm := ⟨y, h.ne.symm⟩

def predecessor {x y : P} (h : IsIncomp x y) {t : P} (ht : t < y) : Contract y x h.symm :=
  ⟨t, fun e => h.1 (e ▸ ht.le)⟩

omit [Fintype P] [DecidableEq P] in
theorem predecessor_lt {x y : P} (h : IsIncomp x y) {t : P} (ht : t < y) :
    predecessor h ht < pivot h :=
  lt_of_le_of_ne (Or.inl ht.le) (fun e => ht.ne (congrArg Contract.val e))

/-- For t < y, incomparability with x is equivalent to the paper's exclusion t ≺ x,
since x and y themselves are incomparable. -/
noncomputable def candidates (x b y : P) : Finset P :=
  univ.filter (fun t => t < y ∧ t ≠ b ∧ IsIncomp t x)

theorem candidate_spec {x b y : P} (t : ↥(candidates x b y)) :
    t.val < y ∧ t.val ≠ b ∧ IsIncomp t.val x := (mem_filter.mp t.property).2

theorem mem_candidates_iff {x b y t : P} (h : IsIncomp x y) :
    t ∈ candidates x b y ↔ t < y ∧ t ≠ b ∧ ¬ t < x := by
  constructor
  · intro ht
    obtain ⟨hy, hb, hi⟩ := (mem_filter.mp ht).2
    exact ⟨hy, hb, fun hx => hi.1 hx.le⟩
  · rintro ⟨hy, hb, hx⟩
    have tx : t ≠ x := fun e => h.1 (e ▸ hy.le)
    exact mem_filter.mpr ⟨mem_univ _, hy, hb, fun he => hx (lt_of_le_of_ne he tx),
      fun he => h.1 (he.trans hy.le)⟩

def single {x y : P} (b t : P) (L : Bases x y) : Prop := BlockThree L.val t b y

def double {x y : P} (b t s : P) (L : Bases x y) : Prop :=
  single b t L ∧ rankOf L.val t = rankOf L.val s + 1

noncomputable def pi {x b y : P} (h : IsIncomp x y) (hb : b < y) (t : ↥(candidates x b y)) : ℝ :=
  beforeBlockProb (pivot h) [predecessor h hb, predecessor h (candidate_spec t).1]

theorem pi_nonneg {x b y : P} (h : IsIncomp x y) (hb : b < y) (t : ↥(candidates x b y)) :
    0 ≤ pi h hb t := probEvent_nonneg _ _

theorem weight_single {x b y : P} (h : IsIncomp x y) (hb : b < y) (t : ↥(candidates x b y)) :
    weight (fun L : Bases x y => mark (single b t.val L)) = pair_beta P x y * pi h hb t := by
  apply weight_contract h (single b t.val)
    (fun R => beforeBlockAt R (pivot h) 0 [predecessor h hb, predecessor h (candidate_spec t).1])
  intro L
  let R := (Contract.blockEquiv h.symm).symm L
  have rz : rankOf R (pivot h) = rankOf L.val y := compressed_rank h L _ le_rfl
  have pre (d : P) (hd : d < y) : rankOf R (predecessor h hd) = rankOf L.val d :=
    compressed_rank h L _ (rankOf_strictMono L.val hd).le
  change BlockThree L.val t.val b y ↔
    rankOf R (predecessor h hb) + 0 + 1 = rankOf R (pivot h) ∧
    rankOf R (predecessor h (candidate_spec t).1) + (0 + 1) + 1 = rankOf R (pivot h) ∧ True
  rw [rz, pre b hb, pre t.val (candidate_spec t).1]
  unfold BlockThree
  simp only [and_true]
  omega

theorem product_le_double {x b y : P} (facts : ClassicalOrderPolytopeFacts)
    (h : IsIncomp x y) (hb : b < y) (t s : ↥(candidates x b y)) (hne : t ≠ s) :
    pair_beta P x y * (pi h hb t * pi h hb s) ≤
      weight (fun L : Bases x y => mark (double b t.val s.val L)) := by
  let w := predecessor h hb
  let v (j : ↥(candidates x b y)) := predecessor h (candidate_spec j).1
  have nw (j : ↥(candidates x b y)) : v j ≠ w :=
    fun e => (candidate_spec j).2.1 (congrArg Contract.val e)
  have distinct : v t ≠ v s := fun e => hne (Subtype.ext (congrArg Contract.val e))
  have fkg := crossing_double_ending facts (predecessor_lt h hb)
    (predecessor_lt h (candidate_spec t).1) (predecessor_lt h (candidate_spec s).1)
    (nw t) (nw s) distinct
  let q := beforeBlockProb (pivot h) [w, v t, v s]
  have mass : weight (fun L : Bases x y => mark (double b t.val s.val L)) = pair_beta P x y * q := by
    apply weight_contract h (double b t.val s.val)
      (fun R => beforeBlockAt R (pivot h) 0 [w, v t, v s])
    intro L
    let R := (Contract.blockEquiv h.symm).symm L
    have rz : rankOf R (pivot h) = rankOf L.val y := compressed_rank h L _ le_rfl
    have rw' : rankOf R w = rankOf L.val b := compressed_rank h L _ (rankOf_strictMono L.val hb).le
    have rv (j : ↥(candidates x b y)) : rankOf R (v j) = rankOf L.val j.val :=
      compressed_rank h L _ (rankOf_strictMono L.val (candidate_spec j).1).le
    change (BlockThree L.val t.val b y ∧ rankOf L.val t.val = rankOf L.val s.val + 1) ↔
      rankOf R w + 0 + 1 = rankOf R (pivot h) ∧
      rankOf R (v t) + (0 + 1) + 1 = rankOf R (pivot h) ∧
      rankOf R (v s) + (0 + 1 + 1) + 1 = rankOf R (pivot h) ∧ True
    rw [rz, rw', rv t, rv s]
    unfold BlockThree
    simp only [and_true]
    omega
  rw [mass]
  exact mul_le_mul_of_nonneg_left fkg (pair_beta_pos h).le

noncomputable def total {x b y : P} (h : IsIncomp x y) (hb : b < y) : ℝ :=
  ∑ t : ↥(candidates x b y), pi h hb t

theorem unique_marks {A : Type} [Fintype A] (p : A → Prop)
    (hu : ∀ a b, p a → p b → a = b) : (∑ a, mark (p a)) = mark (∃ a, p a) := by
  by_cases he : ∃ a, p a
  · obtain ⟨a, ha⟩ := he
    rw [sum_eq_single a]
    · simp [mark, ha, show ∃ j, p j from ⟨a, ha⟩]
    · intro b _ hba
      have hn : ¬ p b := fun hb => hba (hu b a hb ha)
      simp [mark, hn]
    · simp
  · have hn (a : A) : ¬ p a := fun ha => he ⟨a, ha⟩
    rw [show mark (∃ a, p a) = 0 by simp [mark, he]]
    exact sum_eq_zero (fun a _ => by simp [mark, hn a])

theorem single_unique {x b y : P} (L : Bases x y) {t s : ↥(candidates x b y)}
    (ht : single b t.val L) (hs : single b s.val L) : t = s := by
  have et := ht.1
  have es := hs.1
  exact Subtype.ext (rankOf_injective L.val (by omega))

noncomputable def columnFour : YoungDiagram :=
  rectangleDiagram 4 1 (fun _ _ => True) (fun _ _ _ _ _ _ _ => trivial)

theorem mem_columnFour (i j : ℕ) : (i,j) ∈ columnFour ↔ i < 4 ∧ j = 0 := by
  rw [columnFour, mem_rectangleDiagram]
  simp only [and_true]
  omega

/-- Each letter of the four-row block is in the movable run ending at y. -/
theorem double_fits {x b y : P} (hxy : IsIncomp x y) (hxb : IsIncomp x b)
    (hby : b < y) (L : Bases x y)
    (occ : ∃ t s : ↥(candidates x b y), double b t.val s.val L) :
    columnFour ≤ baseDiagram L.val x y := by
  obtain ⟨t, s, ht, hs⟩ := occ
  have rt := ht.1
  have rb := ht.2
  have allow : (3, 0) ∈ baseDiagram L.val x y := by
    apply (mem_baseDiagram ..).2
    refine ⟨by omega, by have := rankOf_lt_card L.val x; omega, ?_⟩
    intro a d ha hd hi hj
    have ed : d = x := rankOf_injective L.val (by omega)
    subst d
    have rows : a = s.val ∨ a = t.val ∨ a = b ∨ a = y := by
      have ranks : rankOf L.val a = rankOf L.val s.val ∨ rankOf L.val a = rankOf L.val t.val ∨
          rankOf L.val a = rankOf L.val b ∨ rankOf L.val a = rankOf L.val y := by omega
      rcases ranks with e | e | e | e
      · exact Or.inl (rankOf_injective L.val e)
      · exact Or.inr (Or.inl (rankOf_injective L.val e))
      · exact Or.inr (Or.inr (Or.inl (rankOf_injective L.val e)))
      · exact Or.inr (Or.inr (Or.inr (rankOf_injective L.val e)))
    rcases rows with rfl | rfl | rfl | rfl
    · exact ⟨(candidate_spec s).1.le, hxy.1, (candidate_spec s).2.2.1⟩
    · exact ⟨(candidate_spec t).1.le, hxy.1, (candidate_spec t).2.2.1⟩
    · exact ⟨hby.le, hxy.1, hxb.2⟩
    · exact ⟨le_rfl, hxy.1, hxy.2⟩
  rintro ⟨i,j⟩ hij
  obtain ⟨hi, rfl⟩ := (mem_columnFour i j).1 hij
  exact (baseDiagram L.val x y).up_left_mem (by omega) le_rfl allow

/-- The column shuffle sends s,t,b,y,x to x,s,t,b,y. This formula specifies
the image of every rank, including those outside the block. -/
theorem columnFour_rank {x y : P} (L : Bases x y) (fits : columnFour ≤ baseDiagram L.val x y) (d : P) :
    rankOf (shuffle L.2 fits) d =
      if rankOf L.val d = rankOf L.val x then rankOf L.val x - 4
      else if rankOf L.val d ≤ rankOf L.val y ∧ rankOf L.val y < rankOf L.val d + 4
        then rankOf L.val d + 1 else rankOf L.val d := by
  have row (i : ℕ) : columnFour.rowLen i = if i < 4 then 1 else 0 := by
    apply eq_of_forall_lt_iff
    intro j
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_columnFour]
    split <;> omega
  have col (j : ℕ) : columnFour.colLen j = if j = 0 then 4 else 0 := by
    apply eq_of_forall_lt_iff
    intro i
    rw [← YoungDiagram.mem_iff_lt_colLen, mem_columnFour]
    split <;> omega
  have base : rankOf L.val x = rankOf L.val y + 1 := L.2
  simp only [rank_shuffle, shuffleRank, row, col]
  split_ifs <;> omega

theorem double_image {x b c y : P} (hxy : IsIncomp x y) (hxb : IsIncomp x b)
    (hby : b < y) (hxc : x < c) (L : Bases x y)
    (occ : ∃ t s : ↥(candidates x b y), double b t.val s.val L) :
    let K := shuffle L.2 (double_fits hxy hxb hby L occ)
    stableSort K x y = L.val ∧ CrossingLongGap x b c K := by
  have fits := double_fits hxy hxb hby L occ
  refine ⟨(shuffle_data L.2 fits).sort_eq, ?_⟩
  obtain ⟨t, s, ht, hs⟩ := occ
  have rt := ht.1
  have rb := ht.2
  have rc := rankOf_strictMono L.val hxc
  have base : rankOf L.val x = rankOf L.val y + 1 := L.2
  change CrossingLongGap x b c (shuffle L.2 fits)
  simp only [CrossingLongGap, columnFour_rank L fits]
  split_ifs <;> omega

theorem double_weight_le {x b c y : P} (hxy : IsIncomp x y) (hxb : IsIncomp x b)
    (hby : b < y) (hxc : x < c) :
    weight (fun L : Bases x y => mark (∃ t s : ↥(candidates x b y), double b t.val s.val L)) ≤
      probEvent P (CrossingLongGap x b c) := by
  let E (L : Bases x y) := ∃ t s : ↥(candidates x b y), double b t.val s.val L
  let move (L : {L : Bases x y // E L}) :=
    shuffle L.val.2 (double_fits hxy hxb hby L.val L.property)
  have im (L : {L : Bases x y // E L}) :
      stableSort (move L) x y = L.val.val ∧ CrossingLongGap x b c (move L) :=
    double_image hxy hxb hby hxc L.val L.property
  let f (L : {L : Bases x y // E L}) : {K : LinearExt P // CrossingLongGap x b c K} :=
    ⟨move L, (im L).2⟩
  apply weight_injection E _ f
  intro L M e
  have eq : move L = move M := congrArg Subtype.val e
  exact Subtype.ext (Subtype.ext (((im L).1.symm.trans
    (congrArg (fun K => stableSort K x y) eq)).trans (im M).1))

theorem off_diagonal {x b c y : P} (facts : ClassicalOrderPolytopeFacts)
    (hxy : IsIncomp x y) (hxb : IsIncomp x b) (hbc : IsIncomp b c) (hby : b < y) (hxc : x < c) :
    pair_beta P x y * ((total hxy hby) ^ 2 - ∑ t, (pi hxy hby t) ^ 2) ≤ crossingZ x b c := by
  let A := ↥(candidates x b y)
  let p : A → ℝ := pi hxy hby
  let β := pair_beta P x y
  let E (t s : A) (L : Bases x y) := double b t.val s.val L
  have bound (t s : A) :
      β * (p t * p s - (if s = t then (p t)^2 else 0)) ≤
        weight (fun L : Bases x y => mark (E t s L)) := by
    by_cases hs : s = t
    · subst s
      have h₀ : 0 ≤ weight (fun L : Bases x y => mark (E t t L)) :=
        div_nonneg (sum_nonneg (fun L _ => mark_nonneg (E t t L))) (Nat.cast_nonneg _)
      simpa [sq] using h₀
    · simpa [hs] using product_le_double facts hxy hby t s (Ne.symm hs)
  have lhs : (∑ t, ∑ s, β * (p t * p s - (if s = t then (p t)^2 else 0))) =
      β * ((total hxy hby)^2 - ∑ t, (p t)^2) := by
    have hdiag : (∑ t : A, ∑ s : A, if s = t then (p t) ^ 2 else 0) = ∑ t : A, (p t) ^ 2 :=
      sum_congr rfl fun t _ => by
        rw [Finset.sum_ite_eq' univ t (fun _ => (p t) ^ 2)]
        simp
    change _ = β * ((∑ t, p t)^2 - ∑ t, (p t)^2)
    rw [← hdiag]
    simp [← mul_sum, sum_sub_distrib, ← sum_mul, sq]
  have collect (L : Bases x y) :
      (∑ t, ∑ s, mark (E t s L)) = mark (∃ t s, E t s L) := by
    have inner (t : A) : (∑ s, mark (E t s L)) = mark (∃ s, E t s L) := by
      apply unique_marks
      intro s s' hs hs'
      have e := hs.2
      have e' := hs'.2
      exact Subtype.ext (rankOf_injective L.val (by omega))
    simp only [inner]
    apply unique_marks
    rintro t t' ⟨s, hs⟩ ⟨s', hs'⟩
    exact single_unique L hs.1 hs'.1
  have rhs : (∑ t, ∑ s, weight (fun L : Bases x y => mark (E t s L))) =
      weight (fun L : Bases x y => mark (∃ t s, E t s L)) := by
    calc
      _ = weight (fun L : Bases x y => ∑ t, ∑ s, mark (E t s L)) := by simp only [weight_sum]
      _ = _ := congrArg weight (funext collect)
  have h := sum_le_sum (s := univ) (fun t _ => sum_le_sum (s := univ) (fun s _ => bound t s))
  rw [lhs, rhs] at h
  exact (h.trans (double_weight_le hxy hxb hby hxc)).trans (longGap_le_surplus hxc hxb hbc)

def low {x y : P} (L : Bases x y) : Prop := (clippedDiagram L).height < 3

def missing {x y : P} (b : P) (L : Bases x y) : Prop := rankOf L.val y ≠ rankOf L.val b + 1

theorem missing_weight {x b y : P} (hxy : IsIncomp x y) (hxb : IsIncomp x b) (hb : b < y) :
    weight (fun L : Bases x y => mark (missing b L)) ≤ crossingXi x b y := by
  let e : Bases x y ≃ {K : LinearExt P // rankOf K y = rankOf K x + 1} := swapAdj hxy.symm
  have image (L : Bases x y) (hL : missing b L) : CrossingException x b y (e L).val := by
    have base : rankOf L.val x = rankOf L.val y + 1 := L.2
    have rb := rankOf_strictMono L.val hb
    change rankOf L.val y ≠ rankOf L.val b + 1 at hL
    change CrossingException x b y (L.val.swapAt hxy.symm L.2)
    have r1 : rankOf (L.val.swapAt hxy.symm L.2) b = rankOf L.val b := by
      change rankOf L.val (Equiv.swap y x b) = rankOf L.val b
      rw [Equiv.swap_apply_of_ne_of_ne hb.ne hxb.ne.symm]
    have r2 : rankOf (L.val.swapAt hxy.symm L.2) x = rankOf L.val y := by
      change rankOf L.val (Equiv.swap y x x) = rankOf L.val y
      rw [Equiv.swap_apply_right]
    have r3 : rankOf (L.val.swapAt hxy.symm L.2) y = rankOf L.val x := by
      change rankOf L.val (Equiv.swap y x y) = rankOf L.val x
      rw [Equiv.swap_apply_left]
    unfold CrossingException
    rw [r1, r2, r3]
    omega
  let f (L : {L : Bases x y // missing b L}) : {K : LinearExt P // CrossingException x b y K} :=
    ⟨(e L.val).val, image L.val L.property⟩
  apply weight_injection _ _ f
  intro L M he
  exact Subtype.ext (e.injective (Subtype.ext (by simpa [f] using congrArg Subtype.val he)))

theorem cover {x b y : P} (hxy : IsIncomp x y) (hxb : IsIncomp x b) (hb : b < y) :
    pair_beta P x y ≤ weight (fun L : Bases x y => mark (low L)) + crossingXi x b y +
      pair_beta P x y * total hxy hb := by
  let A := ↥(candidates x b y)
  have point (L : Bases x y) :
      1 ≤ mark (low L) + mark (missing b L) + ∑ t : A, mark (single b t.val L) := by
    rw [unique_marks (fun t : A => single b t.val L) (fun _ _ => single_unique L)]
    by_cases hl : low L
    · rw [show mark (low L) = 1 by simp [mark, hl]]
      linarith only [mark_nonneg (missing b L), mark_nonneg (∃ t : A, single b t.val L)]
    by_cases hm : missing b L
    · rw [show mark (missing b L) = 1 by simp [mark, hm]]
      linarith only [mark_nonneg (low L), mark_nonneg (∃ t : A, single b t.val L)]
    have tall : 3 ≤ (clippedDiagram L).height := le_of_not_gt hl
    have adj : rankOf L.val y = rankOf L.val b + 1 := Classical.not_not.mp hm
    obtain ⟨t, w, hw, ht, hty, _, htx, _, _⟩ :=
      third_row_witness L ((YoungDiag4.clip_tall_iff _).1 tall)
    have ew : w = b := rankOf_injective L.val (by omega)
    subst w
    have htb : t ≠ b := fun e => by rw [e] at ht; omega
    have he : ∃ s : A, single b s.val L :=
      ⟨⟨t, mem_filter.mpr ⟨mem_univ _, hty, htb, htx⟩⟩, ht, adj⟩
    rw [show mark (∃ s : A, single b s.val L) = 1 by simp [mark, he]]
    linarith only [mark_nonneg (low L), mark_nonneg (missing b L)]
  have hh := weight_mono point
  simp only [weight_one hxy, weight_add, weight_sum, weight_single hxy hb, ← mul_sum] at hh
  exact hh.trans (add_le_add (add_le_add le_rfl (missing_weight hxy hxb hb)) le_rfl)

theorem low_loss {x y : P} (hxy : IsIncomp x y) :
    weight (fun L : Bases x y => mark (low L)) ≤ pair_beta P x y * L_star x y := by
  rw [← weight_loss hxy]
  apply weight_mono
  intro L
  by_cases h : low L
  · have hl : 1 ≤ baseLoss L := le_of_not_gt (fun small =>
      (show (clippedDiagram L).height < 3 from h).not_ge (baseLoss_witness L small).1)
    simpa [mark, h] using hl
  · simpa [mark, h] using baseLoss_nonneg L

theorem selected_loss {x b y : P} (hxy : IsIncomp x y) (hxb : IsIncomp x b) (hb : b < y)
    (t : ↥(candidates x b y)) :
    weight (fun L : Bases x y => mark (low L)) +
      weight (fun L : Bases x y => mark (single b t.val L) * baseLoss L) ≤ pair_beta P x y * L_star x y := by
  rw [← weight_loss hxy, ← weight_add]
  apply weight_mono
  intro L
  by_cases hs : single b t.val L
  · have cell := (third_row_of_block L hxy (candidate_spec t).1 hb (candidate_spec t).2.2
        hxb.symm hs.2 hs.1).1
    have hn : ¬ low L := not_lt.mpr ((YoungDiag4.clip_tall_iff _).2 cell)
    simp [mark, hs, hn]
  · by_cases hl : low L
    · simpa [mark, hs, hl] using short_base_loss L hl
    · simpa [mark, hs, hl] using baseLoss_nonneg L

/-- Sum a height count over the selected bases. The sorting map makes the images
of different bases disjoint, even when the counted shape is empty. -/
theorem count_in_fibers {x y : P} (G : Bases x y → Prop) (F : Bases x y → Finset (LinearExt P))
    (E : LinearExt P → Prop) [DecidablePred E] (k : ℝ)
    (sort : ∀ L K, K ∈ F L → stableSort K x y = L.val)
    (inside : ∀ L, G L → ∀ K ∈ F L, E K)
    (count : ∀ L, k * (1 - baseLoss L) ≤ ((F L).card : ℝ)) :
    k * weight (fun L => mark (G L) * (1 - baseLoss L)) ≤ probEvent P E := by
  let S := univ.filter G
  have dis : (S : Set (Bases x y)).PairwiseDisjoint F := by
    intro L _ M _ hne
    apply Finset.disjoint_left.mpr
    intro K hL hM
    exact hne (Subtype.ext ((sort L K hL).symm.trans (sort M K hM)))
  have sub : S.biUnion F ⊆ univ.filter E := by
    intro K hK
    obtain ⟨L, hL, h⟩ := mem_biUnion.mp hK
    exact mem_filter.mpr ⟨mem_univ _, inside L (mem_filter.mp hL).2 K h⟩
  have hc := card_le_card sub
  rw [card_biUnion dis] at hc
  have hr : (∑ L ∈ S, ((F L).card : ℝ)) ≤ ((univ.filter E).card : ℝ) := by exact_mod_cast hc
  have point (L : Bases x y) : k * (mark (G L) * (1 - baseLoss L)) ≤
      (if G L then ((F L).card : ℝ) else 0) := by
    by_cases h : G L
    · simpa [mark, h] using count L
    · simp [mark, h]
  have hh := sum_le_sum (s := univ) (fun L _ => point L)
  rw [← sum_filter] at hh
  unfold weight probEvent
  rw [← mul_div_assoc, mul_sum]
  exact div_le_div_of_nonneg_right (hh.trans hr) (Nat.cast_nonneg _)

theorem height_comparisons {x b y : P} (hxy : IsIncomp x y) (hxb : IsIncomp x b) (hb : b < y)
    (t : ↥(candidates x b y)) :
    let m := weight (fun L : Bases x y => mark (single b t.val L) * (1 - baseLoss L))
    5 * m ≤ probLt P x t.val ∧ 9 * m ≤ probLt P t.val x := by
  have sort (L : Bases x y) (s : Finset (Shapes (baseDiagram L.val x y)))
      (K : LinearExt P) (hK : K ∈ s.map (shuffleEmbedding L)) : stableSort K x y = L.val := by
    obtain ⟨μ, _, rfl⟩ := mem_map.mp hK
    exact (shuffle_data L.2 μ.2).sort_eq
  have side (L : Bases x y) (h : single b t.val L) := (third_row_of_block L hxy
    (candidate_spec t).1 hb (candidate_spec t).2.2 hxb.symm h.2 h.1).2
  constructor
  · refine count_in_fibers (x := x) (y := y) (single b t.val) fiberTall
      (fun K => rankOf K x < rankOf K t.val) 5 (fun L => sort L _) ?_ (fun L => (fiber_counts L).1)
    intro L h K hk
    obtain ⟨μ, hm, rfl⟩ := mem_map.mp hk
    exact (side L h μ).2 (mem_filter.mp hm).2
  · refine count_in_fibers (x := x) (y := y) (single b t.val) fiberShort
      (fun K => rankOf K t.val < rankOf K x) 9 (fun L => sort L _) ?_ (fun L => (fiber_counts L).2)
    intro L h K hk
    obtain ⟨μ, hm, rfl⟩ := mem_map.mp hk
    have hs : μ.val.colLen 0 < 3 := (mem_filter.mp hm).2
    have hn := mt (side L h μ).1 hs.not_ge
    exact lt_of_le_of_ne (le_of_not_gt hn) ((rankOf_injective (shuffle L.2 μ.2)).ne (candidate_spec t).2.2.ne)

/-- Concentration of the single-letter endings, followed by the two height counts
in the fibers of the maximizing letter. -/
theorem found {x b c y : P} (facts : ClassicalOrderPolytopeFacts)
    (hxy : IsIncomp x y) (hxb : IsIncomp x b) (hbc : IsIncomp b c) (hb : b < y) (hc : x < c)
    (hS : 0 < total hxy hb) :
    let F := pair_beta P x y * (1 - L_star x y) - crossingXi x b y - crossingZ x b c / total hxy hb
    ∃ t : ↥(candidates x b y), 5 * F ≤ probLt P x t.val ∧ 9 * F ≤ probLt P t.val x := by
  let A := ↥(candidates x b y)
  let p : A → ℝ := pi hxy hb
  let S := total hxy hb
  let β := pair_beta P x y
  let Z := crossingZ x b c
  let ξ := crossingXi x b y
  have nonempty : (univ : Finset A).Nonempty := by
    by_contra hn
    have hem : (univ : Finset A) = ∅ := not_nonempty_iff_eq_empty.mp hn
    change 0 < ∑ t : A, p t at hS
    rw [hem, sum_empty] at hS
    exact hS.false
  obtain ⟨t, _, ht⟩ := exists_max_image (univ : Finset A) p nonempty
  have sq_bound : (∑ j, (p j)^2) ≤ p t * S := by
    change _ ≤ p t * ∑ j, p j
    rw [mul_sum]
    exact sum_le_sum (fun j hj => by
      simpa only [sq] using mul_le_mul_of_nonneg_right (ht j hj) (pi_nonneg hxy hb j))
  have off : β * (S^2 - ∑ j, (p j)^2) ≤ Z := off_diagonal facts hxy hxb hbc hb hc
  have conc : β * (S - p t) ≤ Z / S := by
    apply (le_div_iff₀ hS).2
    nlinarith only [off, mul_le_mul_of_nonneg_left sq_bound (pair_beta_pos hxy).le]
  let sel (L : Bases x y) := single b t.val L
  let m := weight (fun L : Bases x y => mark (sel L) * (1 - baseLoss L))
  let loss := weight (fun L : Bases x y => mark (sel L) * baseLoss L)
  let lowMass := weight (fun L : Bases x y => mark (low L))
  have mass : m = β * p t - loss := calc
    _ = weight (fun L : Bases x y => mark (sel L) - mark (sel L) * baseLoss L) := by
      apply congrArg weight
      funext L
      ring
    _ = _ := by rw [weight_sub, weight_single hxy hb t]
  have cover' : β ≤ lowMass + ξ + β * S := cover hxy hxb hb
  have loss' : lowMass + loss ≤ β * L_star x y := selected_loss hxy hxb hb t
  have lower : β * (1 - L_star x y) - ξ - Z / S ≤ m := by
    linarith only [mass, conc, cover', loss']
  obtain ⟨h₅, h₉⟩ := height_comparisons hxy hxb hb t
  change 5 * m ≤ _ at h₅
  change 9 * m ≤ _ at h₉
  refine ⟨t, ?_, ?_⟩ <;> linarith only [lower, h₅, h₉]

noncomputable def lossBudget (offset U : ℝ) : ℝ := offset + 21 * U - 3 / 2
noncomputable def uLow (offset mu U : ℝ) : ℝ := U - lossBudget offset U / (17 - mu)
noncomputable def ratioHigh (offset mu U : ℝ) : ℝ :=
  uLow offset mu U / (uLow offset mu U - lossBudget offset U)
noncomputable def wHigh (offset mu U : ℝ) : ℝ := lossBudget offset U / (5 - ratioHigh offset mu U)
noncomputable def betaLow (offset mu U : ℝ) : ℝ := uLow offset mu U - wHigh offset mu U
noncomputable def witnessMass (offset mu U cutoff : ℝ) : ℝ :=
  1 - (lossBudget offset U + cutoff - U) / betaLow offset mu U

/-- The estimates under the contrary span assumption. The cutoff on u is weak at
the lower endpoint, and the bounds on r, w, β and the candidate mass are strict. -/
structure Estimates (offset mu lam U cutoff u β L S : ℝ) : Prop where
  u_lower : uLow offset mu U ≤ u
  ratio_upper : u / β < ratioHigh offset mu U
  ratio_high_lt_four : ratioHigh offset mu U < 4
  w_upper : u - β < wHigh offset mu U
  beta_lower : betaLow offset mu U < β
  beta_low_pos : 0 < betaLow offset mu U
  loss_bound : witnessMass offset mu U cutoff < 1 - L
  mass_bound : witnessMass offset mu U cutoff < S
  mass_threshold : 2 * lam / (2 * lam + 1) ≤ witnessMass offset mu U cutoff
  threshold_pos : 0 < 2 * lam / (2 * lam + 1)

/-- The master inequality first bounds the unaccounted loss and then improves
the ratio and the base mass. Keeping the two sides of U separate preserves the
coefficient of the positive part in Type I. -/
theorem scalar_estimates {a : ℚ} {offset mu lam U cutoff u β L ξ Z S : ℝ}
    (chk : CheckCrossingStmt a offset mu lam U cutoff) (hlam : 0 < lam) (hUc : U < cutoff)
    (hβ : 0 < β) (hw : β ≤ u) (hL : 0 ≤ L) (hξ : 0 ≤ ξ) (hZ : 0 ≤ Z)
    (hr : u / β < 4) (hcross : 2 * (u - U) < u - β)
    (hcut : ξ + Z / (2 * lam) < cutoff - u)
    (hcover : β ≤ β * L + ξ + β * S)
    (master : β * L + (27 / 2 - u / β) * (u - β) + Z + 17 * (U - u) -
        mu * max (U - u) 0 ≤ lossBudget offset U) :
    Estimates offset mu lam U cutoff u β L S ∧
      2 * U - cutoff - lossBudget offset U < β * (1 - L) - ξ - Z / S := by
  let A := lossBudget offset U
  let l := uLow offset mu U
  let rh := ratioHigh offset mu U
  let wh := wHigh offset mu U
  let bm := betaLow offset mu U
  let sm := witnessMass offset mu U cutoff
  let r := u / β
  let w := u - β
  have apos : 0 < A := chk.budget_pos
  have hmu : mu < 15 := chk.2.2.2.1
  obtain ⟨hlA, hrh, hbm, hsm, hth⟩ := chk.witness_bounds
  change A < l at hlA
  change rh < 4 at hrh
  change 0 < bm at hbm
  change 2 * lam / (2 * lam + 1) ≤ sm at hsm
  change r < 4 at hr
  change 2 * (u - U) < w at hcross
  change β * L + (27 / 2 - r) * w + Z + 17 * (U - u) - mu * max (U - u) 0 ≤ A at master
  have w₀ : 0 ≤ w := sub_nonneg.mpr hw
  have bL := mul_nonneg hβ.le hL
  have w₁ := mul_nonneg (by linarith only [hr] : 0 ≤ 27 / 2 - r) w₀
  have w₂ := mul_nonneg (by linarith only [hr] : 0 ≤ 5 - r) w₀
  have den : 0 < 17 - mu := by linarith only [hmu]
  have hden : 0 < 2 * lam := by linarith only [hlam]
  have hsmall : ξ < cutoff - u := by linarith only [hcut, div_nonneg hZ hden.le]
  have below (h : u ≤ U) :
      β * L + (27 / 2 - r) * w + Z ≤ A - (17 - mu) * (U - u) := by
    rw [max_eq_left (sub_nonneg.mpr h)] at master
    linarith only [master]
  have common : l ≤ u ∧ β * L + (5 - r) * w + Z ≤ A ∧ β * L + ξ < A + cutoff - U := by
    by_cases hu : u ≤ U
    · have ε₀ := sub_nonneg.mpr hu
      have e := below hu
      have d : U - u ≤ A / (17 - mu) := (le_div_iff₀ den).2 (by linarith only [e, bL, w₁, hZ])
      refine ⟨?_, ?_, ?_⟩
      · change U - A / (17 - mu) ≤ u
        linarith only [d]
      · linarith only [e, w₀, mul_nonneg den.le ε₀]
      · linarith only [e, hsmall, hZ, w₁,
          mul_nonneg (by linarith only [hmu] : 0 ≤ 16 - mu) ε₀]
    · have hu' := lt_of_not_ge hu
      have m := master
      rw [max_eq_right (by linarith only [hu'] : U - u ≤ 0), mul_zero, sub_zero] at m
      have small : β * L + (5 - r) * w + Z < A := by linarith only [m, hcross]
      refine ⟨?_, small.le, ?_⟩
      · change U - A / (17 - mu) ≤ u
        linarith only [hu', div_pos apos den]
      · linarith only [small, w₂, hZ, hsmall, hu']
  obtain ⟨hu, hc, hξL⟩ := common
  have wA : w < A := by
    by_cases e : w = 0
    · simpa only [e] using apos
    · have wp : 0 < w := lt_of_le_of_ne w₀ (Ne.symm e)
      linarith only [hc, bL, hZ, mul_pos (sub_pos.mpr hr) wp]
  have lpos : 0 < l := apos.trans hlA
  have r_lt : r < rh := by
    apply (div_lt_div_iff₀ hβ (sub_pos.mpr hlA)).2
    have hprod := (mul_lt_mul_of_pos_left wA lpos).trans_le (mul_le_mul_of_nonneg_right hu apos.le)
    dsimp only [w] at hprod
    linarith only [hprod]
  have whden : 0 < 5 - rh := by linarith only [hrh]
  have w_lt : w < wh := by
    apply (lt_div_iff₀ whden).2
    by_cases e : w = 0
    · simpa only [e, zero_mul] using apos
    · have wp : 0 < w := lt_of_le_of_ne w₀ (Ne.symm e)
      linarith only [hc, bL, hZ, mul_pos (sub_pos.mpr r_lt) wp]
  have b_lt : bm < β := by
    change l - wh < β
    dsimp only [w] at w_lt
    linarith only [w_lt, hu]
  have numpos : 0 < A + cutoff - U := by linarith only [apos, hUc]
  have quot : (A + cutoff - U) / β < (A + cutoff - U) / bm :=
    (div_lt_div_iff₀ hβ hbm).2 (mul_lt_mul_of_pos_left b_lt numpos)
  have smallS : 1 - S < (A + cutoff - U) / β := (lt_div_iff₀ hβ).2 (by linarith only [hcover, hξL])
  have smallL : L < (A + cutoff - U) / β := (lt_div_iff₀ hβ).2 (by linarith only [hξ, hξL])
  have s_lt : sm < S := by
    change 1 - (A + cutoff - U) / bm < S
    linarith only [smallS, quot]
  have loss_lt : sm < 1 - L := by
    change 1 - (A + cutoff - U) / bm < 1 - L
    linarith only [smallL, quot]
  refine ⟨⟨hu, r_lt, hrh, w_lt, b_lt, hbm, loss_lt, s_lt, hsm, hth⟩, ?_⟩
  have s_pos := hth.trans (hsm.trans_lt s_lt)
  have hscaled := (div_lt_iff₀ (by linarith only [hden] : 0 < 2 * lam + 1)).1 (hsm.trans_lt s_lt)
  have coeff : 1 / S ≤ (2 * lam + 1) / (2 * lam) :=
    (div_le_div_iff₀ s_pos hden).2 (by linarith only [hscaled])
  have residual : Z / S ≤ Z + Z / (2 * lam) := calc
    Z / S = Z * (1 / S) := by ring
    _ ≤ Z * ((2 * lam + 1) / (2 * lam)) := mul_le_mul_of_nonneg_left coeff hZ
    _ = Z * (1 + 1 / (2 * lam)) := by rw [add_div, div_self hden.ne']
    _ = _ := by ring
  have quality : 2 * u - cutoff - (β * L + w + Z) < β * (1 - L) - ξ - Z / S := by
    dsimp only [w]
    linarith only [hcut, residual]
  refine lt_of_le_of_lt ?_ quality
  change 2 * U - cutoff - A ≤ _
  by_cases hu' : u ≤ U
  · have e := below hu'
    linarith only [e, mul_nonneg (by linarith only [hr] : 0 ≤ 27 / 2 - r - 1) w₀,
      mul_nonneg (by linarith only [hmu] : 0 ≤ 15 - mu) (sub_nonneg.mpr hu')]
  · have e := lt_of_not_ge hu'
    linarith only [hc, e, mul_nonneg (sub_nonneg.mpr hr.le) w₀]

/-- Failure of the claimed span implies a single letter whose two comparison
probabilities satisfy (5.5), with F strictly greater than the checked margin. -/
theorem witness_of_upper_span {a : ℚ} {x b c y : P} {incoming delta offset mu : ℝ}
    (facts : ClassicalOrderPolytopeFacts) (cert : NumericCertStmt a)
    (chk : CheckCrossingStmt a offset mu (lam_r a) (U_r a) (u0_r a))
    (H : CrossingWindow a x b c y incoming) (hδ : 0 ≤ delta)
    (B : CrossingBudget a x b c y incoming delta)
    (span : meanRank P y - meanRank P x ≤
      3 + offset + mu * max (U_r a - pair_p P x y) 0 + crossingD a x y - crossingZ x b c) :
    let S := total H.outer_incomp H.second_lt_fourth
    let F := pair_beta P x y * (1 - L_star x y) - crossingXi x b y - crossingZ x b c / S
    Estimates offset mu (lam_r a) (U_r a) (u0_r a) (pair_p P x y) (pair_beta P x y) (L_star x y) S ∧
    2 * U_r a - u0_r a - lossBudget offset (U_r a) < F ∧
    ∃ t : ↥(candidates x b y), 5 * F ≤ probLt P x t.val ∧ 9 * F ≤ probLt P t.val x := by
  let u := pair_p P x y
  let β := pair_beta P x y
  let r := u / β
  let L := L_star x y
  let S := total H.outer_incomp H.second_lt_fourth
  let ξ := crossingXi x b y
  let Z := crossingZ x b c
  let U := U_r a
  obtain ⟨hu, _, huc, _, hd, hw, hcut⟩ := consequences cert H hδ B
  have hz : 0 ≤ Z := (probEvent_nonneg P _).trans
    (longGap_le_surplus H.first_lt_third H.first_incomp H.middle_incomp)
  have hβ : 0 < β := pair_beta_pos H.outer_incomp
  have hU : 0 < U := cert.cutoff_range.1
  have hmu : 0 ≤ mu := chk.2.2.1
  have cap : max (U - u) 0 ≤ U := max_le (by linarith only [hu]) hU.le
  have hs : meanRank P y - meanRank P x < 4 := by
    linarith only [span, hd, hz, mul_le_mul_of_nonneg_left cap hmu, chk.span_lt_four]
  have r4 : r < 4 := by
    change probLt P y x / probAdj P x y < 4
    rw [probAdj_symm H.outer_incomp]
    exact pivot_gap_ratio_lt_four facts H.outer_incomp (huc.trans cert.cutoff_range.2.2) hs
  have wpos : β ≤ u := (probAdj_symm H.outer_incomp).le.trans (probAdj_le_probLt P y x)
  have cover' := cover H.outer_incomp H.first_incomp H.second_lt_fourth
  have low' := low_loss H.outer_incomp
  have hcov : β ≤ β * L + ξ + β * S := by linarith only [cover', low']
  have fiber := fiber_span facts H.outer_incomp
  change 9/2 - 21*u + β*L + (31/2-r)*(u-β) ≤ meanRank P y - meanRank P x at fiber
  have master : β*L + (27/2-r)*(u-β) + Z + 17*(U-u) - mu*max (U-u) 0 ≤ lossBudget offset U := by
    unfold lossBudget
    linarith only [fiber, span, crossingD_eq a x y]
  obtain ⟨est, hf⟩ := scalar_estimates chk (lambda_pos cert) cert.cutoff_range.2.1 hβ wpos
    (L_star_nonneg x y) (probEvent_nonneg P _ : 0 ≤ ξ) hz r4 hw hcut hcov master
  exact ⟨est, hf, found facts H.outer_incomp H.first_incomp H.middle_incomp H.second_lt_fourth
    H.first_lt_third (est.threshold_pos.trans (est.mass_threshold.trans_lt est.mass_bound))⟩

end Crossing

/-- Theorem 5.1, both the short-triple budget and the strict outside span.
All quantities are local, so this theorem also applies to the reflected quadruple
in the order dual. -/
theorem crossing_theorem {a : ℚ} {x b c y : P} {incoming delta offset mu : ℝ}
    (facts : ClassicalOrderPolytopeFacts) (cert : NumericCertStmt a)
    (minority : ∀ v w : P, min (probLt P v w) (probLt P w v) ≤ (a : ℝ))
    (check : CheckCrossingStmt a offset mu (lam_r a) (U_r a) (u0_r a))
    (H : CrossingWindow a x b c y incoming) (hδ : 0 ≤ delta)
    (hdrop : crossingDrop x b c y incoming < -delta) :
    CrossingBudget a x b c y incoming delta ∧
    3 + offset + mu * max (U_r a - pair_p P x y) 0 + crossingD a x y - crossingZ x b c <
      meanRank P y - meanRank P x := by
  have B := crossing_budget facts cert H hdrop
  refine ⟨B, lt_of_not_ge (fun hs => ?_)⟩
  obtain ⟨_, hf, t, h₅, h₉⟩ := Crossing.witness_of_upper_span facts cert check H hδ B hs
  let m := 2 * U_r a - u0_r a - Crossing.lossBudget offset (U_r a)
  let F := pair_beta P x y * (1 - L_star x y) - crossingXi x b y -
    crossingZ x b c / Crossing.total H.outer_incomp H.second_lt_fourth
  change m < F at hf
  change 5 * F ≤ _ at h₅
  change 9 * F ≤ _ at h₉
  have hm : (a : ℝ) < 5 * m := check.margin
  have ha : (2 : ℝ) / 7 < (a : ℝ) := by
    have hq : ((2 / 7 : ℚ) : ℝ) < (a : ℝ) := Rat.cast_lt.mpr cert.parameter.1
    simpa using hq
  exact (minority x t.val).not_gt (lt_min (by linarith) (by linarith))

/-- Type I, used with the first displacement alternative. -/
theorem crossing_typeI {a : ℚ} {x b c y : P} {incoming delta : ℝ}
    (facts : ClassicalOrderPolytopeFacts) (cert : NumericCertStmt a)
    (minority : ∀ v w : P, min (probLt P v w) (probLt P w v) ≤ (a : ℝ))
    (H : CrossingWindow a x b c y incoming) (hδ : 0 ≤ delta)
    (hdrop : crossingDrop x b c y incoming < -delta) :
    CrossingBudget a x b c y incoming delta ∧
    3 + k_r a + lam_r a * max (U_r a - pair_p P x y) 0 + crossingD a x y - crossingZ x b c <
      meanRank P y - meanRank P x :=
  crossing_theorem facts cert minority cert.crossingI H hδ hdrop

/-- Type II, used with the second displacement alternative. -/
theorem crossing_typeII {a : ℚ} {x b c y : P} {incoming delta : ℝ}
    (facts : ClassicalOrderPolytopeFacts) (cert : NumericCertStmt a)
    (minority : ∀ v w : P, min (probLt P v w) (probLt P w v) ≤ (a : ℝ))
    (H : CrossingWindow a x b c y incoming) (hδ : 0 ≤ delta)
    (hdrop : crossingDrop x b c y incoming < -delta) :
    CrossingBudget a x b c y incoming delta ∧
    3 + dmax_r a + crossingD a x y - crossingZ x b c < meanRank P y - meanRank P x := by
  simpa only [zero_mul, add_zero] using crossing_theorem facts cert minority cert.crossingII H hδ hdrop

end PosetBalance
