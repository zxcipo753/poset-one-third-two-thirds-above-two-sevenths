module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.Sum.Order
public import Mathlib.Order.SuccPred.Basic
public import Mathlib.Tactic

@[expose] public section

namespace PosetBalance

open scoped BigOperators

structure LinearExt (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] where
  toEquiv : Fin (Fintype.card P) ≃ P
  mono : ∀ a b : P, a ≤ b → toEquiv.symm a ≤ toEquiv.symm b

namespace LinearExt

variable (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]

@[ext]
theorem ext {L₁ L₂ : LinearExt P} (h : L₁.toEquiv = L₂.toEquiv) : L₁ = L₂ := by
  cases L₁; cases L₂; cases h; rfl

instance decidableEq : DecidableEq (LinearExt P) := fun L₁ L₂ =>
  decidable_of_iff (L₁.toEquiv = L₂.toEquiv) ⟨ext P, fun h => by rw [h]⟩

/-- Filtering permutations requires a decision procedure for the order relation. -/
instance fintypeOfDecidableLE [DecidableLE P] : Fintype (LinearExt P) :=
  Fintype.ofEquiv
    {e : Fin (Fintype.card P) ≃ P // ∀ a b : P, a ≤ b → e.symm a ≤ e.symm b}
    { toFun := fun e => ⟨e.val, e.property⟩
      invFun := fun L => ⟨L.toEquiv, L.mono⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The unrestricted textbook signature also includes orders given by arbitrary propositions. -/
noncomputable instance (priority := low) fintype : Fintype (LinearExt P) :=
  letI : DecidableLE P := fun _ _ => Classical.propDecidable _
  fintypeOfDecidableLE P

end LinearExt

section Extensions

variable {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]

def rankOf (L : LinearExt P) (x : P) : ℕ := (L.toEquiv.symm x : ℕ)

variable (P)

noncomputable def extCount : ℕ := Fintype.card (LinearExt P)

theorem extCount_eq_card_of_decidableLE [DecidableLE P] :
    extCount P = @Fintype.card (LinearExt P) (LinearExt.fintypeOfDecidableLE P) :=
  congrArg (fun ft : Fintype (LinearExt P) => @Fintype.card (LinearExt P) ft)
    (Subsingleton.elim (LinearExt.fintype P) (LinearExt.fintypeOfDecidableLE P))

noncomputable def probEvent (E : LinearExt P → Prop) [DecidablePred E] : ℝ :=
  ((Finset.univ.filter E).card : ℝ) / (extCount P : ℝ)

noncomputable def probLt (x y : P) : ℝ := probEvent P (fun L => rankOf L x < rankOf L y)

noncomputable def probAdj (x y : P) : ℝ :=
  probEvent P (fun L => rankOf L y = rankOf L x + 1)

noncomputable def probGap (x y : P) (m : ℤ) : ℝ :=
  probEvent P (fun L => (rankOf L y : ℤ) - (rankOf L x : ℤ) = m)

noncomputable def meanRank (x : P) : ℝ :=
  (∑ L : LinearExt P, (rankOf L x : ℝ)) / (extCount P : ℝ)

noncomputable def extCountSet (S : Finset P) : ℕ := extCount {x : P // x ∈ S}

noncomputable def lastProb (I : Finset P) (t : P) (ht : t ∈ I) : ℝ :=
  probEvent {x : P // x ∈ I} (fun L => rankOf L ⟨t, ht⟩ = I.card - 1)

end Extensions

def IsIncomp {P : Type} [PartialOrder P] (x y : P) : Prop := ¬ x ≤ y ∧ ¬ y ≤ x

def IsNotTotalOrder (P : Type) [PartialOrder P] : Prop := ∃ x y : P, IsIncomp x y

def IsIdeal {P : Type} [PartialOrder P] (I : Finset P) : Prop :=
  ∀ ⦃x y : P⦄, y ∈ I → x ≤ y → x ∈ I

def BalanceBoundStmt (a : ℚ) : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P], IsNotTotalOrder P →
    ∃ x y : P, (a : ℝ) < min (probLt P x y) (probLt P y x)

/-- The four external order-polytope and rank-gap inputs used by the paper. -/
structure ClassicalOrderPolytopeFacts : Prop where
  ideal_endpoints :
    ∀ (R : Type) [PartialOrder R] [Fintype R] [DecidableEq R] [Nonempty R]
      (I : Finset R), IsIdeal I →
      (I.card : ℝ) / (Fintype.card R : ℝ) ≤
        probEvent R (fun L => L.toEquiv ⟨0, Fintype.card_pos⟩ ∈ I) ∧
      probEvent R (fun L => L.toEquiv
        ⟨Fintype.card R - 1, Nat.sub_lt Fintype.card_pos (by decide)⟩ ∈ I) ≤
        (I.card : ℝ) / (Fintype.card R : ℝ)
  ideal_last_mono :
    ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (I I' : Finset P),
      IsIdeal I → IsIdeal I' → ∀ (hsub : I ⊆ I') (t : P) (ht : t ∈ I),
        (I'.card : ℝ) * lastProb P I' t (hsub ht) ≤ (I.card : ℝ) * lastProb P I t ht
  kahn_saks_log_concave :
    ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (x y : P),
      IsIncomp x y → ∀ m : ℕ, 2 ≤ m →
        probGap P x y ((m - 1 : ℕ) : ℤ) * probGap P x y ((m + 1 : ℕ) : ℤ) ≤
          (probGap P x y (m : ℤ)) ^ 2
  order_polytope_gap_bound :
    ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (x y : P),
      IsIncomp x y →
      let u := probLt P y x
      let β := probAdj P y x
      0 < u → u < 1 / 9 → 0 < β →
        (((Fintype.card P : ℝ) + 1) / (Fintype.card P : ℝ)) * (u / β) *
          (Real.log (1 / u) - 1) ≤ meanRank P y - meanRank P x

structure YoungDiag4 where
  r0 : Fin 5
  r1 : Fin 5
  r2 : Fin 5
  r3 : Fin 5
  h01 : r1 ≤ r0
  h12 : r2 ≤ r1
  h23 : r3 ≤ r2
  deriving DecidableEq

namespace YoungDiag4

abbrev Rows := Fin 5 × Fin 5 × Fin 5 × Fin 5

instance : Fintype YoungDiag4 :=
  Fintype.ofEquiv
    {r : Rows // r.2.1 ≤ r.1 ∧ r.2.2.1 ≤ r.2.1 ∧ r.2.2.2 ≤ r.2.2.1}
    { toFun := fun ⟨r, h⟩ => ⟨r.1, r.2.1, r.2.2.1, r.2.2.2, h.1, h.2.1, h.2.2⟩
      invFun := fun d => ⟨(d.r0, d.r1, d.r2, d.r3), d.h01, d.h12, d.h23⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def height (d : YoungDiag4) : ℕ :=
  [d.r0, d.r1, d.r2, d.r3].countP (fun r => decide (0 < r))

def width (d : YoungDiag4) : ℕ := d.r0.val

def subdiags (d : YoungDiag4) : Finset YoungDiag4 :=
  Finset.univ.filter (fun b => b.r0 ≤ d.r0 ∧ b.r1 ≤ d.r1 ∧ b.r2 ≤ d.r2 ∧ b.r3 ≤ d.r3)

def twoLoss (d : YoungDiag4) : ℤ :=
  31 - ∑ b ∈ d.subdiags.filter (fun b => 0 < b.width),
    (11 - 2 * (b.height : ℤ) - 2 * (b.width : ℤ))

def tallCount (d : YoungDiag4) : ℕ := (d.subdiags.filter (fun b => 3 ≤ b.height)).card

def shortCount (d : YoungDiag4) : ℕ := d.subdiags.card - d.tallCount

def staircase : YoungDiag4 := ⟨3, 2, 1, 0, by decide, by decide, by decide⟩

end YoungDiag4

export YoungDiag4 (height width subdiags twoLoss tallCount shortCount staircase)

def Diagrams70Stmt : Prop :=
  Fintype.card YoungDiag4 = 70 ∧
  (∀ d : YoungDiag4, 0 ≤ d.twoLoss ∧ (d.height < 3 → 2 ≤ d.twoLoss) ∧
    5 * (2 - d.twoLoss) ≤ 2 * (d.tallCount : ℤ) ∧
    9 * (2 - d.twoLoss) ≤ 2 * (d.shortCount : ℤ)) ∧
  (YoungDiag4.staircase.twoLoss, YoungDiag4.staircase.tallCount,
    YoungDiag4.staircase.shortCount) = (0, 5, 9)

def ExpBoundsStmt : Prop := Real.exp 1 < (11 : ℝ) / 4 ∧ Real.exp 2 < (9 : ℝ)

noncomputable def lam_r (a : ℚ) : ℝ := (a : ℝ) / (1 - 2 * (a : ℝ))
noncomputable def T_r (a : ℚ) : ℝ := (a : ℝ) * lam_r a
noncomputable def K_r (a : ℚ) : ℝ := 3 * (a : ℝ) - 1 + T_r a
noncomputable def U_r (a : ℚ) : ℝ := (4 * (a : ℝ) - 1) / 2
noncomputable def star_r (a : ℚ) : ℝ := U_r a / (a : ℝ)
noncomputable def k_r (a : ℚ) : ℝ := K_r a - T_r a * star_r a
noncomputable def u0_r (a : ℚ) : ℝ := K_r a / lam_r a
noncomputable def forwardBudget (a : ℚ) : ℝ := K_r a + 21 * U_r a - 3 / 2
noncomputable def dmax_r (a : ℚ) : ℝ := 4 * forwardBudget a / 21
noncomputable def rebate_r (a : ℚ) (s : ℝ) : ℝ := T_r a * min s (star_r a)
noncomputable def neg_r (a : ℚ) (s : ℝ) : ℝ := (a : ℝ) * s ^ 2 / (1 - s)
noncomputable def cap_r (a : ℚ) (s : ℝ) : ℝ :=
  max (2 + 2 * K_r a - rebate_r a s) (2 + K_r a + dmax_r a)

noncomputable def F_real (a : ℚ) (s : ℝ) : ℝ :=
  (∑ m ∈ Finset.Icc 2 21, max 0 (max (1 - (a : ℝ) * (2 - s) ^ (m : ℕ))
    (1 / 2 - (a : ℝ) * (2 - s) ^ (m - 2) * (3 / 2 - s)))) - neg_r a s

/-- The five rows of (4.11), with separate lower and upper arguments for cell enclosures. -/
noncomputable def linearRows (a rLo rHi maxLo minHi conc : ℝ) : ℝ :=
  max (6 - 41 * a / 3 + 5 * rLo / 6)
  (max (6 - 38 * a / 3 - 2 * rHi / 3)
  (max (6 - 40 * a / 3 + 2 * a * maxLo / 3)
  (max (6 - 12 * a - 6 * a * minHi)
       (6 - 14 * a + (6 * rLo + conc) / 5))))

noncomputable def linearC (a : ℚ) (s₁ s₂ : ℝ) : ℝ :=
  let r := (a : ℝ) * (s₁ + s₂)
  linearRows a r r (max s₁ s₂) (min s₁ s₂)
    ((a : ℝ) * (s₁ * (1 - s₁) + s₂ * (1 - s₂)))

def CheckCrossingStmt (a : ℚ) (offset mu lam center cutoff : ℝ) : Prop :=
  let budget := offset + 21 * center - 3 / 2
  let uLow := center - budget / (17 - mu)
  let ratioHigh := uLow / (uLow - budget)
  let wHigh := budget / (5 - ratioHigh)
  let betaLow := uLow - wHigh
  let witnessMass := 1 - (budget + cutoff - center) / betaLow
  3 + offset + mu * center + 4 * center < 4 ∧ 0 < budget ∧ 0 ≤ mu ∧ mu < 15 ∧
    budget < uLow ∧ ratioHigh < 4 ∧ 0 < betaLow ∧
    2 * lam / (2 * lam + 1) ≤ witnessMass ∧ 0 < 2 * lam / (2 * lam + 1) ∧
    0 < 5 * (2 * center - cutoff - budget) - (a : ℝ)

structure ScalarCertStmt (a : ℚ) : Prop where
  parameter : 2 / 7 < a ∧ a < 1 / 3
  k_identity : k_r a = 7 * (a : ℝ) / 2 - 1
  cutoff_identity : u0_r a - U_r a = k_r a / lam_r a
  k_range : 0 < k_r a ∧ k_r a < K_r a ∧ K_r a < (a : ℝ)
  star_range : 0 < star_r a ∧ star_r a < 1
  cutoff_range : 0 < U_r a ∧ U_r a < u0_r a ∧ u0_r a < 1 / 9
  forward_budget_pos : 0 < forwardBudget a
  forward_span : 3 + K_r a + 2 * U_r a < 4
  rebate_one : rebate_r a 1 = K_r a - k_r a
  rebate_meeting : T_r a * star_r a = T_r a * (1 + 2 * star_r a) / 3 - neg_r a (1 / 3)
  rebate_endpoints : ∀ s t : ℝ, (s = 0 ∨ s = 1 / 3) → (t = 0 ∨ t = star_r a ∨ t = 1) →
    rebate_r a t ≤ T_r a * (s + t - s * t) - neg_r a s
  fork : cap_r a 0 < 3 - 3 * (a : ℝ)
  exp_margin : 0 < 1 - (11 / 4) * (a : ℝ)
  limit_slope : (4 : ℝ) ≤ (11 / 4) / (1 - 9 / 10)
  limit_tail : 1 ≤ (1 - (11 / 4) * (a : ℝ)) / (1 - 9 / 10) - 2 + 4 * (a : ℝ)
  limit_span : 1 ≤ 2 - 4 * (a : ℝ) + 1
  limit_cap : cap_r a (9 / 10) < 3 - 4 * (a : ℝ) + 1
  cutoff_levels : (3 : ℝ) / 50 ≤ 19 / 50 ∧ (19 : ℝ) / 50 ≤ 1
  large_pair : cap_r a 0 < 4 - 8 * (a : ℝ) + 3 / 50 + 19 / 50

def IntervalBounds (a : ℚ) (s : ℝ) : Prop :=
  3 / 50 ≤ F_real a s ∧ (3 / 5 ≤ s → 19 / 50 ≤ F_real a s) ∧
  (1 / 3 ≤ s → 1 ≤ 2 - 4 * (a : ℝ) + F_real a s) ∧
  cap_r a s < 3 - 4 * (a : ℝ) + F_real a s + (a : ℝ) * max (1 - s) (2 - 3 * s)

def CaseCBound (a : ℚ) (s₁ s₂ : ℝ) : Prop :=
  cap_r a s₁ < max (4 - 8 * (a : ℝ) + F_real a s₁ + F_real a s₂)
    (linearC a s₁ s₂ - neg_r a s₁ - neg_r a s₂)

structure NumericCertStmt (a : ℚ) : Prop extends ScalarCertStmt a where
  crossingI : CheckCrossingStmt a (k_r a) (lam_r a) (lam_r a) (U_r a) (u0_r a)
  crossingII : CheckCrossingStmt a (dmax_r a) 0 (lam_r a) (U_r a) (u0_r a)
  intervals : ∀ s : ℝ, 0 ≤ s ∧ s < 9 / 10 → IntervalBounds a s
  caseC : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ ≤ 3 / 5 ∧ 0 ≤ s₂ ∧ s₂ ≤ 3 / 5 → CaseCBound a s₁ s₂

def FinsetFKGStmt : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (w : Finset α → ℝ),
    (∀ A, 0 ≤ w A) →
    (∀ A B, w A * w B ≤ w (A ∪ B) * w (A ∩ B)) →
    ∀ f g : Finset α → ℝ, (∀ A B, A ⊆ B → f A ≤ f B) → (∀ A B, A ⊆ B → g A ≤ g B) →
    (∑ A, w A * f A) * (∑ A, w A * g A) ≤ (∑ A, w A) * (∑ A, w A * f A * g A)

def MainTheorem28581Stmt : Prop := ClassicalOrderPolytopeFacts → BalanceBoundStmt (28581 / 100000)
def MainTheorem1429Stmt : Prop := ClassicalOrderPolytopeFacts → BalanceBoundStmt (1429 / 5000)
def MainTheoremTwoSeventhsStmt : Prop := ClassicalOrderPolytopeFacts → BalanceBoundStmt (2 / 7)

end PosetBalance
