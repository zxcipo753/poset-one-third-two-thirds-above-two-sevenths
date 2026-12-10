module
public import PosetBalance.SpecGate
public import Mathlib.Combinatorics.SetFamily.FourFunctions

@[expose] public section

namespace PosetBalance

open scoped BigOperators

/-- Mathlib's four-functions theorem in the union/intersection order used for pivot ideals. -/
theorem finset_four_functions {α : Type} [Fintype α] [DecidableEq α]
    (p q u v : Finset α → ℝ) (hp : ∀ A, 0 ≤ p A) (hq : ∀ A, 0 ≤ q A)
    (hu : ∀ A, 0 ≤ u A) (hv : ∀ A, 0 ≤ v A)
    (h : ∀ A B, p A * q B ≤ u (A ∪ B) * v (A ∩ B)) :
    (∑ A, p A) * (∑ A, q A) ≤ (∑ A, u A) * (∑ A, v A) := by
  have hh := four_functions_theorem_univ p q v u hp hq hv hu (fun A B => by
    change p A * q B ≤ v (A ∩ B) * u (A ∪ B)
    rw [mul_comm (v _)]
    exact h A B)
  simpa only [mul_comm (∑ A, v A)] using hh

/-- Subtracting each observable's value at the bottom makes it nonnegative.
All three translation terms cancel in the unnormalized covariance. -/
theorem finset_fkg : FinsetFKGStmt := by
  intro α _ _ w hw hlog f g hf hg
  let c := f ∅
  let d := g ∅
  have posF (A : Finset α) : 0 ≤ f A - c := sub_nonneg.mpr (hf ∅ A (Finset.empty_subset A))
  have posG (A : Finset α) : 0 ≤ g A - d := sub_nonneg.mpr (hg ∅ A (Finset.empty_subset A))
  have h := _root_.fkg (fun A => f A - c) (fun A => g A - d) w hw posF posG
    (fun A B hAB => sub_le_sub_right (hf A B hAB) c)
    (fun A B hAB => sub_le_sub_right (hg A B hAB) d)
    (fun A B => by
      change w A * w B ≤ w (A ∩ B) * w (A ∪ B)
      rw [mul_comm (w (A ∩ B))]
      exact hlog A B)
  have shift (u : Finset α → ℝ) (b : ℝ) :
      (∑ A, w A * (u A - b)) = (∑ A, w A * u A) - (∑ A, w A) * b := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have shiftBoth :
      (∑ A, w A * ((f A - c) * (g A - d))) =
      (∑ A, w A * f A * g A) - (∑ A, w A * f A) * d -
        (∑ A, w A * g A) * c + (∑ A, w A) * c * d := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun A _ => by ring)
  rw [shift f c, shift g d, shiftBoth] at h
  linear_combination h

theorem finset_fkg_antitone {α : Type} [Fintype α] [DecidableEq α]
    (w f g : Finset α → ℝ) (hw : ∀ A, 0 ≤ w A)
    (hlog : ∀ A B, w A * w B ≤ w (A ∪ B) * w (A ∩ B))
    (hf : ∀ A B, A ⊆ B → f A ≤ f B) (hg : ∀ A B, A ⊆ B → g B ≤ g A) :
    (∑ A, w A) * (∑ A, w A * f A * g A) ≤ (∑ A, w A * f A) * (∑ A, w A * g A) := by
  have h := finset_fkg α w hw hlog f (fun A => -g A) hf
    (fun A B hAB => neg_le_neg (hg A B hAB))
  simpa only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using h

/-- Extension by zero of the restriction to a union- and intersection-closed family. -/
theorem finset_fkg_restrict {α : Type} [DecidableEq α] (S : Finset (Finset α))
    (hS : ∀ A ∈ S, ∀ B ∈ S, A ∪ B ∈ S ∧ A ∩ B ∈ S)
    (w : Finset α → ℝ) (hw : ∀ A, 0 ≤ w A)
    (hlog : ∀ A B, w A * w B ≤ w (A ∪ B) * w (A ∩ B)) :
    let v := fun A => if A ∈ S then w A else 0
    (∀ A, 0 ≤ v A) ∧ (∀ A B, v A * v B ≤ v (A ∪ B) * v (A ∩ B)) := by
  let v := fun A => if A ∈ S then w A else 0
  have hv (A : Finset α) : 0 ≤ v A := by
    by_cases ha : A ∈ S <;> simp [v, ha, hw]
  refine ⟨hv, ?_⟩
  intro A B
  change v A * v B ≤ v (A ∪ B) * v (A ∩ B)
  by_cases ha : A ∈ S
  · by_cases hb : B ∈ S
    · obtain ⟨hu, hi⟩ := hS A ha B hb
      simpa [v, ha, hb, hu, hi] using hlog A B
    · rw [show v B = 0 by simp [v, hb], mul_zero]
      exact mul_nonneg (hv _) (hv _)
  · rw [show v A = 0 by simp [v, ha], zero_mul]
    exact mul_nonneg (hv _) (hv _)

end PosetBalance
