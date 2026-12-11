module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

namespace PosetBalance

open scoped BigOperators Matrix
open Finset

section HyperbolicSignature

/-- A real symmetric `E × E` matrix `M` is *hyperbolic* (positive index ≤ 1) if for every `v`
with `vᵀ M v > 0`, `M` is negative semidefinite on the `M`-orthogonal complement `{z | vᵀ M z = 0}`. -/
def IsHyperbolic {E : ℕ} (M : Matrix (Fin E) (Fin E) ℝ) : Prop :=
  ∀ v : Fin E → ℝ, 0 < dotProduct v (M.mulVec v) →
    ∀ z : Fin E → ℝ, dotProduct v (M.mulVec z) = 0 → dotProduct z (M.mulVec z) ≤ 0

lemma isHermitian_of_isSymm {E : ℕ} {M : Matrix (Fin E) (Fin E) ℝ} (hM : M.IsSymm) :
    M.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hM

lemma dotProduct_mulVec_transpose {E : ℕ} (B : Matrix (Fin E) (Fin E) ℝ) (y w : Fin E → ℝ) :
    dotProduct (B.mulVec y) w = dotProduct y (Bᵀ.mulVec w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

lemma dotProduct_mulVec_comm {E : ℕ} {M : Matrix (Fin E) (Fin E) ℝ} (hM : M.IsSymm)
    (x y : Fin E → ℝ) : dotProduct x (M.mulVec y) = dotProduct y (M.mulVec x) := by
  rw [dotProduct_comm, dotProduct_mulVec_transpose, hM.eq]

lemma dotProduct_mulVec_add_left {E : ℕ} (M : Matrix (Fin E) (Fin E) ℝ) (x y z : Fin E → ℝ) :
    dotProduct (x + y) (M.mulVec z) = dotProduct x (M.mulVec z) + dotProduct y (M.mulVec z) :=
  add_dotProduct x y (M.mulVec z)

lemma dotProduct_mulVec_add_right {E : ℕ} (M : Matrix (Fin E) (Fin E) ℝ) (x y z : Fin E → ℝ) :
    dotProduct x (M.mulVec (y + z)) = dotProduct x (M.mulVec y) + dotProduct x (M.mulVec z) := by
  rw [Matrix.mulVec_add, dotProduct_add]

lemma dotProduct_mulVec_smul_left {E : ℕ} (M : Matrix (Fin E) (Fin E) ℝ) (c : ℝ) (x y : Fin E → ℝ) :
    dotProduct (c • x) (M.mulVec y) = c * dotProduct x (M.mulVec y) :=
  smul_dotProduct c x (M.mulVec y)

lemma dotProduct_mulVec_smul_right {E : ℕ} (M : Matrix (Fin E) (Fin E) ℝ) (c : ℝ) (x y : Fin E → ℝ) :
    dotProduct x (M.mulVec (c • y)) = c * dotProduct x (M.mulVec y) := by
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

lemma dotProduct_mulVec_sub_left {E : ℕ} (M : Matrix (Fin E) (Fin E) ℝ) (x y z : Fin E → ℝ) :
    dotProduct (x - y) (M.mulVec z) = dotProduct x (M.mulVec z) - dotProduct y (M.mulVec z) :=
  sub_dotProduct x y (M.mulVec z)

lemma dotProduct_mulVec_sub_right {E : ℕ} (M : Matrix (Fin E) (Fin E) ℝ) (x y z : Fin E → ℝ) :
    dotProduct x (M.mulVec (y - z)) = dotProduct x (M.mulVec y) - dotProduct x (M.mulVec z) := by
  rw [Matrix.mulVec_sub, dotProduct_sub]

/-- **Reverse Cauchy–Schwarz** for a real symmetric hyperbolic matrix:
if `tᵀ M t > 0`, then `(sᵀ M s)(tᵀ M t) ≤ (sᵀ M t)²`. -/
theorem hyperbolic_reverse_cs {E : ℕ} {M : Matrix (Fin E) (Fin E) ℝ}
    (hM : M.IsSymm) (hHyp : IsHyperbolic M) (s t : Fin E → ℝ)
    (ht : 0 < dotProduct t (M.mulVec t)) :
    dotProduct s (M.mulVec s) * dotProduct t (M.mulVec t) ≤
      (dotProduct s (M.mulVec t)) ^ 2 := by
  let α : ℝ := dotProduct s (M.mulVec t) / dotProduct t (M.mulVec t)
  let z : Fin E → ℝ := s - α • t
  have horth : dotProduct t (M.mulVec z) = 0 := by
    dsimp only [z, α]
    rw [dotProduct_mulVec_sub_right, dotProduct_mulVec_smul_right,
      dotProduct_mulVec_comm hM t s, div_mul_cancel₀ _ ht.ne', sub_self]
  have hz_le : dotProduct z (M.mulVec z) ≤ 0 := hHyp t ht z horth
  have hexp : dotProduct z (M.mulVec z) =
      dotProduct s (M.mulVec s) - (dotProduct s (M.mulVec t)) ^ 2 / dotProduct t (M.mulVec t) := by
    dsimp only [z, α]
    rw [dotProduct_mulVec_sub_left, dotProduct_mulVec_sub_right, dotProduct_mulVec_sub_right,
      dotProduct_mulVec_smul_left, dotProduct_mulVec_smul_right, dotProduct_mulVec_smul_left,
      dotProduct_mulVec_smul_right, dotProduct_mulVec_comm hM t s]
    have ht0 : dotProduct t (M.mulVec t) ≠ 0 := ht.ne'
    field_simp [ht0]
    ring
  rw [hexp] at hz_le
  have h1 : dotProduct s (M.mulVec s) ≤ (dotProduct s (M.mulVec t)) ^ 2 / dotProduct t (M.mulVec t) :=
    sub_nonpos.mp hz_le
  exact (le_div_iff₀ ht).mp h1

/-- **Unmixed hyperbolicity criterion**: if a real symmetric matrix `M` is negative semidefinite
on the kernel of a linear functional `L`, then `M` is hyperbolic. -/
theorem isHyperbolic_of_nonpos_on_ker {E : ℕ} {M : Matrix (Fin E) (Fin E) ℝ}
    (hM : M.IsSymm) (L : (Fin E → ℝ) →ₗ[ℝ] ℝ)
    (hneg : ∀ z : Fin E → ℝ, L z = 0 → dotProduct z (M.mulVec z) ≤ 0) :
    IsHyperbolic M := by
  intro v hv z horth
  by_contra hgt
  push Not at hgt
  have hLv : L v ≠ 0 := by
    intro h0
    linarith [hneg v h0]
  let c : ℝ := L z / L v
  let w : Fin E → ℝ := z - c • v
  have hLw : L w = 0 := by
    dsimp only [w, c]
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hLv, sub_self]
  have hw_le : dotProduct w (M.mulVec w) ≤ 0 := hneg w hLw
  have hw_eq : dotProduct w (M.mulVec w) =
      dotProduct z (M.mulVec z) + c ^ 2 * dotProduct v (M.mulVec v) := by
    dsimp only [w]
    rw [dotProduct_mulVec_sub_left, dotProduct_mulVec_sub_right, dotProduct_mulVec_sub_right,
      dotProduct_mulVec_smul_left, dotProduct_mulVec_smul_right, dotProduct_mulVec_smul_left,
      dotProduct_mulVec_smul_right, dotProduct_mulVec_comm hM z v, horth]
    ring
  have hpos : 0 < dotProduct z (M.mulVec z) + c ^ 2 * dotProduct v (M.mulVec v) := by
    nlinarith [sq_nonneg c]
  linarith

/-- **Kernel Lemma**: If `M(z, w) = ∑ e, v' e * H e (z, w)` with `v' e > 0`,
`(M z)_e = H e (v', z)`, and each nonzero symmetric `H e` is hyperbolic with `H e (v', v') > 0`,
then `ker M = ⋂ e, ker (H e)`. -/
theorem ker_eq_iInter_ker_of_hyperbolic_sum {E : ℕ}
    (M : Matrix (Fin E) (Fin E) ℝ)
    (H : Fin E → Matrix (Fin E) (Fin E) ℝ)
    (v' : Fin E → ℝ)
    (hv'_pos : ∀ e : Fin E, 0 < v' e)
    (hH_symm : ∀ e : Fin E, (H e).IsSymm)
    (hH_hyp : ∀ e : Fin E, IsHyperbolic (H e))
    (hH_pos : ∀ e : Fin E, H e ≠ 0 → 0 < dotProduct v' ((H e).mulVec v'))
    (hM_sum : ∀ z w : Fin E → ℝ,
      dotProduct z (M.mulVec w) = ∑ e : Fin E, v' e * dotProduct z ((H e).mulVec w))
    (hM_basis : ∀ (e : Fin E) (z : Fin E → ℝ),
      (M.mulVec z) e = dotProduct v' ((H e).mulVec z)) :
    ∀ z : Fin E → ℝ, M.mulVec z = 0 ↔ ∀ e : Fin E, (H e).mulVec z = 0 := by
  intro z
  constructor
  · intro hMz
    have horth : ∀ e : Fin E, dotProduct v' ((H e).mulVec z) = 0 := by
      intro e
      rw [← hM_basis e z, hMz, Pi.zero_apply]
    have hnonpos : ∀ e : Fin E, dotProduct z ((H e).mulVec z) ≤ 0 := by
      intro e
      by_cases h0 : H e = 0
      · simp [h0]
      · exact hH_hyp e v' (hH_pos e h0) z (horth e)
    have hsum0 : ∑ e : Fin E, v' e * dotProduct z ((H e).mulVec z) = 0 := by
      rw [← hM_sum z z, hMz, dotProduct_zero]
    have hterm_nonpos : ∀ e ∈ (Finset.univ : Finset (Fin E)),
        v' e * dotProduct z ((H e).mulVec z) ≤ 0 := fun e _ =>
      mul_nonpos_of_nonneg_of_nonpos (hv'_pos e).le (hnonpos e)
    have hdiag0 : ∀ e : Fin E, dotProduct z ((H e).mulVec z) = 0 := by
      intro e
      have hterm0 : v' e * dotProduct z ((H e).mulVec z) = 0 := by
        have hneg_sum : ∑ i : Fin E, -(v' i * dotProduct z ((H i).mulVec z)) = 0 := by
          rw [Finset.sum_neg_distrib, hsum0, neg_zero]
        have hneg_nn : ∀ i ∈ (Finset.univ : Finset (Fin E)),
            0 ≤ -(v' i * dotProduct z ((H i).mulVec z)) := fun i hi =>
          neg_nonneg.mpr (hterm_nonpos i hi)
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hneg_nn).mp hneg_sum e (Finset.mem_univ e)
        linarith
      exact (mul_eq_zero.mp hterm0).resolve_left (hv'_pos e).ne'
    intro e
    by_cases h0 : H e = 0
    · simp [h0]
    · have hvp : 0 < dotProduct v' ((H e).mulVec v') := hH_pos e h0
      funext i
      have hpair : ∀ x : Fin E → ℝ, dotProduct x ((H e).mulVec z) = 0 := by
        intro x
        let c : ℝ := dotProduct v' ((H e).mulVec x) / dotProduct v' ((H e).mulVec v')
        let w : Fin E → ℝ := x - c • v'
        have hw_orth : dotProduct v' ((H e).mulVec w) = 0 := by
          dsimp only [w, c]
          rw [dotProduct_mulVec_sub_right, dotProduct_mulVec_smul_right,
            div_mul_cancel₀ _ hvp.ne', sub_self]
        have hwz : dotProduct w ((H e).mulVec z) = 0 := by
          let b : ℝ := dotProduct w ((H e).mulVec z)
          let a : ℝ := dotProduct w ((H e).mulVec w)
          have hquad : ∀ t : ℝ, 2 * b * t + a * t ^ 2 ≤ 0 := by
            intro t
            have hzt_orth : dotProduct v' ((H e).mulVec (z + t • w)) = 0 := by
              rw [dotProduct_mulVec_add_right, dotProduct_mulVec_smul_right, horth e, hw_orth]
              ring
            have hle := hH_hyp e v' hvp (z + t • w) hzt_orth
            have hexp : dotProduct (z + t • w) ((H e).mulVec (z + t • w)) =
                2 * b * t + a * t ^ 2 := by
              dsimp only [a, b]
              rw [dotProduct_mulVec_add_left, dotProduct_mulVec_add_right,
                dotProduct_mulVec_add_right, dotProduct_mulVec_smul_left,
                dotProduct_mulVec_smul_right, dotProduct_mulVec_smul_left,
                dotProduct_mulVec_smul_right, hdiag0 e, dotProduct_mulVec_comm (hH_symm e) z w]
              ring
            linarith
          by_contra hb
          let t : ℝ := b / (|a| + 1)
          have hden : 0 < |a| + 1 := by linarith [abs_nonneg a]
          have hle := hquad t
          have hval : 2 * b * t + a * t ^ 2 =
              (b ^ 2 / (|a| + 1) ^ 2) * (2 * (|a| + 1) + a) := by
            dsimp only [t]; field_simp [hden.ne']
          have hpos1 : 0 < b ^ 2 / (|a| + 1) ^ 2 := div_pos (sq_pos_of_ne_zero hb) (sq_pos_of_pos hden)
          have hpos2 : 0 < 2 * (|a| + 1) + a := by linarith [neg_abs_le a]
          have hpos : 0 < 2 * b * t + a * t ^ 2 := by rw [hval]; exact mul_pos hpos1 hpos2
          linarith
        have hx_eq : x = w + c • v' := by dsimp only [w]; abel
        rw [hx_eq, dotProduct_mulVec_add_left, dotProduct_mulVec_smul_left, hwz, horth e,
          mul_zero, add_zero]
      have hi := hpair (Pi.single i 1)
      simpa [dotProduct_single] using hi
  · intro hHz
    funext i
    have hi : dotProduct (Pi.single i 1) (M.mulVec z) = 0 := by
      rw [hM_sum]
      apply Finset.sum_eq_zero
      intro e _
      rw [hHz e, dotProduct_zero, mul_zero]
    simpa [dotProduct_single] using hi

/-! ### Spectral characterization and continuity of inertia along constant-kernel paths -/

/-- Number of strictly positive eigenvalues of a real symmetric matrix. -/
noncomputable def posEigCount {E : ℕ} {A : Matrix (Fin E) (Fin E) ℝ} (hA : A.IsHermitian) : ℕ :=
  (Finset.univ.filter (fun i : Fin E => 0 < hA.eigenvalues i)).card

/-- Number of strictly negative eigenvalues of a real symmetric matrix. -/
noncomputable def negEigCount {E : ℕ} {A : Matrix (Fin E) (Fin E) ℝ} (hA : A.IsHermitian) : ℕ :=
  (Finset.univ.filter (fun i : Fin E => hA.eigenvalues i < 0)).card

/-- Orthogonal diagonalization formula in coordinates: with `U = eigenvectorUnitary hA`,
`xᵀ A x = ∑ i, λ_i * (Uᵀ x)_i²` and `xᵀ x = ∑ i, (Uᵀ x)_i²`. -/
private lemma real_spectral_quad {E : ℕ} {A : Matrix (Fin E) (Fin E) ℝ} (hA : A.IsHermitian)
    (x : Fin E → ℝ) :
    let U : Matrix (Fin E) (Fin E) ℝ := hA.eigenvectorUnitary
    let y : Fin E → ℝ := Uᵀ.mulVec x
    dotProduct x (A.mulVec x) = ∑ i : Fin E, hA.eigenvalues i * (y i) ^ 2 ∧
    dotProduct x x = ∑ i : Fin E, (y i) ^ 2 := by
  intro U y
  have hUstar : star (U : Matrix (Fin E) (Fin E) ℝ) = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUtU : Uᵀ * U = 1 := by
    rw [← hUstar]; exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    rw [← hUstar]; exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hdiag : Uᵀ * A * U = Matrix.diagonal hA.eigenvalues := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, U, Matrix.mul_assoc] using h
  have hx_eq : x = U.mulVec y := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
  constructor
  · calc
      dotProduct x (A.mulVec x) = dotProduct (U.mulVec y) (A.mulVec (U.mulVec y)) := by rw [← hx_eq]
      _ = dotProduct y (Uᵀ.mulVec (A.mulVec (U.mulVec y))) := dotProduct_mulVec_transpose U y _
      _ = dotProduct y ((Uᵀ * A * U).mulVec y) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct y ((Matrix.diagonal hA.eigenvalues).mulVec y) := by rw [hdiag]
      _ = ∑ i : Fin E, y i * (hA.eigenvalues i * y i) := by
        simp [dotProduct, Matrix.mulVec_diagonal]
      _ = ∑ i : Fin E, hA.eigenvalues i * (y i) ^ 2 :=
        Finset.sum_congr rfl (fun i _ => by ring)
  · calc
      dotProduct x x = dotProduct (U.mulVec y) (U.mulVec y) := by rw [← hx_eq]
      _ = dotProduct y (Uᵀ.mulVec (U.mulVec y)) := dotProduct_mulVec_transpose U y _
      _ = dotProduct y ((Uᵀ * U).mulVec y) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct y y := by rw [hUtU, Matrix.one_mulVec]
      _ = ∑ i : Fin E, (y i) ^ 2 := by
        simp only [dotProduct, sq]

private def eigSubspaceMap {E : ℕ} (U : Matrix (Fin E) (Fin E) ℝ) (S : Finset (Fin E)) :
    (S → ℝ) →ₗ[ℝ] (Fin E → ℝ) where
  toFun c := U.mulVec (fun i => if h : i ∈ S then c ⟨i, h⟩ else 0)
  map_add' c₁ c₂ := by
    rw [← Matrix.mulVec_add]
    congr 1; funext i
    by_cases h : i ∈ S <;> simp [h]
  map_smul' a c := by
    rw [← Matrix.mulVec_smul]
    congr 1; funext i
    by_cases h : i ∈ S <;> simp [h]

private lemma eigSubspaceMap_injective {E : ℕ} {U : Matrix (Fin E) (Fin E) ℝ}
    (hUtU : Uᵀ * U = 1) (S : Finset (Fin E)) :
    Function.Injective (eigSubspaceMap U S) := by
  intro c₁ c₂ heq
  have h1 := congrArg Uᵀ.mulVec heq
  dsimp only [eigSubspaceMap, LinearMap.coe_mk, AddHom.coe_mk] at h1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec, Matrix.one_mulVec] at h1
  funext ⟨i, hi⟩
  have h2 := congrFun h1 i
  simpa [hi] using h2

private lemma finrank_eigSubspace {E : ℕ} {A : Matrix (Fin E) (Fin E) ℝ} (hA : A.IsHermitian)
    (S : Finset (Fin E)) :
    Module.finrank ℝ (LinearMap.range (eigSubspaceMap (hA.eigenvectorUnitary : Matrix (Fin E) (Fin E) ℝ) S)) =
      S.card := by
  let U : Matrix (Fin E) (Fin E) ℝ := hA.eigenvectorUnitary
  have hUstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUtU : Uᵀ * U = 1 := by
    rw [← hUstar]; exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [LinearMap.finrank_range_of_inj (eigSubspaceMap_injective hUtU S),
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

private lemma eigSubspace_quad {E : ℕ} {A : Matrix (Fin E) (Fin E) ℝ} (hA : A.IsHermitian)
    (S : Finset (Fin E)) {x : Fin E → ℝ}
    (hx : x ∈ LinearMap.range (eigSubspaceMap (hA.eigenvectorUnitary : Matrix (Fin E) (Fin E) ℝ) S)) :
    let U : Matrix (Fin E) (Fin E) ℝ := hA.eigenvectorUnitary
    let y : Fin E → ℝ := Uᵀ.mulVec x
    (∀ i : Fin E, i ∉ S → y i = 0) ∧
    dotProduct x (A.mulVec x) = ∑ i ∈ S, hA.eigenvalues i * (y i) ^ 2 ∧
    dotProduct x x = ∑ i ∈ S, (y i) ^ 2 := by
  intro U y
  rcases hx with ⟨c, rfl⟩
  have hUstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUtU : Uᵀ * U = 1 := by
    rw [← hUstar]; exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hy_eq : y = fun i => if h : i ∈ S then c ⟨i, h⟩ else 0 := by
    dsimp only [y, eigSubspaceMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
  have hzero : ∀ i : Fin E, i ∉ S → y i = 0 := by
    intro i hi; rw [hy_eq]; simp [hi]
  have hspec := real_spectral_quad hA (eigSubspaceMap U S c)
  refine ⟨hzero, ?_, ?_⟩
  · rw [hspec.1]
    symm
    exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by rw [hzero i hi]; ring)
  · rw [hspec.2]
    symm
    exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by rw [hzero i hi]; ring)

private lemma dotProduct_self_pos_of_ne_zero {E : ℕ} {x : Fin E → ℝ} (hx : x ≠ 0) :
    0 < dotProduct x x := by
  have hex : ∃ i : Fin E, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  rcases hex with ⟨i, hi⟩
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin E)), 0 ≤ x j * x j := fun j _ => mul_self_nonneg (x j)
  have hle : x i * x i ≤ ∑ j : Fin E, x j * x j :=
    Finset.single_le_sum hnn (Finset.mem_univ i)
  have hpos : 0 < x i * x i := mul_self_pos.mpr hi
  exact lt_of_lt_of_le hpos hle

/-- **Spectral characterization of hyperbolicity**: a real symmetric matrix is hyperbolic
iff it has at most one strictly positive eigenvalue. -/
theorem isHyperbolic_iff_posEigCount_le_one {E : ℕ} {A : Matrix (Fin E) (Fin E) ℝ}
    (hA : A.IsHermitian) :
    IsHyperbolic A ↔ posEigCount hA ≤ 1 := by
  let U : Matrix (Fin E) (Fin E) ℝ := hA.eigenvectorUnitary
  have hUstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUtU : Uᵀ * U = 1 := by
    rw [← hUstar]; exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hdiag : Uᵀ * A * U = Matrix.diagonal hA.eigenvalues := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, U, Matrix.mul_assoc] using h
  have hAsymm : A.IsSymm := by
    have h := hA.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  constructor
  · intro hHyp
    by_contra hgt
    push Not at hgt
    rcases Finset.one_lt_card.mp hgt with ⟨i, hi, j, hj, hij⟩
    have hli : 0 < hA.eigenvalues i := (Finset.mem_filter.mp hi).2
    have hlj : 0 < hA.eigenvalues j := (Finset.mem_filter.mp hj).2
    let v : Fin E → ℝ := U.mulVec (Pi.single i 1)
    let z : Fin E → ℝ := U.mulVec (Pi.single j 1)
    have hquad_pair (a b : Fin E) :
        dotProduct (U.mulVec (Pi.single a 1)) (A.mulVec (U.mulVec (Pi.single b 1))) =
          if a = b then hA.eigenvalues a else 0 := by
      calc
        dotProduct (U.mulVec (Pi.single a 1)) (A.mulVec (U.mulVec (Pi.single b 1)))
            = dotProduct (Pi.single a 1) ((Uᵀ * A * U).mulVec (Pi.single b 1)) := by
              rw [dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
                Matrix.mul_assoc]
        _ = dotProduct (Pi.single a 1) ((Matrix.diagonal hA.eigenvalues).mulVec (Pi.single b 1)) := by
              rw [hdiag]
        _ = if a = b then hA.eigenvalues a else 0 := by
              simp only [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply, mul_ite, mul_zero,
                mul_one, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
              by_cases h : a = b
              · subst h; simp
              · simp [h, Ne.symm h]
    have hv : 0 < dotProduct v (A.mulVec v) := by
      dsimp only [v]; rw [hquad_pair i i]; simpa using hli
    have horth : dotProduct v (A.mulVec z) = 0 := by
      dsimp only [v, z]; rw [hquad_pair i j]; simp [hij]
    have hz : 0 < dotProduct z (A.mulVec z) := by
      dsimp only [z]; rw [hquad_pair j j]; simpa using hlj
    linarith [hHyp v hv z horth]
  · intro hle1 v hv z horth
    by_contra hgt
    push Not at hgt
    let f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin E → ℝ) :=
      { toFun := fun c => c 0 • v + c 1 • z
        map_add' := fun c₁ c₂ => by simp [add_smul]; abel
        map_smul' := fun a c => by simp [smul_add, mul_smul] }
    have hf_pos (c : Fin 2 → ℝ) (hc : c ≠ 0) : 0 < dotProduct (f c) (A.mulVec (f c)) := by
      have hexp : dotProduct (f c) (A.mulVec (f c)) =
          (c 0) ^ 2 * dotProduct v (A.mulVec v) + (c 1) ^ 2 * dotProduct z (A.mulVec z) := by
        dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
        rw [dotProduct_mulVec_add_left, dotProduct_mulVec_add_right, dotProduct_mulVec_add_right,
          dotProduct_mulVec_smul_left, dotProduct_mulVec_smul_right,
          dotProduct_mulVec_smul_left, dotProduct_mulVec_smul_right,
          dotProduct_mulVec_smul_left, dotProduct_mulVec_smul_right,
          dotProduct_mulVec_smul_left, dotProduct_mulVec_smul_right,
          dotProduct_mulVec_comm hAsymm z v, horth]
        ring
      rw [hexp]
      by_cases h0 : c 0 = 0
      · have h1 : c 1 ≠ 0 := by
          intro h1; apply hc; funext k; fin_cases k <;> assumption
        have hsq : 0 < (c 1) ^ 2 := sq_pos_of_ne_zero h1
        rw [h0]; nlinarith
      · have hsq : 0 < (c 0) ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (c 1)]
    have hf_inj : Function.Injective f := by
      intro c₁ c₂ heq
      by_contra hne
      have hsub : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
      have hpos := hf_pos (c₁ - c₂) hsub
      have hf0 : f (c₁ - c₂) = 0 := by rw [map_sub, heq, sub_self]
      rw [hf0, Matrix.mulVec_zero, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    have hfr_f : Module.finrank ℝ (LinearMap.range f) = 2 := by
      rw [LinearMap.finrank_range_of_inj hf_inj, Module.finrank_fin_fun]
    let Snonpos : Finset (Fin E) := Finset.univ.filter (fun i : Fin E => hA.eigenvalues i ≤ 0)
    have hScard : Snonpos.card + posEigCount hA = E := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin E)))
        (p := fun i : Fin E => 0 < hA.eigenvalues i)
      have heq : Finset.univ.filter (fun i : Fin E => ¬ 0 < hA.eigenvalues i) = Snonpos := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Snonpos]
      rw [heq, Finset.card_univ, Fintype.card_fin] at hsum
      dsimp only [posEigCount]; omega
    let N : Submodule ℝ (Fin E → ℝ) := LinearMap.range (eigSubspaceMap U Snonpos)
    have hfr_N : Module.finrank ℝ N = Snonpos.card := finrank_eigSubspace hA Snonpos
    have hsum_fr := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) N
    have hsup_le : Module.finrank ℝ ↥(LinearMap.range f ⊔ N) ≤ E := by
      calc
        Module.finrank ℝ ↥(LinearMap.range f ⊔ N) ≤ Module.finrank ℝ (Fin E → ℝ) :=
          Submodule.finrank_le _
        _ = E := Module.finrank_fin_fun ℝ
    have hinf_pos : 0 < Module.finrank ℝ ↥(LinearMap.range f ⊓ N) := by omega
    have hinf_ne : (LinearMap.range f ⊓ N) ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne with ⟨x, ⟨hx_f, hx_N⟩, hx_ne⟩
    rcases hx_f with ⟨c, rfl⟩
    have hc_ne : c ≠ 0 := by intro h0; apply hx_ne; rw [h0, map_zero]
    have hpos_x := hf_pos c hc_ne
    have hquad_N := (eigSubspace_quad hA Snonpos hx_N).2.1
    have hnonpos_x : dotProduct (f c) (A.mulVec (f c)) ≤ 0 := by
      rw [hquad_N]
      apply Finset.sum_nonpos
      intro i hi
      have hli : hA.eigenvalues i ≤ 0 := (Finset.mem_filter.mp hi).2
      exact mul_nonpos_of_nonpos_of_nonneg hli (sq_nonneg _)
    linarith

private lemma abs_dotProduct_mulVec_le {E : ℕ} (Δ : Matrix (Fin E) (Fin E) ℝ) (x : Fin E → ℝ) :
    |dotProduct x (Δ.mulVec x)| ≤ (∑ i : Fin E, ∑ j : Fin E, |Δ i j|) * dotProduct x x := by
  have hsq_le (i : Fin E) : (x i) ^ 2 ≤ dotProduct x x := by
    have hnn : ∀ k ∈ (Finset.univ : Finset (Fin E)), 0 ≤ x k * x k := fun k _ => mul_self_nonneg (x k)
    have h := Finset.single_le_sum hnn (Finset.mem_univ i)
    simpa only [dotProduct, sq] using h
  have hpair (i j : Fin E) : |x i * (Δ i j * x j)| ≤ |Δ i j| * dotProduct x x := by
    have h1 : |x i * (Δ i j * x j)| = |Δ i j| * (|x i| * |x j|) := by
      rw [abs_mul, abs_mul]; ring
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have ham : |x i| * |x j| ≤ ((x i) ^ 2 + (x j) ^ 2) / 2 := by
      have hsq : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
      have hxi : |x i| ^ 2 = (x i) ^ 2 := sq_abs (x i)
      have hxj : |x j| ^ 2 = (x j) ^ 2 := sq_abs (x j)
      nlinarith
    linarith [hsq_le i, hsq_le j]
  have hexp : dotProduct x (Δ.mulVec x) = ∑ i : Fin E, ∑ j : Fin E, x i * (Δ i j * x j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hexp, Finset.sum_mul]
  calc
    |∑ i : Fin E, ∑ j : Fin E, x i * (Δ i j * x j)|
        ≤ ∑ i : Fin E, |∑ j : Fin E, x i * (Δ i j * x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin E, ∑ j : Fin E, |x i * (Δ i j * x j)| :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin E, ∑ j : Fin E, |Δ i j| * dotProduct x x :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpair i j))
    _ = ∑ i : Fin E, (∑ j : Fin E, |Δ i j|) * dotProduct x x :=
        Finset.sum_congr rfl (fun i _ => (Finset.sum_mul _ _ _).symm)

private lemma posEigCount_le_of_near {E : ℕ} {A : Matrix (Fin E) (Fin E) ℝ}
    (hA : A.IsHermitian) :
    ∃ δ > 0, ∀ (B' : Matrix (Fin E) (Fin E) ℝ) (hB' : B'.IsHermitian),
      (∑ i : Fin E, ∑ j : Fin E, |B' i j - A i j|) < δ →
        posEigCount hA ≤ posEigCount hB' := by
  let Spos : Finset (Fin E) := Finset.univ.filter (fun i : Fin E => 0 < hA.eigenvalues i)
  by_cases hne : Spos.Nonempty
  · let μ : ℝ := Spos.inf' hne hA.eigenvalues
    have hμ_pos : 0 < μ := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    refine ⟨μ, hμ_pos, fun B' hB' hclose => ?_⟩
    let U_A : Matrix (Fin E) (Fin E) ℝ := hA.eigenvectorUnitary
    let U_B : Matrix (Fin E) (Fin E) ℝ := hB'.eigenvectorUnitary
    let P : Submodule ℝ (Fin E → ℝ) := LinearMap.range (eigSubspaceMap U_A Spos)
    let SnonposB : Finset (Fin E) := Finset.univ.filter (fun i : Fin E => hB'.eigenvalues i ≤ 0)
    let N : Submodule ℝ (Fin E → ℝ) := LinearMap.range (eigSubspaceMap U_B SnonposB)
    have hP_pos (x : Fin E → ℝ) (hx : x ∈ P) (hx0 : x ≠ 0) : 0 < dotProduct x (B'.mulVec x) := by
      have hq := eigSubspace_quad hA Spos hx
      have hAx : μ * dotProduct x x ≤ dotProduct x (A.mulVec x) := by
        rw [hq.2.1, hq.2.2, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        have hle : μ ≤ hA.eigenvalues i := Finset.inf'_le _ hi
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      have hdiff_eq : dotProduct x (B'.mulVec x) - dotProduct x (A.mulVec x) =
          dotProduct x ((B' - A).mulVec x) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
      have hpert := abs_dotProduct_mulVec_le (B' - A) x
      have hxx : 0 < dotProduct x x := dotProduct_self_pos_of_ne_zero hx0
      have hsmall : (∑ i : Fin E, ∑ j : Fin E, |(B' - A) i j|) * dotProduct x x < μ * dotProduct x x :=
        mul_lt_mul_of_pos_right (by simpa [Matrix.sub_apply] using hclose) hxx
      have hneg := neg_le_of_abs_le hpert
      linarith
    have hinf_bot : P ⊓ N = ⊥ := by
      by_contra hnb
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hnb with ⟨x, ⟨hxP, hxN⟩, hx0⟩
      have hpos := hP_pos x hxP hx0
      have hqB := (eigSubspace_quad hB' SnonposB hxN).2.1
      have hle0 : dotProduct x (B'.mulVec x) ≤ 0 := by
        rw [hqB]
        apply Finset.sum_nonpos
        intro i hi
        exact mul_nonpos_of_nonpos_of_nonneg (Finset.mem_filter.mp hi).2 (sq_nonneg _)
      linarith
    have hsum_fr := Submodule.finrank_sup_add_finrank_inf_eq P N
    rw [hinf_bot, finrank_bot, add_zero, finrank_eigSubspace hA Spos,
      finrank_eigSubspace hB' SnonposB] at hsum_fr
    have hsup_le : Module.finrank ℝ ↥(P ⊔ N) ≤ E :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
    have hSB : SnonposB.card + posEigCount hB' = E := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin E)))
        (p := fun i : Fin E => 0 < hB'.eigenvalues i)
      have heq : Finset.univ.filter (fun i : Fin E => ¬ 0 < hB'.eigenvalues i) = SnonposB := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, SnonposB]
      rw [heq, Finset.card_univ, Fintype.card_fin] at hsum
      dsimp only [posEigCount]; omega
    change Spos.card ≤ posEigCount hB'
    omega
  · refine ⟨1, zero_lt_one, fun B' hB' _ => ?_⟩
    have hempty : Spos = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change Spos.card ≤ posEigCount hB'
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

private lemma negEigCount_le_of_near {E : ℕ} {A : Matrix (Fin E) (Fin E) ℝ}
    (hA : A.IsHermitian) :
    ∃ δ > 0, ∀ (B' : Matrix (Fin E) (Fin E) ℝ) (hB' : B'.IsHermitian),
      (∑ i : Fin E, ∑ j : Fin E, |B' i j - A i j|) < δ →
        negEigCount hA ≤ negEigCount hB' := by
  let Sneg : Finset (Fin E) := Finset.univ.filter (fun i : Fin E => hA.eigenvalues i < 0)
  by_cases hne : Sneg.Nonempty
  · let μ : ℝ := Sneg.inf' hne (fun i => -hA.eigenvalues i)
    have hμ_pos : 0 < μ := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      linarith [(Finset.mem_filter.mp hi).2]
    refine ⟨μ, hμ_pos, fun B' hB' hclose => ?_⟩
    let U_A : Matrix (Fin E) (Fin E) ℝ := hA.eigenvectorUnitary
    let U_B : Matrix (Fin E) (Fin E) ℝ := hB'.eigenvectorUnitary
    let N : Submodule ℝ (Fin E → ℝ) := LinearMap.range (eigSubspaceMap U_A Sneg)
    let SnonnegB : Finset (Fin E) := Finset.univ.filter (fun i : Fin E => 0 ≤ hB'.eigenvalues i)
    let P : Submodule ℝ (Fin E → ℝ) := LinearMap.range (eigSubspaceMap U_B SnonnegB)
    have hN_neg (x : Fin E → ℝ) (hx : x ∈ N) (hx0 : x ≠ 0) : dotProduct x (B'.mulVec x) < 0 := by
      have hq := eigSubspace_quad hA Sneg hx
      have hAx : dotProduct x (A.mulVec x) ≤ -(μ * dotProduct x x) := by
        rw [hq.2.1, hq.2.2, Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_le_sum
        intro i hi
        have hle : μ ≤ -hA.eigenvalues i := Finset.inf'_le (fun i => -hA.eigenvalues i) hi
        nlinarith [sq_nonneg ((U_Aᵀ.mulVec x) i)]
      have hdiff_eq : dotProduct x (B'.mulVec x) - dotProduct x (A.mulVec x) =
          dotProduct x ((B' - A).mulVec x) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
      have hpert := abs_dotProduct_mulVec_le (B' - A) x
      have hxx : 0 < dotProduct x x := dotProduct_self_pos_of_ne_zero hx0
      have hsmall : (∑ i : Fin E, ∑ j : Fin E, |(B' - A) i j|) * dotProduct x x < μ * dotProduct x x :=
        mul_lt_mul_of_pos_right (by simpa [Matrix.sub_apply] using hclose) hxx
      have hpos := le_of_abs_le hpert
      linarith
    have hinf_bot : N ⊓ P = ⊥ := by
      by_contra hnb
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hnb with ⟨x, ⟨hxN, hxP⟩, hx0⟩
      have hneg := hN_neg x hxN hx0
      have hqB := (eigSubspace_quad hB' SnonnegB hxP).2.1
      have hge0 : 0 ≤ dotProduct x (B'.mulVec x) := by
        rw [hqB]
        apply Finset.sum_nonneg
        intro i hi
        exact mul_nonneg (Finset.mem_filter.mp hi).2 (sq_nonneg _)
      linarith
    have hsum_fr := Submodule.finrank_sup_add_finrank_inf_eq N P
    rw [hinf_bot, finrank_bot, add_zero, finrank_eigSubspace hA Sneg,
      finrank_eigSubspace hB' SnonnegB] at hsum_fr
    have hsup_le : Module.finrank ℝ ↥(N ⊔ P) ≤ E :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
    have hSB : SnonnegB.card + negEigCount hB' = E := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin E)))
        (p := fun i : Fin E => hB'.eigenvalues i < 0)
      have heq : Finset.univ.filter (fun i : Fin E => ¬ hB'.eigenvalues i < 0) = SnonnegB := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, SnonnegB]
      rw [heq, Finset.card_univ, Fintype.card_fin] at hsum
      dsimp only [negEigCount]; omega
    change Sneg.card ≤ negEigCount hB'
    omega
  · refine ⟨1, zero_lt_one, fun B' hB' _ => ?_⟩
    have hempty : Sneg = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change Sneg.card ≤ negEigCount hB'
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

private lemma posEigCount_add_negEigCount_eq_rank {E : ℕ} {A : Matrix (Fin E) (Fin E) ℝ}
    (hA : A.IsHermitian) :
    posEigCount hA + negEigCount hA = A.rank := by
  rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  unfold posEigCount negEigCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact or_comm.trans ne_iff_lt_or_gt.symm
  · rw [Finset.disjoint_left]
    intro i h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    linarith

private lemma rank_eq_of_ker_eq {E : ℕ} {A B : Matrix (Fin E) (Fin E) ℝ}
    (hker : ∀ z : Fin E → ℝ, A.mulVec z = 0 ↔ B.mulVec z = 0) :
    A.rank = B.rank := by
  have hkeq : LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin := by
    ext z
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hker z
  have hA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [hkeq] at hA
  change Module.finrank ℝ (LinearMap.range A.mulVecLin) =
    Module.finrank ℝ (LinearMap.range B.mulVecLin)
  omega

/-- **Continuity of hyperbolicity along a constant-kernel path**: if `t ↦ M t` is a continuous path
of real symmetric `E × E` matrices on `[0, 1]` with constant kernel, then `IsHyperbolic (M 0)`
implies `IsHyperbolic (M 1)`. -/
theorem isHyperbolic_of_continuous_const_ker {E : ℕ}
    (M : ℝ → Matrix (Fin E) (Fin E) ℝ)
    (hcont : ContinuousOn M (Set.Icc 0 1))
    (hsymm : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).IsSymm)
    (hker : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : Fin E → ℝ, (M t).mulVec z = 0 ↔ (M 0).mulVec z = 0)
    (h0 : IsHyperbolic (M 0)) :
    IsHyperbolic (M 1) := by
  let hH (t : Set.Icc (0 : ℝ) 1) : (M t.1).IsHermitian := isHermitian_of_isSymm (hsymm t.1 t.2)
  let posF : Set.Icc (0 : ℝ) 1 → ℕ := fun t => posEigCount (hH t)
  have hloc : IsLocallyConstant posF := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    obtain ⟨δ₁, hδ₁, hpos_near⟩ := posEigCount_le_of_near (hH t₀)
    obtain ⟨δ₂, hδ₂, hneg_near⟩ := negEigCount_le_of_near (hH t₀)
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    let distF : Set.Icc (0 : ℝ) 1 → ℝ := fun t =>
      ∑ i : Fin E, ∑ j : Fin E, |(M t.1) i j - (M t₀.1) i j|
    have hdist_cont : Continuous distF := by
      have hM_sub : Continuous (fun t : Set.Icc (0 : ℝ) 1 => M t.1) :=
        continuousOn_iff_continuous_domRestrict.mp hcont
      apply continuous_finsetSum
      intro i _
      apply continuous_finsetSum
      intro j _
      have hentry : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (M t.1) i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp hM_sub)
      exact (hentry.sub continuous_const).abs
    have hdist0 : distF t₀ = 0 := by simp [distF]
    have hnear : ∀ᶠ t in nhds t₀, distF t < δ :=
      (hdist_cont.continuousAt.eventually (gt_mem_nhds (by linarith [hdist0] : distF t₀ < δ)))
    filter_upwards [hnear] with t ht
    have h1 : posEigCount (hH t₀) ≤ posEigCount (hH t) :=
      hpos_near (M t.1) (hH t) (lt_of_lt_of_le ht (min_le_left _ _))
    have h2 : negEigCount (hH t₀) ≤ negEigCount (hH t) :=
      hneg_near (M t.1) (hH t) (lt_of_lt_of_le ht (min_le_right _ _))
    have hrank : (M t.1).rank = (M t₀.1).rank :=
      rank_eq_of_ker_eq (fun z => (hker t.1 t.2 z).trans (hker t₀.1 t₀.2 z).symm)
    have hsum1 := posEigCount_add_negEigCount_eq_rank (hH t)
    have hsum0 := posEigCount_add_negEigCount_eq_rank (hH t₀)
    dsimp only [posF]
    omega
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let t1 : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  have heq : posF t1 = posF t0 := hloc.apply_eq_of_preconnectedSpace t1 t0
  rw [isHyperbolic_iff_posEigCount_le_one (hH t1)]
  change posF t1 ≤ 1
  rw [heq]
  exact (isHyperbolic_iff_posEigCount_le_one (hH t0)).mp h0

end HyperbolicSignature

end PosetBalance
