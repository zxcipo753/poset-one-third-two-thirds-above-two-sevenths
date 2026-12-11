module
public import PosetBalance.DiffGraphChambers
public import PosetBalance.HyperbolicSignature
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

@[expose] public section

namespace PosetBalance

open scoped BigOperators Matrix
open Finset Filter

section ChamberHyperbolic

noncomputable instance (priority := low) instDecidableIsFeasibleChamber (G : DiffGraph) (g : Fin G.E → ℝ) :
    Decidable (IsFeasibleChamber G g) := Classical.propDecidable _

private def liftPerm0 {m : ℕ} (τ : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin (m + 2)) where
  toFun := Fin.cases (0 : Fin (m + 2)) (fun j => (τ j).succ)
  invFun := Fin.cases (0 : Fin (m + 2)) (fun j => (τ.symm j).succ)
  left_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp
  right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp

private def liftPerm01 {k : ℕ} (τ : Equiv.Perm (Fin (k + 1))) : Equiv.Perm (Fin (k + 3)) :=
  liftPerm0 (liftPerm0 τ)

/-! ### Part 1: Multilinear subset expansion, derivatives, and open-set polarization -/

private lemma multilinear_subset_expand {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : (Fin d → V) → ℝ)
    (hadd : ∀ (vs : Fin d → V) (k : Fin d) (x y : V),
      T (Function.update vs k (x + y)) = T (Function.update vs k x) + T (Function.update vs k y))
    (U : Finset (Fin d)) (a b : Fin d → V) :
    T (fun i => if i ∈ U then a i + b i else a i) =
      ∑ S ∈ U.powerset, T (fun i => if i ∈ S then b i else a i) := by
  classical
  induction U using Finset.induction_on generalizing a with
  | empty => simp
  | @insert k U hk ih =>
    let Base : Fin d → V := fun i => if i ∈ U then a i + b i else a i
    have hupd : (fun i => if i ∈ insert k U then a i + b i else a i) =
        Function.update Base k (a k + b k) := by
      funext i
      by_cases hik : i = k
      · subst hik; simp [Base]
      · simp [Base, hik]
    have hupd_a : Function.update Base k (a k) = Base := by
      funext i
      by_cases hik : i = k
      · subst hik; simp [Base, hk]
      · simp [hik]
    have hupd_b : Function.update Base k (b k) =
        (fun i => if i ∈ U then Function.update a k (b k) i + b i else Function.update a k (b k) i) := by
      funext i
      by_cases hik : i = k
      · subst hik; simp [hk]
      · simp [Base, hik]
    rw [hupd, hadd Base k (a k) (b k), hupd_a, hupd_b, ih a, ih (Function.update a k (b k))]
    rw [Finset.powerset_insert, Finset.sum_union]
    · congr 1
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun S hS => ?_)
        congr 1; funext i
        by_cases hik : i = k
        · subst hik
          have hnot : i ∉ S := fun hm => hk (Finset.mem_powerset.mp hS hm)
          simp [hnot]
        · simp [hik]
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 : k ∉ S₁ := fun hm => hk (Finset.mem_powerset.mp hS₁ hm)
        have h2 : k ∉ S₂ := fun hm => hk (Finset.mem_powerset.mp hS₂ hm)
        ext x
        have hx := Finset.ext_iff.mp heq x
        simp only [Finset.mem_insert] at hx
        by_cases hxk : x = k
        · subst hxk; exact iff_of_false h1 h2
        · simpa [hxk] using hx
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨S', _, rfl⟩
      exact hk (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self k S'))

private lemma multilinear_smul_set {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : (Fin d → V) → ℝ)
    (hsmul : ∀ (vs : Fin d → V) (k : Fin d) (c : ℝ) (x : V),
      T (Function.update vs k (c • x)) = c * T (Function.update vs k x))
    (S : Finset (Fin d)) (a b : Fin d → V) (t : ℝ) :
    T (fun i => if i ∈ S then t • b i else a i) =
      t ^ S.card * T (fun i => if i ∈ S then b i else a i) := by
  classical
  induction S using Finset.induction_on generalizing a with
  | empty => simp
  | @insert k S hk ih =>
    let lhs_base : Fin d → V := fun i => if i ∈ S then t • b i else a i
    have hlhs : (fun i => if i ∈ insert k S then t • b i else a i) =
        Function.update lhs_base k (t • b k) := by
      funext i
      by_cases hik : i = k
      · subst hik; simp
      · simp [lhs_base, hik]
    have hlhs2 : Function.update lhs_base k (b k) =
        (fun i => if i ∈ S then t • b i else Function.update a k (b k) i) := by
      funext i
      by_cases hik : i = k
      · subst hik; simp [hk]
      · simp [lhs_base, hik]
    rw [hlhs, hsmul lhs_base k t (b k), hlhs2, ih (Function.update a k (b k)),
      Finset.card_insert_of_notMem hk, pow_succ', mul_assoc]
    have hfun : (fun i : Fin d => if i ∈ S then b i else Function.update a k (b k) i) =
        (fun i : Fin d => if i ∈ insert k S then b i else a i) := by
      funext i
      by_cases hik : i = k
      · subst hik; simp [hk]
      · simp [hik]
    rw [hfun]

lemma multilinear_expand_t {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : (Fin d → V) → ℝ)
    (hadd : ∀ (vs : Fin d → V) (k : Fin d) (x y : V),
      T (Function.update vs k (x + y)) = T (Function.update vs k x) + T (Function.update vs k y))
    (hsmul : ∀ (vs : Fin d → V) (k : Fin d) (c : ℝ) (x : V),
      T (Function.update vs k (c • x)) = c * T (Function.update vs k x))
    (U : Finset (Fin d)) (a b : Fin d → V) (t : ℝ) :
    T (fun i => if i ∈ U then a i + t • b i else a i) =
      ∑ S ∈ U.powerset, t ^ S.card * T (fun i => if i ∈ S then b i else a i) := by
  rw [multilinear_subset_expand T hadd U a (fun i => t • b i)]
  exact Finset.sum_congr rfl (fun S _ => multilinear_smul_set T hsmul S a b t)

private lemma hasDerivAt_multilinear_t {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : (Fin d → V) → ℝ)
    (hadd : ∀ (vs : Fin d → V) (k : Fin d) (x y : V),
      T (Function.update vs k (x + y)) = T (Function.update vs k x) + T (Function.update vs k y))
    (hsmul : ∀ (vs : Fin d → V) (k : Fin d) (c : ℝ) (x : V),
      T (Function.update vs k (c • x)) = c * T (Function.update vs k x))
    (U : Finset (Fin d)) (a b : Fin d → V) :
    HasDerivAt (fun t : ℝ => T (fun i => if i ∈ U then a i + t • b i else a i))
      (∑ k ∈ U, T (Function.update a k (b k))) 0 := by
  classical
  have heq : (fun t : ℝ => T (fun i => if i ∈ U then a i + t • b i else a i)) =
      (fun t : ℝ => ∑ S ∈ U.powerset, t ^ S.card * T (fun i => if i ∈ S then b i else a i)) :=
    funext (fun t => multilinear_expand_t T hadd hsmul U a b t)
  rw [heq]
  have hterm (S : Finset (Fin d)) (_hS : S ∈ U.powerset) :
      HasDerivAt (fun t : ℝ => t ^ S.card * T (fun i => if i ∈ S then b i else a i))
        (if S.card = 1 then T (fun i => if i ∈ S then b i else a i) else 0) 0 := by
    have hpow := (hasDerivAt_pow S.card (0 : ℝ)).mul_const (T (fun i => if i ∈ S then b i else a i))
    convert hpow using 1
    rcases hS_card : S.card with _ | _ | m
    · simp
    · simp
    · simp [zero_pow (Nat.succ_ne_zero m)]
  have hsum := HasDerivAt.fun_sum hterm
  convert hsum using 1
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun k _ => ({k} : Finset (Fin d)))
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hk),
      Finset.card_singleton k⟩
  · intro k₁ _ k₂ _ h; exact Finset.singleton_injective h
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSp, hSc⟩
    rcases Finset.card_eq_one.mp hSc with ⟨k, rfl⟩
    exact ⟨k, Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hSp), rfl⟩
  · intro k _
    congr 1; funext i
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]

/-- Open-set polarization: a symmetric `d`-multilinear form on `Fin E → ℝ` that vanishes on
the diagonal throughout an open ball around `h₀` is identically zero. -/
private lemma multilinear_symm_zero_of_ball {d E : ℕ}
    (T : (Fin d → Fin E → ℝ) → ℝ)
    (hadd : ∀ (vs : Fin d → Fin E → ℝ) (k : Fin d) (x y : Fin E → ℝ),
      T (Function.update vs k (x + y)) = T (Function.update vs k x) + T (Function.update vs k y))
    (hsmul : ∀ (vs : Fin d → Fin E → ℝ) (k : Fin d) (c : ℝ) (x : Fin E → ℝ),
      T (Function.update vs k (c • x)) = c * T (Function.update vs k x))
    (hsymm : ∀ (vs : Fin d → Fin E → ℝ) (σ : Equiv.Perm (Fin d)), T (vs ∘ σ) = T vs)
    {h₀ : Fin E → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hzero : ∀ h : Fin E → ℝ, (∀ e : Fin E, |h e - h₀ e| < δ) → T (fun _ => h) = 0) :
    ∀ vs : Fin d → Fin E → ℝ, T vs = 0 := by
  induction d generalizing δ with
  | zero =>
    intro vs
    have heq : vs = (fun _ => h₀) := funext (fun i => Fin.elim0 i)
    rw [heq]
    exact hzero h₀ (fun e => by simp [hδ])
  | succ m ih =>
    intro vs
    let v₀ : Fin E → ℝ := vs 0
    let T' : (Fin m → Fin E → ℝ) → ℝ := fun us => T (Fin.cons v₀ us)
    have hT'_add : ∀ (us : Fin m → Fin E → ℝ) (k : Fin m) (x y : Fin E → ℝ),
        T' (Function.update us k (x + y)) = T' (Function.update us k x) + T' (Function.update us k y) := by
      intro us k x y
      dsimp only [T']
      have hupd (z : Fin E → ℝ) :
          Fin.cons (α := fun _ => Fin E → ℝ) v₀ (Function.update us k z) =
          Function.update (Fin.cons (α := fun _ => Fin E → ℝ) v₀ us) k.succ z := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
        · intro j
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk, Fin.succ_inj]
      rw [hupd (x + y), hupd x, hupd y, hadd]
    have hT'_smul : ∀ (us : Fin m → Fin E → ℝ) (k : Fin m) (c : ℝ) (x : Fin E → ℝ),
        T' (Function.update us k (c • x)) = c * T' (Function.update us k x) := by
      intro us k c x
      dsimp only [T']
      have hupd (z : Fin E → ℝ) :
          Fin.cons (α := fun _ => Fin E → ℝ) v₀ (Function.update us k z) =
          Function.update (Fin.cons (α := fun _ => Fin E → ℝ) v₀ us) k.succ z := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
        · intro j
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk, Fin.succ_inj]
      rw [hupd (c • x), hupd x, hsmul]
    have hT'_symm : ∀ (us : Fin m → Fin E → ℝ) (σ : Equiv.Perm (Fin m)),
        T' (us ∘ σ) = T' us := by
      intro us σ
      let σ' : Equiv.Perm (Fin (m + 1)) :=
        { toFun := Fin.cases 0 (fun j => (σ j).succ)
          invFun := Fin.cases 0 (fun j => (σ.symm j).succ)
          left_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
      have hcomp : Fin.cons (α := fun _ => Fin E → ℝ) v₀ (us ∘ σ) =
          (Fin.cons (α := fun _ => Fin E → ℝ) v₀ us) ∘ σ' := by
        funext i; refine Fin.cases ?_ ?_ i <;> simp [σ']
      dsimp only [T']
      rw [hcomp, hsymm]
    have hT'_zero : ∀ h : Fin E → ℝ, (∀ e : Fin E, |h e - h₀ e| < δ / 2) →
        T' (fun _ => h) = 0 := by
      intro h hh
      let Vmax : ℝ := 1 + ∑ e : Fin E, |v₀ e|
      have hVmax : 0 < Vmax := by
        have : 0 ≤ ∑ e : Fin E, |v₀ e| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        linarith
      let ε : ℝ := δ / (2 * Vmax)
      have hε : 0 < ε := by positivity
      have hloc0 : ∀ᶠ t : ℝ in nhds 0, T (fun _ => h + t • v₀) = 0 := by
        rw [Metric.eventually_nhds_iff]
        refine ⟨ε, hε, fun t ht => ?_⟩
        rw [Real.dist_eq, sub_zero] at ht
        apply hzero (h + t • v₀)
        intro e
        have hv_le : |v₀ e| ≤ Vmax := by
          have := Finset.single_le_sum (f := fun j => |v₀ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e)
          linarith
        have htv : |t * v₀ e| < δ / 2 := by
          rw [abs_mul]
          have h1 : |t| * |v₀ e| < ε * Vmax :=
            (mul_le_mul_of_nonneg_left hv_le (abs_nonneg t)).trans_lt
              (mul_lt_mul_of_pos_right ht hVmax)
          have h2 : ε * Vmax = δ / 2 := by dsimp only [ε]; field_simp [hVmax.ne']
          linarith
        have htri : |(h + t • v₀) e - h₀ e| ≤ |h e - h₀ e| + |t * v₀ e| := by
          have := abs_add_le (h e - h₀ e) (t * v₀ e)
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_add_eq_add_sub] using this
        linarith [hh e]
      have hd0 : HasDerivAt (fun t : ℝ => T (fun _ => h + t • v₀)) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hloc0
      have hd1 : HasDerivAt (fun t : ℝ => T (fun _ => h + t • v₀))
          (∑ k : Fin (m + 1), T (Function.update (fun _ => h) k v₀)) 0 := by
        simpa using hasDerivAt_multilinear_t T hadd hsmul Finset.univ (fun _ => h) (fun _ => v₀)
      have hsum_eq : ∑ k : Fin (m + 1), T (Function.update (fun _ => h) k v₀) =
          ((m + 1 : ℕ) : ℝ) * T' (fun _ => h) := by
        have hterm (k : Fin (m + 1)) :
            T (Function.update (fun _ => h) k v₀) = T' (fun _ => h) := by
          have hcomp : Function.update (fun _ : Fin (m + 1) => h) k v₀ =
              (Fin.cons (α := fun _ => Fin E → ℝ) v₀ (fun _ => h)) ∘ Equiv.swap 0 k := by
            funext i
            by_cases hik : i = k
            · subst hik; simp
            · by_cases hi0 : i = 0
              · subst hi0
                have hne : k ≠ 0 := Ne.symm hik
                have hcons : Fin.cons (α := fun _ => Fin E → ℝ) v₀ (fun _ => h) k = h := by
                  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hne
                  simp
                simp [hik, hcons]
              · have hne : Equiv.swap (0 : Fin (m + 1)) k i ≠ 0 := by
                  rw [Equiv.swap_apply_of_ne_of_ne hi0 hik]; exact hi0
                obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hne
                simp only [Function.comp_apply, Function.update_of_ne hik, ← hj, Fin.cons_succ]
          rw [hcomp, hsymm]
        simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have heq := hd1.unique hd0
      rw [hsum_eq] at heq
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp heq).resolve_left hm1
    have hzero_all := ih T' hT'_add hT'_smul hT'_symm (by positivity : 0 < δ / 2) hT'_zero
    have hvs : vs = Fin.cons (α := fun _ => Fin E → ℝ) v₀ (fun i => vs i.succ) := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp [v₀]
    rw [hvs]
    exact hzero_all (fun i => vs i.succ)

/-! ### Part 2: Recursive multilinear chamber form `chamberForm` and polynomial identity -/

lemma contract_n_eq (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) {d : ℕ}
    (hdim : G.n = d + 1) : (contract G e hnl).n = d := by
  dsimp only [contract]; omega

/-- Unnormalized mixed derivative / chamber multilinear form `T_C(v_1, ..., v_d)` defined
recursively by equation `(6)`. -/
noncomputable def chamberForm : ∀ (d : ℕ) (G : DiffGraph), G.n = d →
    (Fin G.E → ℝ) → (Fin d → Fin G.E → ℝ) → ℝ
  | 0, G, _, g, _ => if IsFeasibleChamber G g then 1 else 0
  | d + 1, G, hdim, g, vs =>
      if IsFeasibleChamber G g then
        ∑ e : Fin G.E,
          if hnl : ¬ G.IsLoop e then
            vs 0 e * chamberForm d (contract G e hnl) (contract_n_eq G e hnl hdim)
              (contractParam G e hnl g) (fun i => contractParam G e hnl (vs i.succ))
          else 0
      else 0

lemma chamberForm_infeasible {d : ℕ} (G : DiffGraph) (hdim : G.n = d) {g : Fin G.E → ℝ}
    (hinf : ¬ IsFeasibleChamber G g) (vs : Fin d → Fin G.E → ℝ) :
    chamberForm d G hdim g vs = 0 := by
  cases d with
  | zero => simp [chamberForm, hinf]
  | succ d => simp [chamberForm, hinf]

lemma chamberForm_chamber_congr : ∀ {d : ℕ} (G : DiffGraph) (hdim : G.n = d)
    {g₁ g₂ : Fin G.E → ℝ}, InChamber G g₁ g₂ →
    ∀ vs : Fin d → Fin G.E → ℝ, chamberForm d G hdim g₁ vs = chamberForm d G hdim g₂ vs
  | 0, G, _, g₁, g₂, h12, _ => by
    simp only [chamberForm, (isFeasibleChamber_of_inChamber h12).symm]
  | d + 1, G, hdim, g₁, g₂, h12, vs => by
    simp only [chamberForm, (isFeasibleChamber_of_inChamber h12).symm]
    split_ifs with hf
    · refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases hnl : ¬ G.IsLoop e
      · rw [dite_eq_left_of_eq_true (eq_true hnl), dite_eq_left_of_eq_true (eq_true hnl)]
        congr 1
        exact chamberForm_chamber_congr (contract G e hnl) (by dsimp [contract]; omega)
          (inChamber_contract G e hnl h12) _
      · rw [dite_eq_right_of_eq_false (eq_false hnl), dite_eq_right_of_eq_false (eq_false hnl)]
    · rfl

lemma chamberForm_add_at : ∀ {d : ℕ} (G : DiffGraph) (hdim : G.n = d) (g : Fin G.E → ℝ)
    (vs : Fin d → Fin G.E → ℝ) (k : Fin d) (a b : Fin G.E → ℝ),
    chamberForm d G hdim g (Function.update vs k (a + b)) =
      chamberForm d G hdim g (Function.update vs k a) +
      chamberForm d G hdim g (Function.update vs k b)
  | 0, _, _, _, _, k, _, _ => Fin.elim0 k
  | d + 1, G, hdim, g, vs, k, a, b => by
    simp only [chamberForm]
    by_cases hf : IsFeasibleChamber G g
    · simp only [hf, ite_true]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases hnl : ¬ G.IsLoop e
      · rw [dite_eq_left_of_eq_true (eq_true hnl), dite_eq_left_of_eq_true (eq_true hnl),
          dite_eq_left_of_eq_true (eq_true hnl)]
        refine Fin.cases ?_ ?_ k
        · have hsucc (x : Fin G.E → ℝ) :
              (fun i : Fin d => contractParam G e hnl (Function.update vs 0 x i.succ)) =
              (fun i : Fin d => contractParam G e hnl (vs i.succ)) := by
            funext i; simp [Fin.succ_ne_zero]
          simp only [Function.update_self, Pi.add_apply, hsucc]
          ring
        · intro j
          have h0 (x : Fin G.E → ℝ) : Function.update vs j.succ x 0 = vs 0 :=
            Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          have hupd (x : Fin G.E → ℝ) :
              (fun i : Fin d => contractParam G e hnl (Function.update vs j.succ x i.succ)) =
              Function.update (fun i : Fin d => contractParam G e hnl (vs i.succ)) j
                (contractParam G e hnl x) := by
            funext i
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, Fin.succ_inj]
          rw [h0 (a + b), h0 a, h0 b, hupd (a + b), hupd a, hupd b]
          have hlin : contractParam G e hnl (a + b) = contractParam G e hnl a + contractParam G e hnl b :=
            contractParam_add G e hnl a b
          rw [hlin, chamberForm_add_at (contract G e hnl) (by dsimp [contract]; omega)]
          ring
      · rw [dite_eq_right_of_eq_false (eq_false hnl), dite_eq_right_of_eq_false (eq_false hnl),
          dite_eq_right_of_eq_false (eq_false hnl), add_zero]
    · simp [hf]

lemma chamberForm_smul_at : ∀ {d : ℕ} (G : DiffGraph) (hdim : G.n = d) (g : Fin G.E → ℝ)
    (vs : Fin d → Fin G.E → ℝ) (k : Fin d) (c : ℝ) (a : Fin G.E → ℝ),
    chamberForm d G hdim g (Function.update vs k (c • a)) =
      c * chamberForm d G hdim g (Function.update vs k a)
  | 0, _, _, _, _, k, _, _ => Fin.elim0 k
  | d + 1, G, hdim, g, vs, k, c, a => by
    simp only [chamberForm]
    by_cases hf : IsFeasibleChamber G g
    · simp only [hf, ite_true]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases hnl : ¬ G.IsLoop e
      · rw [dite_eq_left_of_eq_true (eq_true hnl), dite_eq_left_of_eq_true (eq_true hnl)]
        refine Fin.cases ?_ ?_ k
        · have hsucc (x : Fin G.E → ℝ) :
              (fun i : Fin d => contractParam G e hnl (Function.update vs 0 x i.succ)) =
              (fun i : Fin d => contractParam G e hnl (vs i.succ)) := by
            funext i; simp [Fin.succ_ne_zero]
          simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, hsucc]
          ring
        · intro j
          have h0 (x : Fin G.E → ℝ) : Function.update vs j.succ x 0 = vs 0 :=
            Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
          have hupd (x : Fin G.E → ℝ) :
              (fun i : Fin d => contractParam G e hnl (Function.update vs j.succ x i.succ)) =
              Function.update (fun i : Fin d => contractParam G e hnl (vs i.succ)) j
                (contractParam G e hnl x) := by
            funext i
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, Fin.succ_inj]
          rw [h0 (c • a), h0 a, hupd (c • a), hupd a]
          have hlin : contractParam G e hnl (c • a) = c • contractParam G e hnl a :=
            contractParam_smul G e hnl c a
          rw [hlin, chamberForm_smul_at (contract G e hnl) (by dsimp [contract]; omega)]
          ring
      · rw [dite_eq_right_of_eq_false (eq_false hnl), dite_eq_right_of_eq_false (eq_false hnl), mul_zero]
    · simp [hf]

/-- **Polynomial representation on chambers**: for every `G` with `G.n = d`, generic `g`, and
`h ∈ InChamber G g`, `W_G G h = (1 / d!) * chamberForm d G hdim g (fun _ => h)`. -/
theorem W_G_eq_chamberPoly : ∀ {d : ℕ} (G : DiffGraph) (hdim : G.n = d)
    {g h : Fin G.E → ℝ}, InChamber G g h →
    W_G G h = (1 / (Nat.factorial d : ℝ)) * chamberForm d G hdim g (fun _ => h)
  | 0, G, hdim, g, h, hh => by
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, one_mul, chamberForm]
    by_cases hf : IsFeasibleChamber G g
    · simp only [hf, ite_true]
      have hfeas_h : IsFeasibleChamber G h := (isFeasibleChamber_of_inChamber hh).mpr hf
      have hQ1 (N : ℕ) (hN : 1 ≤ N) : Q_N G N h = 1 := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hcard : (gridSet G N h).card = 1 := by
          have hall : gridSet G N h = {fun i => (Nat.not_lt_zero i.val (hdim ▸ i.isLt)).elim} := by
            ext z
            simp only [mem_gridSet, Finset.mem_singleton]
            constructor
            · intro _; funext i; exact (Nat.not_lt_zero i.val (hdim ▸ i.isLt)).elim
            · intro _ e
              have hloop : G.IsLoop e := by
                unfold DiffGraph.IsLoop
                cases hs : G.src e with
                | none =>
                  cases hd : G.dst e with
                  | none => rfl
                  | some j => exact (Nat.not_lt_zero j.val (hdim ▸ j.isLt)).elim
                | some i => exact (Nat.not_lt_zero i.val (hdim ▸ i.isLt)).elim
              rw [diffOpZ_of_isLoop G hloop z, Int.cast_zero]
              let c : Circuit G :=
                { base := G.src e
                  edges := [(e, true)]
                  nonempty := List.cons_ne_nil _ _
                  closed := IsSignedWalk.cons rfl (by
                    have : orientDst G (e, true) = G.src e := by simp [orientDst, hloop.symm]
                    rw [this]; exact IsSignedWalk.nil _)
                  nodupEdges := by simp
                  nodupVerts := by simp }
              have hdir : c.IsDirected := fun s hs => by
                simp only [c, List.mem_singleton] at hs; subst hs; rfl
              have hhe : 0 < h e := by simpa [circuitSum, walkSum, c] using hfeas_h c hdir
              exact mul_nonneg hNpos.le hhe.le
          rw [hall, Finset.card_singleton]
        unfold Q_N
        rw [hcard, hdim, pow_zero, Nat.cast_one, div_one]
      have ht1 : Tendsto (fun N => Q_N G N h) atTop (nhds 1) :=
        tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop 1] with N hN; exact (hQ1 N hN).symm)
      exact tendsto_nhds_unique (tendsto_Q_N_W_G G h) ht1
    · simp only [hf, ite_false]
      exact W_G_eq_zero_of_infeasible hh hf
  | d + 1, G, hdim, g, h, hh => by
    by_cases hf : IsFeasibleChamber G g
    · have hd1 := hasDerivAt_W_G_dir G hh h
      have hsmul_eq : ∀ᶠ t : ℝ in nhds 0,
          W_G G (fun f => h f + t * h f) = (1 + t) ^ (d + 1) * W_G G h := by
        rw [Metric.eventually_nhds_iff]
        refine ⟨1, zero_lt_one, fun t ht => ?_⟩
        rw [Real.dist_eq, sub_zero] at ht
        have hpos : 0 < 1 + t := by linarith [neg_abs_le t]
        have hfun : (fun f => h f + t * h f) = (fun f => (1 + t) * h f) := by funext f; ring
        rw [hfun, W_G_smul G hpos, hdim]
      have hd2 : HasDerivAt (fun t : ℝ => W_G G (fun f => h f + t * h f))
          (((d + 1 : ℕ) : ℝ) * W_G G h) 0 := by
        have hpow : HasDerivAt (fun t : ℝ => (1 + t) ^ (d + 1) * W_G G h)
            (((d + 1 : ℕ) : ℝ) * W_G G h) 0 := by
          have hadd : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
          simpa using (hadd.fun_pow (d + 1)).mul_const (W_G G h)
        exact hpow.congr_of_eventuallyEq hsmul_eq
      have heuler := hd2.unique hd1
      have hsum_eq : (∑ e : Fin G.E,
          if hnl : ¬ G.IsLoop e then h e * W_G (contract G e hnl) (contractParam G e hnl h) else 0) =
          (1 / (Nat.factorial d : ℝ)) * chamberForm (d + 1) G hdim g (fun _ => h) := by
        simp only [chamberForm, hf, ite_true, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        by_cases hnl : ¬ G.IsLoop e
        · rw [dite_eq_left_of_eq_true (eq_true hnl), dite_eq_left_of_eq_true (eq_true hnl)]
          rw [W_G_eq_chamberPoly (d := d) (contract G e hnl) (by dsimp [contract]; omega)
            (inChamber_contract G e hnl hh)]
          ring
        · rw [dite_eq_right_of_eq_false (eq_false hnl), dite_eq_right_of_eq_false (eq_false hnl), mul_zero]
      rw [hsum_eq] at heuler
      have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
      have hfac_eq : (Nat.factorial (d + 1) : ℝ) = ((d + 1 : ℕ) : ℝ) * (Nat.factorial d : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfacd : (Nat.factorial d : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
      rw [hfac_eq]
      have hdiv : W_G G h =
          ((1 / (Nat.factorial d : ℝ)) * chamberForm (d + 1) G hdim g (fun _ => h)) /
            ((d + 1 : ℕ) : ℝ) :=
        eq_div_of_mul_eq hd1_pos.ne' (by linarith)
      rw [hdiv]
      field_simp [hd1_pos.ne', hfacd]
    · rw [chamberForm_infeasible G hdim hf, mul_zero]
      exact W_G_eq_zero_of_infeasible hh hf

/-! ### Part 3: Full permutation symmetry and potential-translation invariance of `chamberForm` -/

private lemma perm_decomp_swap01 {m : ℕ} (σ : Equiv.Perm (Fin (m + 2))) :
    (∃ τ : Equiv.Perm (Fin (m + 1)), ∀ i : Fin (m + 2), σ i = liftPerm0 τ i) ∨
    (∃ (τ₁ τ₂ : Equiv.Perm (Fin (m + 1))),
      ∀ i : Fin (m + 2),
        σ i = liftPerm0 τ₁ (Equiv.swap (0 : Fin (m + 2)) 1 (liftPerm0 τ₂ i))) := by
  have hrestrict (ρ : Equiv.Perm (Fin (m + 2))) (h0 : ρ 0 = 0) :
      ∃ τ : Equiv.Perm (Fin (m + 1)), ∀ i : Fin (m + 2), ρ i = liftPerm0 τ i := by
    have hne0 (j : Fin (m + 1)) : ρ j.succ ≠ 0 := fun h =>
      Fin.succ_ne_zero j (ρ.injective (h.trans h0.symm))
    have hne0_inv (j : Fin (m + 1)) : ρ.symm j.succ ≠ 0 := fun h => by
      have h1 := congrArg ρ h
      rw [Equiv.apply_symm_apply, h0] at h1
      exact Fin.succ_ne_zero j h1
    let τ : Equiv.Perm (Fin (m + 1)) :=
      { toFun := fun j => (ρ j.succ).pred (hne0 j)
        invFun := fun j => (ρ.symm j.succ).pred (hne0_inv j)
        left_inv := fun j => by
          apply Fin.succ_injective
          rw [Fin.succ_pred, Fin.succ_pred, Equiv.symm_apply_apply]
        right_inv := fun j => by
          apply Fin.succ_injective
          rw [Fin.succ_pred, Fin.succ_pred, Equiv.apply_symm_apply] }
    refine ⟨τ, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · simpa [liftPerm0] using h0
    · intro j; simp [liftPerm0, τ]
  by_cases h0 : σ 0 = 0
  · exact Or.inl (hrestrict σ h0)
  · right
    let k : Fin (m + 2) := σ.symm 0
    have hk0 : k ≠ 0 := fun h => h0 (by
      have h' : σ.symm 0 = 0 := h
      conv_lhs => rw [← h']
      exact Equiv.apply_symm_apply σ 0)
    let r2 : Equiv.Perm (Fin (m + 2)) := Equiv.swap (1 : Fin (m + 2)) k
    have h0ne1 : (0 : Fin (m + 2)) ≠ 1 := by
      intro h; exact absurd (congrArg Fin.val h) (by simp)
    have hr2_0 : r2 0 = 0 := Equiv.swap_apply_of_ne_of_ne h0ne1 (Ne.symm hk0)
    let ρ₁ : Equiv.Perm (Fin (m + 2)) :=
      (Equiv.swap (0 : Fin (m + 2)) 1).trans (r2.trans σ)
    have hρ1_0 : ρ₁ 0 = 0 := by dsimp only [ρ₁, r2, k]; simp
    obtain ⟨τ₁, hτ₁⟩ := hrestrict ρ₁ hρ1_0
    obtain ⟨τ₂, hτ₂⟩ := hrestrict r2 hr2_0
    refine ⟨τ₁, τ₂, fun i => ?_⟩
    rw [← hτ₂ i, ← hτ₁]
    dsimp only [ρ₁, r2]
    simp

/-- **Full permutation symmetry of `chamberForm`** (proven via 2-variable derivative + open-set
polarization without `MvPolynomial` or double-contraction graph isomorphisms). -/
theorem chamberForm_symm : ∀ {d : ℕ} (G : DiffGraph) (hdim : G.n = d)
    {g : Fin G.E → ℝ}, IsGeneric G g →
    ∀ (vs : Fin d → Fin G.E → ℝ) (σ : Equiv.Perm (Fin d)),
      chamberForm d G hdim g (vs ∘ σ) = chamberForm d G hdim g vs
  | 0, _, _, _, _, vs, σ => by
    have heq : vs ∘ σ = vs := funext (fun i => Fin.elim0 i)
    rw [heq]
  | 1, _, _, _, _, vs, σ => by
    have heq : vs ∘ σ = vs := funext (fun i => by
      have : σ i = i := Subsingleton.elim _ _
      simp [this])
    rw [heq]
  | m + 2, G, hdim, g, hg, vs, σ => by
    by_cases hf : IsFeasibleChamber G g
    · -- Step 1: Tail symmetry from IH on `m + 1`
      have htail (us : Fin (m + 2) → Fin G.E → ℝ) (τ : Equiv.Perm (Fin (m + 1))) :
          chamberForm (m + 2) G hdim g (us ∘ liftPerm0 τ) =
          chamberForm (m + 2) G hdim g us := by
        simp only [chamberForm, hf, ite_true]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        by_cases hnl : ¬ G.IsLoop e
        · rw [dite_eq_left_of_eq_true (eq_true hnl), dite_eq_left_of_eq_true (eq_true hnl)]
          simp only [Function.comp_apply, liftPerm0, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ]
          congr 1
          exact chamberForm_symm (contract G e hnl) (by dsimp [contract]; omega)
            (isGeneric_contract G e hnl hg)
            (fun i => contractParam G e hnl (us i.succ)) τ
        · rw [dite_eq_right_of_eq_false (eq_false hnl), dite_eq_right_of_eq_false (eq_false hnl)]
      -- Step 2: Adjacent `(0, 1)` swap via 2-variable derivative + open-set polarization!
      have hswap01 (v w : Fin G.E → ℝ) (us : Fin m → Fin G.E → ℝ) :
          chamberForm (m + 2) G hdim g (Fin.cons v (Fin.cons w us)) =
          chamberForm (m + 2) G hdim g (Fin.cons w (Fin.cons v us)) := by
        let T := chamberForm (m + 2) G hdim g
        have hT_add := chamberForm_add_at G hdim g
        have hT_smul := chamberForm_smul_at G hdim g
        -- Show `T (Fin.cons v (Fin.cons w (fun _ => h))) = T (Fin.cons w (Fin.cons v (fun _ => h)))` on `InChamber G g`
        have hdiag_eq (h : Fin G.E → ℝ) (hh : InChamber G g h) :
            T (Fin.cons v (Fin.cons w (fun _ => h))) = T (Fin.cons w (Fin.cons v (fun _ => h))) := by
          -- Step 2a: For every `h' ∈ InChamber G g` and every `u`,
          -- `(m + 2) * T (Fin.cons u (fun _ => h')) = ∑ k, T (Function.update (fun _ => h') k u)`
          have hfirst (h' : Fin G.E → ℝ) (hh' : InChamber G g h') (u : Fin G.E → ℝ) :
              ((m + 2 : ℕ) : ℝ) * T (Fin.cons u (fun _ => h')) =
                ∑ k : Fin (m + 2), T (Function.update (fun _ => h') k u) := by
            have hdW := hasDerivAt_W_G_dir G hh' u
            have hdir_val : (∑ e : Fin G.E,
                if hnl : ¬ G.IsLoop e then u e * W_G (contract G e hnl) (contractParam G e hnl h') else 0) =
                (1 / (Nat.factorial (m + 1) : ℝ)) * T (Fin.cons u (fun _ => h')) := by
              dsimp only [T]
              rw [chamberForm]
              simp only [hf, ite_true, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun e _ => ?_)
              by_cases hnl : ¬ G.IsLoop e
              · rw [dite_eq_left_of_eq_true (eq_true hnl), dite_eq_left_of_eq_true (eq_true hnl)]
                rw [W_G_eq_chamberPoly (d := m + 1) (contract G e hnl) (contract_n_eq G e hnl hdim)
                  (inChamber_contract G e hnl hh')]
                simp only [Fin.cons_zero, Fin.cons_succ]; ring
              · rw [dite_eq_right_of_eq_false (eq_false hnl), dite_eq_right_of_eq_false (eq_false hnl), mul_zero]
            rw [hdir_val] at hdW
            obtain ⟨δ, hδ, hball⟩ := inChamber_ball hh'
            let Umax : ℝ := 1 + ∑ e : Fin G.E, |u e|
            have hUmax : 0 < Umax := by
              have : 0 ≤ ∑ e : Fin G.E, |u e| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
              linarith
            have hloc : ∀ᶠ t : ℝ in nhds 0,
                W_G G (fun f => h' f + t * u f) =
                (1 / (Nat.factorial (m + 2) : ℝ)) * T (fun _ => h' + t • u) := by
              rw [Metric.eventually_nhds_iff]
              refine ⟨δ / Umax, by positivity, fun t ht => ?_⟩
              rw [Real.dist_eq, sub_zero] at ht
              have hC : InChamber G g (fun f => h' f + t * u f) := by
                apply hball (fun f => t * u f)
                intro f
                have hu_le : |u f| ≤ Umax := by
                  have := Finset.single_le_sum (f := fun j => |u j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ f)
                  linarith
                rw [abs_mul]
                have h1 : |t| * |u f| < (δ / Umax) * Umax :=
                  (mul_le_mul_of_nonneg_left hu_le (abs_nonneg t)).trans_lt
                    (mul_lt_mul_of_pos_right ht hUmax)
                have h2 : (δ / Umax) * Umax = δ := by field_simp [hUmax.ne']
                linarith
              have hpoly := W_G_eq_chamberPoly G hdim hC
              exact hpoly
            have hdP : HasDerivAt (fun t : ℝ => (1 / (Nat.factorial (m + 2) : ℝ)) * T (fun _ => h' + t • u))
                ((1 / (Nat.factorial (m + 2) : ℝ)) *
                  ∑ k : Fin (m + 2), T (Function.update (fun _ => h') k u)) 0 := by
              have h1 := hasDerivAt_multilinear_t T hT_add hT_smul Finset.univ (fun _ => h') (fun _ => u)
              simpa using h1.const_mul (1 / (Nat.factorial (m + 2) : ℝ))
            have hdW' := hdP.congr_of_eventuallyEq hloc
            have heq := hdW.unique hdW'
            have hfac_eq : (Nat.factorial (m + 2) : ℝ) = ((m + 2 : ℕ) : ℝ) * (Nat.factorial (m + 1) : ℝ) := by
              rw [Nat.factorial_succ]; push_cast; ring
            have hfac1 : (Nat.factorial (m + 1) : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.factorial_pos (m + 1)).ne'
            have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            rw [hfac_eq] at heq
            field_simp [hfac1, hm2] at heq
            linarith
          -- Step 2b: Apply `hfirst` at `h + s • v` (for small `s`) and differentiate at `s = 0`!
          have hsecond (a b : Fin G.E → ℝ) :
              ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * T (Fin.cons b (Fin.cons a (fun _ => h))) =
                ∑ k : Fin (m + 2), ∑ j ∈ Finset.univ.erase k,
                  T (Function.update (Function.update (fun _ => h) k b) j a) := by
            obtain ⟨δ, hδ, hball⟩ := inChamber_ball hh
            let Amax : ℝ := 1 + ∑ e : Fin G.E, |a e|
            have hAmax : 0 < Amax := by
              have : 0 ≤ ∑ e : Fin G.E, |a e| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
              linarith
            have hloc : ∀ᶠ s : ℝ in nhds 0,
                ((m + 2 : ℕ) : ℝ) * T (Fin.cons b (fun _ => h + s • a)) =
                ∑ k : Fin (m + 2), T (Function.update (fun _ => h + s • a) k b) := by
              rw [Metric.eventually_nhds_iff]
              refine ⟨δ / Amax, by positivity, fun s hs => ?_⟩
              rw [Real.dist_eq, sub_zero] at hs
              have hC : InChamber G g (h + s • a) := by
                have hball' := hball (fun f => s * a f) (fun f => by
                  have ha_le : |a f| ≤ Amax := by
                    have := Finset.single_le_sum (f := fun j => |a j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ f)
                    linarith
                  rw [abs_mul]
                  have h1 : |s| * |a f| < (δ / Amax) * Amax :=
                    (mul_le_mul_of_nonneg_left ha_le (abs_nonneg s)).trans_lt
                      (mul_lt_mul_of_pos_right hs hAmax)
                  have h2 : (δ / Amax) * Amax = δ := by field_simp [hAmax.ne']
                  linarith)
                exact hball'
              exact hfirst (h + s • a) hC b
            -- Derivative of LHS wrt `s` at `0`:
            have hdL : HasDerivAt (fun s : ℝ => ((m + 2 : ℕ) : ℝ) * T (Fin.cons b (fun _ => h + s • a)))
                (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * T (Fin.cons b (Fin.cons a (fun _ => h)))) 0 := by
              let T_b : (Fin (m + 1) → Fin G.E → ℝ) → ℝ := fun xs => T (Fin.cons b xs)
              have hTb_add : ∀ (xs : Fin (m + 1) → Fin G.E → ℝ) (k : Fin (m + 1)) (x y : Fin G.E → ℝ),
                  T_b (Function.update xs k (x + y)) = T_b (Function.update xs k x) + T_b (Function.update xs k y) := by
                intro xs k x y
                dsimp only [T_b]
                have hupd (z : Fin G.E → ℝ) :
                    Fin.cons (α := fun _ => Fin G.E → ℝ) b (Function.update xs k z) =
                    Function.update (Fin.cons (α := fun _ => Fin G.E → ℝ) b xs) k.succ z := by
                  funext i; refine Fin.cases ?_ ?_ i
                  · simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
                  · intro j; by_cases hjk : j = k
                    · subst hjk; simp
                    · simp [hjk, Fin.succ_inj]
                rw [hupd (x + y), hupd x, hupd y]; exact hT_add _ _ _ _
              have hTb_smul : ∀ (xs : Fin (m + 1) → Fin G.E → ℝ) (k : Fin (m + 1)) (c : ℝ) (x : Fin G.E → ℝ),
                  T_b (Function.update xs k (c • x)) = c * T_b (Function.update xs k x) := by
                intro xs k c x
                dsimp only [T_b]
                have hupd (z : Fin G.E → ℝ) :
                    Fin.cons (α := fun _ => Fin G.E → ℝ) b (Function.update xs k z) =
                    Function.update (Fin.cons (α := fun _ => Fin G.E → ℝ) b xs) k.succ z := by
                  funext i; refine Fin.cases ?_ ?_ i
                  · simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
                  · intro j; by_cases hjk : j = k
                    · subst hjk; simp
                    · simp [hjk, Fin.succ_inj]
                rw [hupd (c • x), hupd x]; exact hT_smul _ _ _ _
              have hd := (hasDerivAt_multilinear_t T_b hTb_add hTb_smul Finset.univ
                (fun _ => h) (fun _ => a)).const_mul ((m + 2 : ℕ) : ℝ)
              convert hd using 1
              · funext s; simp [T_b]
              · have hsum_b : ∑ k : Fin (m + 1), T_b (Function.update (fun _ => h) k a) =
                    ((m + 1 : ℕ) : ℝ) * T (Fin.cons b (Fin.cons a (fun _ => h))) := by
                  have hterm (k : Fin (m + 1)) :
                      T_b (Function.update (fun _ => h) k a) = T (Fin.cons b (Fin.cons a (fun _ => h))) := by
                    dsimp only [T_b]
                    have hcomp : Fin.cons (α := fun _ => Fin G.E → ℝ) b (Function.update (fun _ : Fin (m + 1) => h) k a) =
                        (Fin.cons (α := fun _ => Fin G.E → ℝ) b (Fin.cons a (fun _ => h))) ∘
                          liftPerm0 (Equiv.swap (0 : Fin (m + 1)) k) := by
                      funext i
                      refine Fin.cases ?_ ?_ i
                      · simp [liftPerm0]
                      · intro j
                        simp only [Function.comp_apply, Fin.cons_succ, liftPerm0, Equiv.coe_fn_mk, Fin.cases_succ]
                        by_cases hjk : j = k
                        · subst hjk; simp
                        · by_cases hj0 : j = 0
                          · subst hj0
                            have hne : k ≠ 0 := Ne.symm hjk
                            obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hne
                            simp [Function.update_of_ne hjk]
                          · have hne : Equiv.swap (0 : Fin (m + 1)) k j ≠ 0 := by
                              rw [Equiv.swap_apply_of_ne_of_ne hj0 hjk]; exact hj0
                            obtain ⟨r, hr⟩ := Fin.exists_succ_eq.mpr hne
                            simp only [Function.update_of_ne hjk, ← hr, Fin.cons_succ]
                    dsimp only [T]
                    rw [hcomp, htail]
                  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                rw [hsum_b]; ring
            -- Derivative of RHS wrt `s` at `0`:
            have hdR : HasDerivAt (fun s : ℝ => ∑ k : Fin (m + 2), T (Function.update (fun _ => h + s • a) k b))
                (∑ k : Fin (m + 2), ∑ j ∈ Finset.univ.erase k,
                  T (Function.update (Function.update (fun _ => h) k b) j a)) 0 := by
              have hterm (k : Fin (m + 2)) (_ : k ∈ (Finset.univ : Finset (Fin (m + 2)))) :
                  HasDerivAt (fun s : ℝ => T (Function.update (fun _ => h + s • a) k b))
                    (∑ j ∈ Finset.univ.erase k, T (Function.update (Function.update (fun _ => h) k b) j a)) 0 := by
                have hfun : (fun s : ℝ => T (Function.update (fun _ => h + s • a) k b)) =
                    (fun s : ℝ => T (fun i => if i ∈ Finset.univ.erase k then
                      Function.update (fun _ => h) k b i + s • a else Function.update (fun _ => h) k b i)) := by
                  funext s; congr 1; funext i
                  by_cases hik : i = k
                  · subst hik; simp
                  · simp [hik]
                rw [hfun]
                exact hasDerivAt_multilinear_t T hT_add hT_smul (Finset.univ.erase k)
                  (Function.update (fun _ => h) k b) (fun _ => a)
              exact HasDerivAt.fun_sum hterm
            exact (hdL.congr_of_eventuallyEq (hloc.mono (fun _ hs => hs.symm))).unique hdR
          have h1 := hsecond v w
          have h2 := hsecond w v
          have hcomm : (∑ k : Fin (m + 2), ∑ j ∈ Finset.univ.erase k,
              T (Function.update (Function.update (fun _ => h) k w) j v)) =
              ∑ k : Fin (m + 2), ∑ j ∈ Finset.univ.erase k,
                T (Function.update (Function.update (fun _ => h) k v) j w) := by
            have hrew (a b : Fin G.E → ℝ) :
                (∑ k : Fin (m + 2), ∑ j ∈ Finset.univ.erase k,
                  T (Function.update (Function.update (fun _ => h) k b) j a)) =
                ∑ k : Fin (m + 2), ∑ j : Fin (m + 2),
                  if j = k then 0 else T (Function.update (Function.update (fun _ => h) k b) j a) := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext j; simp [Finset.mem_erase]
            rw [hrew v w, hrew w v, Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
            by_cases hkj : k = j
            · subst hkj; simp
            · have hjk : j ≠ k := Ne.symm hkj
              simp only [hkj, hjk, ite_false]
              rw [Function.update_comm hjk]
          have hprod_eq : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * T (Fin.cons v (Fin.cons w (fun _ => h))) =
              ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * T (Fin.cons w (Fin.cons v (fun _ => h))) := by
            linarith [h1, h2, hcomm]
          have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
          exact mul_left_cancel₀ hpos.ne' hprod_eq
        -- Now polarize `D us = T (v, w, us) - T (w, v, us)` from the open ball around `g`!
        let D : (Fin m → Fin G.E → ℝ) → ℝ := fun us =>
          T (Fin.cons v (Fin.cons w us)) - T (Fin.cons w (Fin.cons v us))
        have hcons2_upd (a b : Fin G.E → ℝ) (xs : Fin m → Fin G.E → ℝ) (k : Fin m) (z : Fin G.E → ℝ) :
            Fin.cons (α := fun _ => Fin G.E → ℝ) a (Fin.cons b (Function.update xs k z)) =
            Function.update (Fin.cons (α := fun _ => Fin G.E → ℝ) a (Fin.cons b xs)) k.succ.succ z := by
          funext i
          refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
          · simp [Function.update_of_ne (Fin.succ_ne_zero _).symm]
          · have hne : (0 : Fin (m + 1)).succ ≠ k.succ.succ := by
              intro h; exact (Fin.succ_ne_zero k).symm (Fin.succ_injective _ h)
            simp only [Fin.cons_succ, Fin.cons_zero]
            rw [Function.update_of_ne hne, Fin.cons_succ, Fin.cons_zero]
          · intro r
            by_cases hrk : r = k
            · subst hrk; simp
            · simp [hrk, Fin.succ_inj]
        have hD_add : ∀ (xs : Fin m → Fin G.E → ℝ) (k : Fin m) (x y : Fin G.E → ℝ),
            D (Function.update xs k (x + y)) = D (Function.update xs k x) + D (Function.update xs k y) := by
          intro xs k x y; dsimp only [D, T]
          rw [hcons2_upd v w, hcons2_upd w v, hcons2_upd v w, hcons2_upd w v, hcons2_upd v w, hcons2_upd w v,
            hT_add, hT_add]; ring
        have hD_smul : ∀ (xs : Fin m → Fin G.E → ℝ) (k : Fin m) (c : ℝ) (x : Fin G.E → ℝ),
            D (Function.update xs k (c • x)) = c * D (Function.update xs k x) := by
          intro xs k c x; dsimp only [D, T]
          rw [hcons2_upd v w, hcons2_upd w v, hcons2_upd v w, hcons2_upd w v, hT_smul, hT_smul]; ring
        have hD_symm : ∀ (xs : Fin m → Fin G.E → ℝ) (τ : Equiv.Perm (Fin m)), D (xs ∘ τ) = D xs := by
          intro xs τ
          let τ' : Equiv.Perm (Fin (m + 1)) :=
            { toFun := Fin.cases (0 : Fin (m + 1)) (fun j => (τ j).succ)
              invFun := Fin.cases (0 : Fin (m + 1)) (fun j => (τ.symm j).succ)
              left_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp
              right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
          have hcomp (a b : Fin G.E → ℝ) :
              Fin.cons (α := fun _ => Fin G.E → ℝ) a (Fin.cons b (xs ∘ τ)) =
              (Fin.cons (α := fun _ => Fin G.E → ℝ) a (Fin.cons b xs)) ∘ liftPerm0 τ' := by
            funext i
            refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
            · simp [liftPerm0]
            · simp only [Function.comp_apply, liftPerm0, Equiv.coe_fn_mk, τ',
                Fin.cases_succ, Fin.cases_zero, Fin.cons_succ, Fin.cons_zero]
            · intro r; simp [liftPerm0, τ']
          dsimp only [D, T]
          rw [hcomp v w, hcomp w v, htail, htail]
        obtain ⟨δ, hδ, hball⟩ := inChamber_ball (inChamber_self hg)
        have hD_zero : ∀ h : Fin G.E → ℝ, (∀ e : Fin G.E, |h e - g e| < δ) → D (fun _ => h) = 0 := by
          intro h hh
          have hC : InChamber G g h := by
            simpa only [add_sub_cancel] using hball (fun e => h e - g e) hh
          dsimp only [D]
          rw [hdiag_eq h hC, sub_self]
        have h0 := multilinear_symm_zero_of_ball D hD_add hD_smul hD_symm hδ hD_zero us
        dsimp only [D] at h0
        linarith
      -- Step 3: Combine `htail` and `hswap01` via `perm_decomp_swap01`!
      have hswap01_perm (us : Fin (m + 2) → Fin G.E → ℝ) :
          chamberForm (m + 2) G hdim g (us ∘ Equiv.swap (0 : Fin (m + 2)) 1) =
          chamberForm (m + 2) G hdim g us := by
        have hus : us = Fin.cons (us 0) (Fin.cons (us 1) (fun j : Fin m => us j.succ.succ)) := by
          funext i
          refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i <;> simp
        have hsw : us ∘ Equiv.swap (0 : Fin (m + 2)) 1 =
            Fin.cons (us 1) (Fin.cons (us 0) (fun j : Fin m => us j.succ.succ)) := by
          funext i
          refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
          · simp
          · simp
          · intro r
            have hne0 : r.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
            have hne1 : r.succ.succ ≠ (1 : Fin (m + 2)) := by
              intro h; exact Fin.succ_ne_zero r (Fin.succ_injective _ h)
            simp [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        rw [hsw, hus]
        exact hswap01 (us 1) (us 0) (fun j => us j.succ.succ)
      rcases perm_decomp_swap01 σ with ⟨τ, hτ⟩ | ⟨τ₁, τ₂, hτ⟩
      · have hcomp : vs ∘ σ = vs ∘ liftPerm0 τ := funext (fun i => by simp [hτ i])
        rw [hcomp, htail]
      · have hcomp : vs ∘ σ =
            ((vs ∘ liftPerm0 τ₁) ∘ Equiv.swap (0 : Fin (m + 2)) 1) ∘ liftPerm0 τ₂ :=
          funext (fun i => by simp [hτ i])
        rw [hcomp, htail, hswap01_perm, htail]
    · rw [chamberForm_infeasible G hdim hf, chamberForm_infeasible G hdim hf]

/-- **Potential-translation invariance** of `chamberForm` in every slot `k`. -/
theorem chamberForm_add_diffOp_at {d : ℕ} (G : DiffGraph) (hdim : G.n = d)
    {g : Fin G.E → ℝ} (hg : IsGeneric G g) (vs : Fin d → Fin G.E → ℝ)
    (k : Fin d) (q : Fin G.n → ℝ) :
    chamberForm d G hdim g (Function.update vs k (fun e => vs k e + diffOp G e q)) =
      chamberForm d G hdim g vs := by
  by_cases hf : IsFeasibleChamber G g
  · let dq : Fin G.E → ℝ := fun e => diffOp G e q
    have hupd_eq : Function.update vs k (fun e => vs k e + diffOp G e q) =
        Function.update vs k (vs k + dq) := rfl
    rw [hupd_eq, chamberForm_add_at]
    have hvs_eq : Function.update vs k (vs k) = vs := Function.update_eq_self k vs
    rw [hvs_eq]
    suffices hzero : chamberForm d G hdim g (Function.update vs k dq) = 0 by linarith
    cases d with
    | zero => exact Fin.elim0 k
    | succ m =>
      -- Move slot `k` to slot `0` via `chamberForm_symm`
      have hmove : chamberForm (m + 1) G hdim g (Function.update vs k dq) =
          chamberForm (m + 1) G hdim g
            (Fin.cons dq (fun j : Fin m => (Function.update vs k dq ∘ Equiv.swap 0 k) j.succ)) := by
        have h1 := (chamberForm_symm G hdim hg (Function.update vs k dq) (Equiv.swap 0 k)).symm
        rw [h1]
        congr 1; funext i
        refine Fin.cases ?_ ?_ i <;> simp
      rw [hmove]
      let D : (Fin m → Fin G.E → ℝ) → ℝ := fun us => chamberForm (m + 1) G hdim g (Fin.cons dq us)
      have hD_add : ∀ (us : Fin m → Fin G.E → ℝ) (j : Fin m) (x y : Fin G.E → ℝ),
          D (Function.update us j (x + y)) = D (Function.update us j x) + D (Function.update us j y) := by
        intro us j x y; dsimp only [D]
        have hupd (z : Fin G.E → ℝ) :
            Fin.cons (α := fun _ => Fin G.E → ℝ) dq (Function.update us j z) =
            Function.update (Fin.cons (α := fun _ => Fin G.E → ℝ) dq us) j.succ z := by
          funext i; refine Fin.cases ?_ ?_ i
          · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · intro r; by_cases hrj : r = j
            · subst hrj; simp
            · simp [hrj, Fin.succ_inj]
        rw [hupd (x + y), hupd x, hupd y, chamberForm_add_at]
      have hD_smul : ∀ (us : Fin m → Fin G.E → ℝ) (j : Fin m) (c : ℝ) (x : Fin G.E → ℝ),
          D (Function.update us j (c • x)) = c * D (Function.update us j x) := by
        intro us j c x; dsimp only [D]
        have hupd (z : Fin G.E → ℝ) :
            Fin.cons (α := fun _ => Fin G.E → ℝ) dq (Function.update us j z) =
            Function.update (Fin.cons (α := fun _ => Fin G.E → ℝ) dq us) j.succ z := by
          funext i; refine Fin.cases ?_ ?_ i
          · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · intro r; by_cases hrj : r = j
            · subst hrj; simp
            · simp [hrj, Fin.succ_inj]
        rw [hupd (c • x), hupd x, chamberForm_smul_at]
      have hD_symm : ∀ (us : Fin m → Fin G.E → ℝ) (τ : Equiv.Perm (Fin m)), D (us ∘ τ) = D us := by
        intro us τ
        let τ' : Equiv.Perm (Fin (m + 1)) :=
          { toFun := Fin.cases 0 (fun j => (τ j).succ)
            invFun := Fin.cases 0 (fun j => (τ.symm j).succ)
            left_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp
            right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
        have hcomp : Fin.cons (α := fun _ => Fin G.E → ℝ) dq (us ∘ τ) =
            (Fin.cons (α := fun _ => Fin G.E → ℝ) dq us) ∘ τ' := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp [τ']
        dsimp only [D]; rw [hcomp, chamberForm_symm G hdim hg]
      obtain ⟨δ, hδ, hball⟩ := inChamber_ball (inChamber_self hg)
      have hD_zero : ∀ h : Fin G.E → ℝ, (∀ e : Fin G.E, |h e - g e| < δ) → D (fun _ => h) = 0 := by
        intro h hh
        have hC : InChamber G g h := by
          simpa only [add_sub_cancel] using hball (fun e => h e - g e) hh
        have hconst (t : ℝ) : chamberForm (m + 1) G hdim g (fun _ => h + t • dq) =
            chamberForm (m + 1) G hdim g (fun _ => h) := by
          have hC_t : InChamber G g (h + t • dq) := by
            have heq : h + t • dq = (fun e => h e + diffOp G e (fun i => t * q i)) := by
              funext e; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dq, diffOp]
              cases G.dst e <;> cases G.src e <;> (simp [evalVert]; try ring)
            rw [heq, inChamber_add_diffOp]
            exact hC
          have hW1 := W_G_eq_chamberPoly G hdim hC_t
          have hW2 := W_G_eq_chamberPoly G hdim hC
          have hWeq : W_G G (h + t • dq) = W_G G h := by
            have heq : h + t • dq = (fun e => h e + diffOp G e (fun i => t * q i)) := by
              funext e; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dq, diffOp]
              cases G.dst e <;> cases G.src e <;> (simp [evalVert]; try ring)
            rw [heq]; exact W_G_add_diffOp G h (fun i => t * q i)
          rw [hWeq, hW2] at hW1
          have hfac : (1 / (Nat.factorial (m + 1) : ℝ)) ≠ 0 := by
            exact one_div_ne_zero (by exact_mod_cast (Nat.factorial_pos (m + 1)).ne')
          exact mul_left_cancel₀ hfac hW1.symm
        have hd0 : HasDerivAt (fun t : ℝ => chamberForm (m + 1) G hdim g (fun _ => h + t • dq)) 0 0 := by
          simpa only [hconst] using hasDerivAt_const (0 : ℝ) (chamberForm (m + 1) G hdim g (fun _ => h))
        have hd1 : HasDerivAt (fun t : ℝ => chamberForm (m + 1) G hdim g (fun _ => h + t • dq))
            (∑ j : Fin (m + 1), chamberForm (m + 1) G hdim g (Function.update (fun _ => h) j dq)) 0 := by
          simpa using hasDerivAt_multilinear_t (chamberForm (m + 1) G hdim g)
            (chamberForm_add_at G hdim g) (chamberForm_smul_at G hdim g)
            Finset.univ (fun _ => h) (fun _ => dq)
        have hsum_eq : ∑ j : Fin (m + 1), chamberForm (m + 1) G hdim g (Function.update (fun _ => h) j dq) =
            ((m + 1 : ℕ) : ℝ) * D (fun _ => h) := by
          have hterm (j : Fin (m + 1)) :
              chamberForm (m + 1) G hdim g (Function.update (fun _ => h) j dq) = D (fun _ => h) := by
            have hcomp : Function.update (fun _ : Fin (m + 1) => h) j dq =
                (Fin.cons (α := fun _ => Fin G.E → ℝ) dq (fun _ => h)) ∘ Equiv.swap 0 j := by
              funext i
              by_cases hij : i = j
              · subst hij; simp
              · by_cases hi0 : i = 0
                · subst hi0
                  have hne : j ≠ 0 := Ne.symm hij
                  obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hne
                  simp [Function.update_of_ne hij]
                · have hne : Equiv.swap (0 : Fin (m + 1)) j i ≠ 0 := by
                    rw [Equiv.swap_apply_of_ne_of_ne hi0 hij]; exact hi0
                  obtain ⟨r, hr⟩ := Fin.exists_succ_eq.mpr hne
                  simp only [Function.comp_apply, Function.update_of_ne hij, ← hr, Fin.cons_succ]
            rw [hcomp, chamberForm_symm G hdim hg]
          simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have heq := hd1.unique hd0
        rw [hsum_eq] at heq
        exact (mul_eq_zero.mp heq).resolve_left (by positivity)
      exact multilinear_symm_zero_of_ball D hD_add hD_smul hD_symm hδ hD_zero _
  · rw [chamberForm_infeasible G hdim hf, chamberForm_infeasible G hdim hf]

/-! ### Part 4: Strict positivity of `chamberForm` on feasible chambers -/

/-- For any feasible chamber in dimension `G.n = d + 1`, there exists at least one nonloop edge `e`
whose contracted chamber is feasible (proven by ray-hitting from a strictly feasible potential). -/
lemma exists_feasible_nonloop_contraction {d : ℕ} (G : DiffGraph) (hdim : G.n = d + 1)
    {g : Fin G.E → ℝ} (hg : IsGeneric G g) (hf : IsFeasibleChamber G g) :
    ∃ (e : Fin G.E) (hnl : ¬ G.IsLoop e),
      IsFeasibleChamber (contract G e hnl) (contractParam G e hnl g) := by
  classical
  obtain ⟨z₀, hz₀⟩ := exists_strict_feasible_of_feasible (inChamber_self hg) hf
  let v₀ : Fin G.n := ⟨0, by omega⟩
  -- Find all edges entering `some v₀` from a different vertex: nonempty by `strongConn none (some v₀)`!
  let InEdges : Finset (Fin G.E) := Finset.univ.filter (fun f => G.dst f = some v₀ ∧ G.src f ≠ some v₀)
  have hIn_ne : InEdges.Nonempty := by
    obtain ⟨p, hp⟩ := G.strongConn none (some v₀)
    have hstep : ∀ {u w : Option (Fin G.n)} {q : List (Fin G.E)},
        IsDirPath G.src G.dst u w q → w = some v₀ → u ≠ some v₀ →
        ∃ f : Fin G.E, G.dst f = some v₀ ∧ G.src f ≠ some v₀ := by
      intro u w q hq hw hu
      induction hq with
      | nil _ => exact (hu hw).elim
      | @cons u w f r hsrc hr ih =>
        by_cases hd : G.dst f = some v₀
        · exact ⟨f, hd, hsrc.symm ▸ hu⟩
        · exact ih hw hd
    obtain ⟨f, hf1, hf2⟩ := hstep hp rfl (by simp)
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf1, hf2⟩⟩
  -- Pick `e ∈ InEdges` minimizing `g f - diffOp G f z₀ > 0`
  obtain ⟨e, he_mem, he_min⟩ := InEdges.exists_min_image (fun f => g f - diffOp G f z₀) hIn_ne
  have he_dst : G.dst e = some v₀ := (Finset.mem_filter.mp he_mem).2.1
  have he_src : G.src e ≠ some v₀ := (Finset.mem_filter.mp he_mem).2.2
  have hnl : ¬ G.IsLoop e := fun hl => he_src (hl.trans he_dst)
  let tstar : ℝ := g e - diffOp G e z₀
  have htstar_pos : 0 < tstar := by dsimp only [tstar]; linarith [hz₀ e]
  let zstar : Fin G.n → ℝ := fun i => z₀ i + if i = v₀ then tstar else 0
  have hzstar_e : diffOp G e zstar = g e := by
    unfold diffOp
    rw [he_dst]
    have hsrc_eq : evalVert zstar (G.src e) = evalVert z₀ (G.src e) := by
      cases hs : G.src e with
      | none => rfl
      | some i =>
        have hi : i ≠ v₀ := fun h => he_src (hs.trans (by rw [h]))
        simp [evalVert, zstar, hi]
    rw [hsrc_eq]
    have hdst_eq : evalVert zstar (some v₀) = z₀ v₀ + tstar := by simp [evalVert, zstar]
    rw [hdst_eq]
    have h1 : diffOp G e z₀ = z₀ v₀ - evalVert z₀ (G.src e) := by unfold diffOp; rw [he_dst]; rfl
    dsimp only [tstar]; rw [h1]; ring
  have hzstar_le (f : Fin G.E) : diffOp G f zstar ≤ g f := by
    have hev (u : Option (Fin G.n)) :
        evalVert zstar u = evalVert z₀ u + if u = some v₀ then tstar else 0 := by
      cases u with
      | none => simp [evalVert]
      | some i =>
        by_cases hi : i = v₀
        · subst hi; simp [evalVert, zstar]
        · simp [evalVert, zstar, hi]
    have hdiff : diffOp G f zstar = diffOp G f z₀ +
        ((if G.dst f = some v₀ then tstar else 0) - (if G.src f = some v₀ then tstar else 0)) := by
      unfold diffOp; rw [hev (G.dst f), hev (G.src f)]; ring
    rw [hdiff]
    by_cases hfd : G.dst f = some v₀
    · by_cases hfs : G.src f = some v₀
      · simp only [hfd, hfs, ite_true, sub_self, add_zero]; exact (hz₀ f).le
      · have hf_mem : f ∈ InEdges := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfd, hfs⟩
        have hle := he_min f hf_mem
        simp only [hfd, hfs, ite_true, ite_false, sub_zero]
        dsimp only [tstar]; linarith
    · simp only [hfd, ite_false, zero_sub]
      split_ifs <;> linarith [hz₀ f]
  -- Project `zstar` onto `contract G e hnl` to get a feasible potential for `contractParam G e hnl g`!
  let G' := contract G e hnl
  let z' : Fin G'.n → ℝ := fun i =>
    zstar (liftFree G e hnl i) -
    (if some (liftFree G e hnl i) = G.dst e then g e else 0) +
    (if (none : Option (Fin G.n)) = G.dst e then g e else 0)
  have hz'_eval (u : Option (Fin G.n)) :
      evalVert z' (projVert G e hnl u) +
        (if u = G.dst e then g e else 0) -
        (if (none : Option (Fin G.n)) = G.dst e then g e else 0) = evalVert zstar u := by
    have hcases := elimVert_cases G e hnl
    cases u with
    | none => simp [evalVert, projVert_none]
    | some v =>
      by_cases hv : v = elimVert G e hnl
      · subst hv
        rw [projVert_elimVert G e hnl]
        rcases hcases with ⟨hdst, hmt⟩ | ⟨hdst, hsrc, hmt⟩
        · rw [hmt]
          cases hsrc : G.src e with
          | none =>
            rw [projVert_none]; simp only [evalVert]
            unfold diffOp at hzstar_e; rw [hdst, hsrc] at hzstar_e
            simp only [evalVert, sub_zero] at hzstar_e
            simp [hdst, hzstar_e]
          | some i =>
            have hi : i ≠ elimVert G e hnl := fun h => hnl (hsrc.trans (h ▸ hdst.symm))
            have hp : projVert G e hnl (some i) = some (projFree' G e hnl i hi) := by
              simp [projVert, hi]
            rw [hp]; simp only [evalVert, z']
            rw [liftFree_projFree']
            unfold diffOp at hzstar_e; rw [hdst, hsrc] at hzstar_e
            simp only [evalVert] at hzstar_e
            have hne_i : (some i : Option (Fin G.n)) ≠ some (elimVert G e hnl) :=
              fun h => hi (Option.some.inj h)
            simp only [hdst, hne_i, ite_true, ite_false, reduceCtorEq]
            linarith
        · exfalso; rw [he_dst] at hdst; cases hdst
      · have hp : projVert G e hnl (some v) = some (projFree' G e hnl v hv) := by
          simp [projVert, hv]
        rw [hp]; simp only [evalVert, z']
        rw [liftFree_projFree']; ring
  have hz'_feas (f' : Fin G'.E) : diffOp G' f' z' ≤ contractParam G e hnl g f' := by
    have h1 := hzstar_le (liftEdge G e f')
    unfold diffOp at h1 ⊢
    rw [← hz'_eval (G.dst (liftEdge G e f')), ← hz'_eval (G.src (liftEdge G e f'))] at h1
    change evalVert z' (projVert G e hnl (G.dst (liftEdge G e f'))) -
        evalVert z' (projVert G e hnl (G.src (liftEdge G e f'))) ≤ _
    unfold contractParam
    dsimp only
    split_ifs at h1 ⊢ <;> linarith
  refine ⟨e, hnl, fun c' hdir => ?_⟩
  have hge0 : 0 ≤ circuitSum G' c' (contractParam G e hnl g) := by
    have hstep : ∀ w : List (Fin G'.E × Bool), (∀ s ∈ w, s.2 = true) →
        walkSum w (fun f' => diffOp G' f' z') ≤ walkSum w (contractParam G e hnl g) := by
      intro w hw
      induction w with
      | nil => simp [walkSum]
      | cons s t ih =>
        have hs := hw s (List.mem_cons_self ..)
        have ht : ∀ s' ∈ t, s'.2 = true := fun s' hs' => hw s' (List.mem_cons_of_mem _ hs')
        simp only [walkSum_cons, hs, ite_true]
        linarith [hz'_feas s.1, ih ht]
    have h0 := hstep c'.edges hdir
    have hdiff0 : walkSum c'.edges (fun f' => diffOp G' f' z') = 0 := circuitSum_diffOp G' c' z'
    change 0 ≤ walkSum c'.edges (contractParam G e hnl g)
    linarith [h0, hdiff0]
  have hne0 : circuitSum G' c' (contractParam G e hnl g) ≠ 0 :=
    isGeneric_contract G e hnl hg c'
  exact lt_of_le_of_ne hge0 hne0.symm

/-- **Strict positivity of `chamberForm`**: on a feasible chamber, `T_C(v_1, ..., v_d) > 0`
whenever every `v_i ∈ InChamber G g`. -/
theorem chamberForm_pos : ∀ {d : ℕ} (G : DiffGraph) (hdim : G.n = d)
    {g : Fin G.E → ℝ}, IsGeneric G g → IsFeasibleChamber G g →
    ∀ vs : Fin d → Fin G.E → ℝ, (∀ i : Fin d, InChamber G g (vs i)) →
      0 < chamberForm d G hdim g vs
  | 0, G, _, g, _, hf, _, _ => by simp [chamberForm, hf]
  | d + 1, G, hdim, g, hg, hf, vs, hvs => by
    -- Translate `vs 0` to strictly positive entries using `exists_strict_feasible_of_feasible`
    obtain ⟨z, hz⟩ := exists_strict_feasible_of_feasible (hvs 0) hf
    let v' : Fin G.E → ℝ := fun e => vs 0 e + diffOp G e (fun i => -z i)
    have hv'_pos (e : Fin G.E) : 0 < v' e := by
      have hneg : diffOp G e (fun i => -z i) = -diffOp G e z := by
        unfold diffOp; cases G.dst e <;> cases G.src e <;> (simp [evalVert]; try ring)
      dsimp only [v']; rw [hneg]; linarith [hz e]
    have htrans := chamberForm_add_diffOp_at G hdim hg vs 0 (fun i => -z i)
    rw [← htrans]
    simp only [chamberForm, hf, ite_true]
    have hterm_nn (e : Fin G.E) (_ : e ∈ (Finset.univ : Finset (Fin G.E))) :
        0 ≤ (if hnl : ¬ G.IsLoop e then
          Function.update vs 0 v' 0 e * chamberForm d (contract G e hnl) (by dsimp [contract]; omega)
            (contractParam G e hnl g) (fun i => contractParam G e hnl (Function.update vs 0 v' i.succ))
          else 0) := by
      by_cases hnl : ¬ G.IsLoop e
      · rw [dite_eq_left_of_eq_true (eq_true hnl)]
        simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
        by_cases hfe : IsFeasibleChamber (contract G e hnl) (contractParam G e hnl g)
        · have hpos := chamberForm_pos (contract G e hnl) (by dsimp [contract]; omega)
            (isGeneric_contract G e hnl hg) hfe
            (fun i => contractParam G e hnl (vs i.succ))
            (fun i => inChamber_contract G e hnl (hvs i.succ))
          exact mul_nonneg (hv'_pos e).le hpos.le
        · rw [chamberForm_infeasible _ _ hfe, mul_zero]
      · rw [dite_eq_right_of_eq_false (eq_false hnl)]
    obtain ⟨e₀, hnl₀, hfe₀⟩ := exists_feasible_nonloop_contraction G hdim hg hf
    have he₀_pos : 0 < (if hnl : ¬ G.IsLoop e₀ then
        Function.update vs 0 v' 0 e₀ * chamberForm d (contract G e₀ hnl) (by dsimp [contract]; omega)
          (contractParam G e₀ hnl g) (fun i => contractParam G e₀ hnl (Function.update vs 0 v' i.succ))
        else 0) := by
      rw [dite_eq_left_of_eq_true (eq_true hnl₀)]
      simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
      have hpos := chamberForm_pos (contract G e₀ hnl₀) (by dsimp [contract]; omega)
        (isGeneric_contract G e₀ hnl₀ hg) hfe₀
        (fun i => contractParam G e₀ hnl₀ (vs i.succ))
        (fun i => inChamber_contract G e₀ hnl₀ (hvs i.succ))
      exact mul_pos (hv'_pos e₀) hpos
    exact lt_of_lt_of_le he₀_pos (Finset.single_le_sum hterm_nn (Finset.mem_univ e₀))

/-! ### Part 5: Chamber mixed-Hessian matrix and hyperbolic signature induction -/

/-- The `E × E` symmetric matrix `M_{ef} = T_C(b_e, b_f, v_1, ..., v_d)` (equation `(7)`). -/
noncomputable def chamberMatrix (d : ℕ) (G : DiffGraph) (hdim : G.n = d + 2)
    (g : Fin G.E → ℝ) (vs : Fin d → Fin G.E → ℝ) : Matrix (Fin G.E) (Fin G.E) ℝ :=
  fun e f => chamberForm (d + 2) G hdim g
    (Fin.cons (Pi.single e (1 : ℝ)) (Fin.cons (Pi.single f (1 : ℝ)) vs))

lemma chamberMatrix_isSymm {d : ℕ} (G : DiffGraph) (hdim : G.n = d + 2)
    {g : Fin G.E → ℝ} (hg : IsGeneric G g) (vs : Fin d → Fin G.E → ℝ) :
    (chamberMatrix d G hdim g vs).IsSymm := by
  ext e f
  simp only [Matrix.transpose_apply, chamberMatrix]
  have hcomp : Fin.cons (α := fun _ => Fin G.E → ℝ) (Pi.single f 1) (Fin.cons (Pi.single e 1) vs) =
      (Fin.cons (α := fun _ => Fin G.E → ℝ) (Pi.single e 1) (Fin.cons (Pi.single f 1) vs)) ∘
        Equiv.swap (0 : Fin (d + 2)) 1 := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
    · simp
    · simp
    · intro r
      have h0 : r.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
      have h1 : r.succ.succ ≠ (1 : Fin (d + 2)) := fun h => Fin.succ_ne_zero r (Fin.succ_injective _ h)
      simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  rw [hcomp, chamberForm_symm G hdim hg]

lemma chamberMatrix_quad {d : ℕ} (G : DiffGraph) (hdim : G.n = d + 2)
    (g : Fin G.E → ℝ) (vs : Fin d → Fin G.E → ℝ) (x y : Fin G.E → ℝ) :
    dotProduct x ((chamberMatrix d G hdim g vs).mulVec y) =
      chamberForm (d + 2) G hdim g (Fin.cons x (Fin.cons y vs)) := by
  -- Expand `x = ∑ e, x e • Pi.single e 1` and `y = ∑ f, y f • Pi.single f 1` via multilinearity
  have hexpand_linear : ∀ (F : (Fin G.E → ℝ) → ℝ),
      (∀ a b, F (a + b) = F a + F b) → (∀ c a, F (c • a) = c * F a) →
      ∀ u : Fin G.E → ℝ, F u = ∑ e : Fin G.E, u e * F (Pi.single e 1) := by
    intro F hFadd hFsmul u
    have hu : u = ∑ e : Fin G.E, u e • Pi.single e (1 : ℝ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    have hsum : ∀ S : Finset (Fin G.E),
        F (∑ e ∈ S, u e • Pi.single e (1 : ℝ)) = ∑ e ∈ S, u e * F (Pi.single e 1) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        have h0 : F 0 = 0 := by have := hFsmul 0 0; simpa using this
        simpa using h0
      | @insert e S he ih =>
        rw [Finset.sum_insert he, hFadd, hFsmul, ih, Finset.sum_insert he]
    conv_lhs => rw [hu]
    exact hsum Finset.univ
  have hL1 (y' : Fin G.E → ℝ) :
      chamberForm (d + 2) G hdim g (Fin.cons x (Fin.cons y' vs)) =
        ∑ e : Fin G.E, x e * chamberForm (d + 2) G hdim g (Fin.cons (Pi.single e 1) (Fin.cons y' vs)) := by
    apply hexpand_linear (fun u => chamberForm (d + 2) G hdim g (Fin.cons u (Fin.cons y' vs)))
    · intro a b
      have hupd (z : Fin G.E → ℝ) :
          Fin.cons (α := fun _ => Fin G.E → ℝ) z (Fin.cons y' vs) =
          Function.update (Fin.cons (α := fun _ => Fin G.E → ℝ) 0 (Fin.cons y' vs)) 0 z := by
        funext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [hupd (a + b), hupd a, hupd b, chamberForm_add_at]
    · intro c a
      have hupd (z : Fin G.E → ℝ) :
          Fin.cons (α := fun _ => Fin G.E → ℝ) z (Fin.cons y' vs) =
          Function.update (Fin.cons (α := fun _ => Fin G.E → ℝ) 0 (Fin.cons y' vs)) 0 z := by
        funext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [hupd (c • a), hupd a, chamberForm_smul_at]
  have hL2 (e : Fin G.E) :
      chamberForm (d + 2) G hdim g (Fin.cons (Pi.single e 1) (Fin.cons y vs)) =
        ∑ f : Fin G.E, y f * chamberMatrix d G hdim g vs e f := by
    apply hexpand_linear (fun u => chamberForm (d + 2) G hdim g (Fin.cons (Pi.single e 1) (Fin.cons u vs)))
    · intro a b
      have hupd (z : Fin G.E → ℝ) :
          Fin.cons (α := fun _ => Fin G.E → ℝ) (Pi.single e 1) (Fin.cons z vs) =
          Function.update (Fin.cons (α := fun _ => Fin G.E → ℝ) (Pi.single e 1) (Fin.cons 0 vs)) 1 z := by
        funext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
        · simp
        · simp
        · intro r
          have h1 : r.succ.succ ≠ (1 : Fin (d + 2)) := fun h => Fin.succ_ne_zero r (Fin.succ_injective _ h)
          simp [h1]
      rw [hupd (a + b), hupd a, hupd b, chamberForm_add_at]
    · intro c a
      have hupd (z : Fin G.E → ℝ) :
          Fin.cons (α := fun _ => Fin G.E → ℝ) (Pi.single e 1) (Fin.cons z vs) =
          Function.update (Fin.cons (α := fun _ => Fin G.E → ℝ) (Pi.single e 1) (Fin.cons 0 vs)) 1 z := by
        funext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
        · simp
        · simp
        · intro r
          have h1 : r.succ.succ ≠ (1 : Fin (d + 2)) := fun h => Fin.succ_ne_zero r (Fin.succ_injective _ h)
          simp [h1]
      rw [hupd (c • a), hupd a, chamberForm_smul_at]
  rw [hL1 y]
  simp only [hL2, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun f _ => by ring))

/-- **Unmixed hyperbolicity (all dimensions `d + 2 ≥ 2`)**: at any `h ∈ InChamber G g`,
`chamberMatrix d G hdim g (fun _ => h)` is hyperbolic (derived directly from midpoint log-concavity `(2)`). -/
lemma chamberMatrix_unmixed_hyperbolic {d : ℕ} (G : DiffGraph) (hdim : G.n = d + 2)
    {g h : Fin G.E → ℝ} (hg : IsGeneric G g) (hf : IsFeasibleChamber G g) (hh : InChamber G g h) :
    IsHyperbolic (chamberMatrix d G hdim g (fun _ => h)) := by
  let T := chamberForm (d + 2) G hdim g
  let L : (Fin G.E → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => T (Fin.cons z (fun _ => h))
      map_add' := fun a b => by
        have hupd (z : Fin G.E → ℝ) :
            Fin.cons (α := fun _ => Fin G.E → ℝ) z (fun _ : Fin (d + 1) => h) =
            Function.update (fun _ : Fin (d + 2) => h) 0 z := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp
        dsimp only [T]
        rw [hupd (a + b), hupd a, hupd b, chamberForm_add_at]
      map_smul' := fun c a => by
        have hupd (z : Fin G.E → ℝ) :
            Fin.cons (α := fun _ => Fin G.E → ℝ) z (fun _ : Fin (d + 1) => h) =
            Function.update (fun _ : Fin (d + 2) => h) 0 z := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp
        dsimp only [T]
        rw [hupd (c • a), hupd a, chamberForm_smul_at]; simp }
  apply isHyperbolic_of_nonpos_on_ker (chamberMatrix_isSymm G hdim hg _) L
  intro z hLz
  rw [chamberMatrix_quad]
  -- Expand `P(t) = T(h + t • z, ..., h + t • z) = a0 + a2 * t^2 + t^3 * R(t)` where `a1 = 0`!
  let a0 : ℝ := T (fun _ => h)
  let a2 : ℝ := (((d + 2) * (d + 1) : ℕ) : ℝ) / 2 * T (Fin.cons z (Fin.cons z (fun _ => h)))
  have ha0_pos : 0 < a0 := chamberForm_pos G hdim hg hf (fun _ => h) (fun _ => hh)
  have hterm_card (S : Finset (Fin (d + 2))) :
      (S.card = 0 → T (fun i => if i ∈ S then z else h) = a0) ∧
      (S.card = 1 → T (fun i => if i ∈ S then z else h) = 0) ∧
      (S.card = 2 → T (fun i => if i ∈ S then z else h) = T (Fin.cons z (Fin.cons z (fun _ => h)))) := by
    refine ⟨?_, ?_, ?_⟩
    · intro h0; rw [Finset.card_eq_zero.mp h0]; simp [a0]
    · intro h1
      rcases Finset.card_eq_one.mp h1 with ⟨k, rfl⟩
      have hcomp : (fun i : Fin (d + 2) => if i ∈ ({k} : Finset (Fin (d + 2))) then z else h) =
          (Fin.cons (α := fun _ => Fin G.E → ℝ) z (fun _ => h)) ∘ Equiv.swap 0 k := by
        funext i
        by_cases hik : i = k
        · subst hik; simp
        · by_cases hi0 : i = 0
          · subst hi0
            obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr (Ne.symm hik)
            simp [Ne.symm (Fin.succ_ne_zero r)]
          · have hne : Equiv.swap (0 : Fin (d + 2)) k i ≠ 0 := by
              rw [Equiv.swap_apply_of_ne_of_ne hi0 hik]; exact hi0
            obtain ⟨r, hr⟩ := Fin.exists_succ_eq.mpr hne
            simp only [Function.comp_apply, Finset.mem_singleton, hik, ite_false, ← hr, Fin.cons_succ]
      dsimp only [T]
      rw [hcomp, chamberForm_symm G hdim hg]
      exact hLz
    · intro h2
      rcases Finset.card_eq_two.mp h2 with ⟨k₁, k₂, hne, rfl⟩
      -- Construct permutation mapping `{0, 1} ↔ {k₁, k₂}`
      let σ₁ : Equiv.Perm (Fin (d + 2)) := Equiv.swap 0 k₁
      let k₂' : Fin (d + 2) := σ₁ k₂
      have hk₂'0 : k₂' ≠ 0 := by
        dsimp only [k₂', σ₁]
        intro h; exact hne (σ₁.injective (h.trans (Equiv.swap_apply_right 0 k₁).symm)).symm
      let σ : Equiv.Perm (Fin (d + 2)) := σ₁.trans (Equiv.swap 1 k₂')
      have hσ_iff (i : Fin (d + 2)) : σ i = 0 ∨ σ i = 1 ↔ i = k₁ ∨ i = k₂ := by
        dsimp only [σ, k₂', σ₁]
        have h0ne1 : (0 : Fin (d + 2)) ≠ 1 := by
          intro h; exact absurd (congrArg Fin.val h) (by simp)
        constructor
        · rintro (h | h)
          · left
            have h1 : Equiv.swap 0 k₁ i = 0 := by
              have hsw0 : Equiv.swap (1 : Fin (d + 2)) (Equiv.swap 0 k₁ k₂) 0 = 0 :=
                Equiv.swap_apply_of_ne_of_ne h0ne1 (Ne.symm hk₂'0)
              exact (Equiv.swap 1 (Equiv.swap 0 k₁ k₂)).injective (h.trans hsw0.symm)
            exact (Equiv.swap 0 k₁).injective (h1.trans (Equiv.swap_apply_right 0 k₁).symm)
          · right
            have h1 : Equiv.swap 0 k₁ i = Equiv.swap 0 k₁ k₂ :=
              (Equiv.swap 1 (Equiv.swap 0 k₁ k₂)).injective (h.trans (Equiv.swap_apply_right 1 _).symm)
            exact (Equiv.swap 0 k₁).injective h1
        · rintro (rfl | rfl)
          · left
            simp only [Equiv.trans_apply, Equiv.swap_apply_right]
            exact Equiv.swap_apply_of_ne_of_ne h0ne1 (Ne.symm hk₂'0)
          · right
            simp only [Equiv.trans_apply, Equiv.swap_apply_right]
      have hcomp : (fun i : Fin (d + 2) => if i ∈ ({k₁, k₂} : Finset (Fin (d + 2))) then z else h) =
          (Fin.cons (α := fun _ => Fin G.E → ℝ) z (Fin.cons z (fun _ => h))) ∘ σ := by
        funext i
        simp only [Function.comp_apply, Finset.mem_insert, Finset.mem_singleton]
        by_cases hmem : i = k₁ ∨ i = k₂
        · simp only [hmem, ite_true]
          rcases (hσ_iff i).mpr hmem with h0 | h1
          · rw [h0]; simp
          · rw [h1]; simp
        · simp only [hmem, ite_false]
          have hnot : ¬ (σ i = 0 ∨ σ i = 1) := mt (hσ_iff i).mp hmem
          push Not at hnot
          obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hnot.1
          have hj0 : j ≠ 0 := fun h0 => hnot.2 (by rw [← hj, h0]; rfl)
          obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hj0
          rw [← hj]; simp
      dsimp only [T]
      rw [hcomp, chamberForm_symm G hdim hg]
  let R (t : ℝ) : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (d + 2)) => 3 ≤ S.card),
    t ^ (S.card - 3) * T (fun i => if i ∈ S then z else h)
  have hP_exp (t : ℝ) : T (fun _ => h + t • z) = a0 + a2 * t ^ 2 + t ^ 3 * R t := by
    have h1 := multilinear_expand_t T (chamberForm_add_at G hdim g) (chamberForm_smul_at G hdim g)
      Finset.univ (fun _ => h) (fun _ => z) t
    simp only [Finset.mem_univ, ite_true, Finset.powerset_univ] at h1
    rw [h1]
    -- Partition `Finset.univ` by `S.card = 0`, `= 1`, `= 2`, `≥ 3`
    let S0 := Finset.univ.filter (fun S : Finset (Fin (d + 2)) => S.card = 0)
    let S1 := Finset.univ.filter (fun S : Finset (Fin (d + 2)) => S.card = 1)
    let S2 := Finset.univ.filter (fun S : Finset (Fin (d + 2)) => S.card = 2)
    let S3 := Finset.univ.filter (fun S : Finset (Fin (d + 2)) => 3 ≤ S.card)
    have hpart : (Finset.univ : Finset (Finset (Fin (d + 2)))) = S0 ∪ S1 ∪ S2 ∪ S3 := by
      ext S
      simp only [S0, S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ 3 ≤ S.card := by omega
      tauto
    have hdisj01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hdisj012 : Disjoint (S0 ∪ S1) S2 :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega),
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
    have hdisj0123 : Disjoint (S0 ∪ S1 ∪ S2) S3 :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega),
         Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩,
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
    rw [hpart, Finset.sum_union hdisj0123, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
    have hsum0 : ∑ S ∈ S0, t ^ S.card * T (fun i => if i ∈ S then z else h) = a0 := by
      have hS0_eq : S0 = {∅} := by ext S; simp [S0]
      rw [hS0_eq, Finset.sum_singleton]; simp [a0]
    have hsum1 : ∑ S ∈ S1, t ^ S.card * T (fun i => if i ∈ S then z else h) = 0 :=
      Finset.sum_eq_zero (fun S hS => by
        rw [(hterm_card S).2.1 (Finset.mem_filter.mp hS).2, mul_zero])
    have hsum2 : ∑ S ∈ S2, t ^ S.card * T (fun i => if i ∈ S then z else h) = a2 * t ^ 2 := by
      have hcongr : ∑ S ∈ S2, t ^ S.card * T (fun i => if i ∈ S then z else h) =
          ∑ _S ∈ S2, t ^ 2 * T (Fin.cons z (Fin.cons z (fun _ => h))) :=
        Finset.sum_congr rfl (fun S hS => by
          have hc := (Finset.mem_filter.mp hS).2
          rw [hc, (hterm_card S).2.2 hc])
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hS2_card : S2.card = Nat.choose (d + 2) 2 := by
        have hrew : S2 = (Finset.univ : Finset (Fin (d + 2))).powersetCard 2 := by
          ext S; simp [S2, Finset.mem_powersetCard]
        rw [hrew, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hch2 : (Nat.choose (d + 2) 2 : ℝ) = (((d + 2) * (d + 1) : ℕ) : ℝ) / 2 := by
        have hnat := Nat.choose_two_right (d + 2)
        have h2 : Nat.choose (d + 2) 2 * 2 = (d + 2) * (d + 1) := by
          have hsub : d + 2 - 1 = d + 1 := rfl
          rw [hnat]
          simpa only [hsub] using Nat.div_mul_cancel (Nat.even_mul_pred_self (d + 2)).two_dvd
        have h2R : (Nat.choose (d + 2) 2 : ℝ) * 2 = (((d + 2) * (d + 1) : ℕ) : ℝ) := by exact_mod_cast h2
        linarith
      rw [hS2_card, hch2]; dsimp only [a2]; ring
    have hsum3 : ∑ S ∈ S3, t ^ S.card * T (fun i => if i ∈ S then z else h) = t ^ 3 * R t := by
      dsimp only [R]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      have h3 : 3 ≤ S.card := (Finset.mem_filter.mp hS).2
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h3]
    rw [hsum0, hsum1, hsum2, hsum3, add_zero]
  -- Apply `W_G_midpoint_log_concave` at `h + t • z` and `h - t • z` for small `t > 0`!
  obtain ⟨δ, hδ, hball⟩ := inChamber_ball hh
  let Zmax : ℝ := 1 + ∑ e : Fin G.E, |z e|
  have hZmax : 0 < Zmax := by
    have : 0 ≤ ∑ e : Fin G.E, |z e| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hsmall_le : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      2 * a0 * a2 + t * (a2 ^ 2 * t + a0 * (R t - R (-t)) + a2 * t ^ 2 * (R t - R (-t)) - t ^ 3 * R t * R (-t)) ≤ 0 := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ / Zmax, by positivity, fun t ht htpos => ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    have ht_pos : 0 < t := htpos
    have hC_plus : InChamber G g (h + t • z) := hball (fun e => t * z e) (fun e => by
      have hz_le : |z e| ≤ Zmax := by
        have := Finset.single_le_sum (f := fun j => |z j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e)
        linarith
      rw [abs_mul]
      have h1 : |t| * |z e| < (δ / Zmax) * Zmax :=
        (mul_le_mul_of_nonneg_left hz_le (abs_nonneg t)).trans_lt (mul_lt_mul_of_pos_right ht hZmax)
      have h2 : (δ / Zmax) * Zmax = δ := by field_simp [hZmax.ne']
      linarith)
    have hC_minus : InChamber G g (h + (-t) • z) := hball (fun e => (-t) * z e) (fun e => by
      have hz_le : |z e| ≤ Zmax := by
        have := Finset.single_le_sum (f := fun j => |z j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e)
        linarith
      rw [abs_mul, abs_neg]
      have h1 : |t| * |z e| < (δ / Zmax) * Zmax :=
        (mul_le_mul_of_nonneg_left hz_le (abs_nonneg t)).trans_lt (mul_lt_mul_of_pos_right ht hZmax)
      have h2 : (δ / Zmax) * Zmax = δ := by field_simp [hZmax.ne']
      linarith)
    have hmid := W_G_midpoint_log_concave G (h + t • z) (h + (-t) • z)
    have hmid_arg : (fun e => ((h + t • z) e + (h + (-t) • z) e) / 2) = h := by
      funext e; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hmid_arg, W_G_eq_chamberPoly G hdim hC_plus, W_G_eq_chamberPoly G hdim hC_minus,
      W_G_eq_chamberPoly G hdim hh] at hmid
    have hfac_pos : (0 : ℝ) < (1 / (Nat.factorial (d + 2) : ℝ)) ^ 2 :=
      sq_pos_of_pos (one_div_pos.mpr (by exact_mod_cast Nat.factorial_pos (d + 2)))
    have hT_mid : T (fun _ => h + t • z) * T (fun _ => h + (-t) • z) ≤ a0 ^ 2 := by
      have hrew1 : ((1 / (Nat.factorial (d + 2) : ℝ)) * T (fun _ => h + t • z)) *
          ((1 / (Nat.factorial (d + 2) : ℝ)) * T (fun _ => h + (-t) • z)) =
          (1 / (Nat.factorial (d + 2) : ℝ)) ^ 2 * (T (fun _ => h + t • z) * T (fun _ => h + (-t) • z)) := by ring
      have hrew2 : ((1 / (Nat.factorial (d + 2) : ℝ)) * a0) ^ 2 =
          (1 / (Nat.factorial (d + 2) : ℝ)) ^ 2 * a0 ^ 2 := by ring
      rw [hrew1, hrew2] at hmid
      exact le_of_mul_le_mul_left hmid hfac_pos
    rw [hP_exp t, hP_exp (-t)] at hT_mid
    have halg : (a0 + a2 * t ^ 2 + t ^ 3 * R t) * (a0 + a2 * (-t) ^ 2 + (-t) ^ 3 * R (-t)) - a0 ^ 2 =
        t ^ 2 * (2 * a0 * a2 + t * (a2 ^ 2 * t + a0 * (R t - R (-t)) +
          a2 * t ^ 2 * (R t - R (-t)) - t ^ 3 * R t * R (-t))) := by ring
    have hle0 : t ^ 2 * (2 * a0 * a2 + t * (a2 ^ 2 * t + a0 * (R t - R (-t)) +
        a2 * t ^ 2 * (R t - R (-t)) - t ^ 3 * R t * R (-t))) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hle0 (sq_pos_of_pos ht_pos)
  have hR_cont : Continuous R := by
    apply continuous_finsetSum
    intro S _
    exact (continuous_pow (S.card - 3)).mul continuous_const
  have hlim_tend : Tendsto (fun t : ℝ =>
      2 * a0 * a2 + t * (a2 ^ 2 * t + a0 * (R t - R (-t)) + a2 * t ^ 2 * (R t - R (-t)) - t ^ 3 * R t * R (-t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * a0 * a2)) := by
    have hcont : Continuous (fun t : ℝ =>
        2 * a0 * a2 + t * (a2 ^ 2 * t + a0 * (R t - R (-t)) + a2 * t ^ 2 * (R t - R (-t)) - t ^ 3 * R t * R (-t))) := by
      fun_prop
    have h0 : Tendsto (fun t : ℝ =>
        2 * a0 * a2 + t * (a2 ^ 2 * t + a0 * (R t - R (-t)) + a2 * t ^ 2 * (R t - R (-t)) - t ^ 3 * R t * R (-t)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (2 * a0 * a2 + 0 * (a2 ^ 2 * 0 + a0 * (R 0 - R (-0)) + a2 * 0 ^ 2 * (R 0 - R (-0)) - 0 ^ 3 * R 0 * R (-0)))) :=
      hcont.continuousWithinAt
    have hval : 2 * a0 * a2 + 0 * (a2 ^ 2 * 0 + a0 * (R 0 - R (-0)) + a2 * 0 ^ 2 * (R 0 - R (-0)) - 0 ^ 3 * R 0 * R (-0)) =
        2 * a0 * a2 := by ring
    rwa [hval] at h0
  have ha0a2 : 2 * a0 * a2 ≤ 0 := le_of_tendsto hlim_tend hsmall_le
  have ha2_le : a2 ≤ 0 := by nlinarith
  have hcoeff_pos : (0 : ℝ) < (((d + 2) * (d + 1) : ℕ) : ℝ) / 2 := by positivity
  dsimp only [a2] at ha2_le
  nlinarith

/-- Pullback of a symmetric hyperbolic matrix along a linear map is symmetric hyperbolic. -/
private lemma isHyperbolic_pullback {E E' : ℕ} (M' : Matrix (Fin E') (Fin E') ℝ)
    (L : (Fin E → ℝ) →ₗ[ℝ] (Fin E' → ℝ)) (hHyp' : IsHyperbolic M') :
    let M : Matrix (Fin E) (Fin E) ℝ := fun i j => dotProduct (L (Pi.single i 1)) (M'.mulVec (L (Pi.single j 1)))
    (∀ x y : Fin E → ℝ, dotProduct x (M.mulVec y) = dotProduct (L x) (M'.mulVec (L y))) ∧
    IsHyperbolic M := by
  intro M
  have hquad (x y : Fin E → ℝ) : dotProduct x (M.mulVec y) = dotProduct (L x) (M'.mulVec (L y)) := by
    have hx : x = ∑ i : Fin E, x i • Pi.single i (1 : ℝ) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    have hy : y = ∑ j : Fin E, y j • Pi.single j (1 : ℝ) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    have hLx : L x = ∑ i : Fin E, x i • L (Pi.single i 1) := by
      conv_lhs => rw [hx]
      rw [map_sum]; refine Finset.sum_congr rfl (fun i _ => by rw [map_smul])
    have hLy : L y = ∑ j : Fin E, y j • L (Pi.single j 1) := by
      conv_lhs => rw [hy]
      rw [map_sum]; refine Finset.sum_congr rfl (fun j _ => by rw [map_smul])
    rw [hLx, hLy, Matrix.mulVec_sum, dotProduct_sum]
    simp only [sum_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, M]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  refine ⟨hquad, fun v hv z horth => ?_⟩
  rw [hquad] at hv horth ⊢
  exact hHyp' (L v) hv (L z) horth

/-- **Main Mixed-Hyperbolicity Theorem (equation `(7)` for all `d` and all chamber directions)**:
For every `G` with `G.n = d + 2`, feasible generic `g`, and `vs : Fin d → Fin G.E → ℝ` all in
`InChamber G g`, the symmetric matrix `chamberMatrix d G hdim g vs` is hyperbolic! -/
theorem chamberMatrix_hyperbolic : ∀ {d : ℕ} (G : DiffGraph) (hdim : G.n = d + 2)
    {g : Fin G.E → ℝ}, IsGeneric G g → IsFeasibleChamber G g →
    ∀ vs : Fin d → Fin G.E → ℝ, (∀ i : Fin d, InChamber G g (vs i)) →
      IsHyperbolic (chamberMatrix d G hdim g vs)
  | 0, G, hdim, g, hg, hf, vs, _ => by
    have hvs : vs = (fun _ => g) := funext (fun i => Fin.elim0 i)
    rw [hvs]
    exact chamberMatrix_unmixed_hyperbolic G hdim hg hf (inChamber_self hg)
  | k + 1, G, hdim, g, hg, hf, vs, hvs => by
    -- Single-slot replacement lemma: replacing slot 0 along a segment in `InChamber G g` preserves hyperbolicity!
    have hreplace_slot0 (v₀ v₁ : Fin G.E → ℝ) (hv₀ : InChamber G g v₀) (hv₁ : InChamber G g v₁)
        (vrest : Fin k → Fin G.E → ℝ) (hvrest : ∀ j : Fin k, InChamber G g (vrest j))
        (hHyp0 : IsHyperbolic (chamberMatrix (k + 1) G hdim g (Fin.cons v₀ vrest))) :
        IsHyperbolic (chamberMatrix (k + 1) G hdim g (Fin.cons v₁ vrest)) := by
      let vPath (t : ℝ) : Fin G.E → ℝ := fun e => (1 - t) * v₀ e + t * v₁ e
      let M (t : ℝ) : Matrix (Fin G.E) (Fin G.E) ℝ :=
        chamberMatrix (k + 1) G hdim g (Fin.cons (vPath t) vrest)
      -- Define pullback matrices `H e` independent of `t`!
      let H (e : Fin G.E) : Matrix (Fin G.E) (Fin G.E) ℝ :=
        if hnl : ¬ G.IsLoop e then
          if _hfe : IsFeasibleChamber (contract G e hnl) (contractParam G e hnl g) then
            Matrix.of fun a b => chamberForm (k + 2) (contract G e hnl) (contract_n_eq G e hnl hdim)
              (contractParam G e hnl g)
              (Fin.cons (contractParam G e hnl (Pi.single a 1))
                (Fin.cons (contractParam G e hnl (Pi.single b 1))
                  (fun j => contractParam G e hnl (vrest j))))
          else 0
        else 0
      have hH_props (e : Fin G.E) :
          (H e).IsSymm ∧ IsHyperbolic (H e) ∧
          (∀ x y : Fin G.E → ℝ, dotProduct x ((H e).mulVec y) =
            if hnl : ¬ G.IsLoop e then
              chamberForm (k + 2) (contract G e hnl) (contract_n_eq G e hnl hdim)
                (contractParam G e hnl g)
                (Fin.cons (contractParam G e hnl x)
                  (Fin.cons (contractParam G e hnl y)
                    (fun j => contractParam G e hnl (vrest j))))
            else 0) := by
        by_cases hnl : ¬ G.IsLoop e
        · by_cases hfe : IsFeasibleChamber (contract G e hnl) (contractParam G e hnl g)
          · obtain ⟨L, hL⟩ := contractParam_linear G e hnl
            let G' := contract G e hnl
            let hdim' : G'.n = k + 2 := contract_n_eq G e hnl hdim
            let M' := chamberMatrix k G' hdim' (contractParam G e hnl g)
              (fun j => contractParam G e hnl (vrest j))
            have hHyp' : IsHyperbolic M' :=
              chamberMatrix_hyperbolic G' hdim' (isGeneric_contract G e hnl hg) hfe
                (fun j => contractParam G e hnl (vrest j))
                (fun j => inChamber_contract G e hnl (hvrest j))
            have hpb := isHyperbolic_pullback M' L hHyp'
            have hHe_eq : H e = Matrix.of (fun a b => dotProduct (L (Pi.single a 1)) (M'.mulVec (L (Pi.single b 1)))) := by
              ext a b
              dsimp only [H]
              rw [dite_eq_left_of_eq_true (eq_true hnl), dite_eq_left_of_eq_true (eq_true hfe)]
              simp only [Matrix.of_apply]
              rw [chamberMatrix_quad, hL, hL]
            refine ⟨?_, ?_, fun x y => ?_⟩
            · ext a b; rw [Matrix.transpose_apply, hHe_eq]; simp only [Matrix.of_apply]
              exact dotProduct_mulVec_comm
                (chamberMatrix_isSymm G' hdim' (isGeneric_contract G e hnl hg) _) _ _
            · exact hHe_eq ▸ hpb.2
            · rw [hHe_eq]; exact (hpb.1 x y).trans (by rw [chamberMatrix_quad, hL, hL, dite_eq_left_of_eq_true (eq_true hnl)])
          · have hHe0 : H e = 0 := by
              ext a b
              dsimp only [H]
              rw [dite_eq_left_of_eq_true (eq_true hnl), dite_eq_right_of_eq_false (eq_false hfe)]
            refine ⟨hHe0 ▸ Matrix.isSymm_zero, fun v hv => by simp [hHe0] at hv, fun x y => ?_⟩
            rw [hHe0, dite_eq_left_of_eq_true (eq_true hnl), chamberForm_infeasible _ _ hfe]
            simp
        · have hHe0 : H e = 0 := by
            ext a b
            dsimp only [H]
            rw [dite_eq_right_of_eq_false (eq_false hnl)]
          refine ⟨hHe0 ▸ Matrix.isSymm_zero, fun v hv => by simp [hHe0] at hv, fun x y => ?_⟩
          rw [hHe0, dite_eq_right_of_eq_false (eq_false hnl)]
          simp
      -- Check kernel of `M t` equals `⋂ e, ker (H e)` for every `t ∈ [0, 1]`!
      have hker_t (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
          ∀ z : Fin G.E → ℝ, (M t).mulVec z = 0 ↔ ∀ e : Fin G.E, (H e).mulVec z = 0 := by
        have hvC : InChamber G g (vPath t) :=
          inChamber_convex_comb hv₀ hv₁ (by linarith [ht.2]) ht.1 (by norm_num)
        obtain ⟨q, hq⟩ := exists_strict_feasible_of_feasible hvC hf
        let v' : Fin G.E → ℝ := fun e => vPath t e + diffOp G e (fun i => -q i)
        have hv'_pos (e : Fin G.E) : 0 < v' e := by
          have hneg : diffOp G e (fun i => -q i) = -diffOp G e q := by
            unfold diffOp; cases G.dst e <;> cases G.src e <;> (simp [evalVert]; try ring)
          dsimp only [v']; rw [hneg]; linarith [hq e]
        have hv'_C : InChamber G g v' := (inChamber_add_diffOp (fun i => -q i)).mpr hvC
        have hM_v' (x y : Fin G.E → ℝ) :
            dotProduct x ((M t).mulVec y) =
              chamberForm (k + 3) G hdim g (Fin.cons x (Fin.cons y (Fin.cons v' vrest))) := by
          rw [chamberMatrix_quad]
          let idx2 : Fin (k + 3) := ⟨2, by omega⟩
          have h02 : (0 : Fin (k + 3)) ≠ idx2 := by intro h; exact absurd (congrArg Fin.val h) (by simp [idx2])
          have h12 : (1 : Fin (k + 3)) ≠ idx2 := by intro h; exact absurd (congrArg Fin.val h) (by simp [idx2])
          have h2eq : ((0 : Fin (k + 1)).succ.succ : Fin (k + 3)) = idx2 := Fin.ext rfl
          have hupd (u : Fin G.E → ℝ) :
              Fin.cons (α := fun _ => Fin G.E → ℝ) x (Fin.cons y (Fin.cons u vrest)) =
              Function.update (Fin.cons (α := fun _ => Fin G.E → ℝ) x (Fin.cons y (Fin.cons (vPath t) vrest)))
                idx2 u := by
            funext i
            refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun r => Fin.cases ?_ ?_ r) j) i
            · simp [Function.update_of_ne h02]
            · simp [Function.update_of_ne h12]
            · conv_rhs => rw [h2eq]; rw [Function.update_self]
              simp only [Fin.cons_succ, Fin.cons_zero]
            · intro s
              have hne : s.succ.succ.succ ≠ idx2 := by
                intro h; have := congrArg Fin.val h; simp [idx2] at this
              simp [hne]
          rw [hupd v', ← chamberForm_add_diffOp_at G hdim hg
            (Fin.cons x (Fin.cons y (Fin.cons (vPath t) vrest))) idx2 (fun i => -q i)]
          congr 1
        -- Equation (8a): `M_t(z, w) = ∑ e, v' e * H e (z, w)`
        have hM_sum (z w : Fin G.E → ℝ) :
            dotProduct z ((M t).mulVec w) = ∑ e : Fin G.E, v' e * dotProduct z ((H e).mulVec w) := by
          rw [hM_v' z w]
          let idx2 : Fin (k + 3) := ⟨2, by omega⟩
          have h01 : (0 : Fin (k + 3)) ≠ 1 := by intro h; exact absurd (congrArg Fin.val h) (by simp)
          have h02 : (0 : Fin (k + 3)) ≠ idx2 := by intro h; exact absurd (congrArg Fin.val h) (by simp [idx2])
          have h12 : (1 : Fin (k + 3)) ≠ idx2 := by intro h; exact absurd (congrArg Fin.val h) (by simp [idx2])
          have h2eq : ((0 : Fin (k + 1)).succ.succ : Fin (k + 3)) = idx2 := Fin.ext rfl
          let σ : Equiv.Perm (Fin (k + 3)) :=
            (Equiv.swap (0 : Fin (k + 3)) 1).trans (Equiv.swap (1 : Fin (k + 3)) idx2)
          have hcomp : Fin.cons (α := fun _ => Fin G.E → ℝ) v' (Fin.cons z (Fin.cons w vrest)) =
              (Fin.cons (α := fun _ => Fin G.E → ℝ) z (Fin.cons w (Fin.cons v' vrest))) ∘ σ := by
            funext i
            refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun r => Fin.cases ?_ ?_ r) j) i
            · simp only [Function.comp_apply, Fin.cons_zero, σ, Equiv.trans_apply,
                Equiv.swap_apply_left, ← h2eq, Fin.cons_succ]
            · simp only [Function.comp_apply, Fin.cons_succ, Fin.cons_zero, σ, Equiv.trans_apply]
              rw [show (0 : Fin (k + 2)).succ = (1 : Fin (k + 3)) from rfl, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne h01 h02]
              simp
            · have hσ2 : σ idx2 = (0 : Fin (k + 2)).succ := by
                dsimp only [σ]
                rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, Equiv.swap_apply_right]
                rfl
              conv_rhs => rw [Function.comp_apply, h2eq, hσ2]
              simp only [Fin.cons_succ, Fin.cons_zero]
            · intro s
              have hne0 : s.succ.succ.succ ≠ (0 : Fin (k + 3)) := Fin.succ_ne_zero _
              have hne1 : s.succ.succ.succ ≠ (1 : Fin (k + 3)) := by
                intro h; have := congrArg Fin.val h; simp at this
              have hne2 : s.succ.succ.succ ≠ idx2 := by
                intro h; have := congrArg Fin.val h; simp [idx2] at this
              simp [σ, Equiv.swap_apply_of_ne_of_ne hne0 hne1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          rw [← chamberForm_symm G hdim hg _ σ, ← hcomp]
          rw [chamberForm]
          simp only [hf, ite_true]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [(hH_props e).2.2 z w]
          by_cases hnl : ¬ G.IsLoop e
          · rw [dite_eq_left_of_eq_true (eq_true hnl), dite_eq_left_of_eq_true (eq_true hnl)]
            simp only [Fin.cons_zero]
            have harg : (fun i : Fin (k + 2) => contractParam G e hnl
                (Fin.cons (α := fun _ => Fin G.E → ℝ) v' (Fin.cons z (Fin.cons w vrest)) i.succ)) =
                Fin.cons (α := fun _ => Fin (contract G e hnl).E → ℝ) (contractParam G e hnl z)
                  (Fin.cons (contractParam G e hnl w) (fun j => contractParam G e hnl (vrest j))) := by
              funext i
              refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
              · simp only [Fin.cons_succ, Fin.cons_zero]
              · simp only [Fin.cons_succ, Fin.cons_zero]
              · intro r; simp only [Fin.cons_succ]
            rw [harg]
          · rw [dite_eq_right_of_eq_false (eq_false hnl), dite_eq_right_of_eq_false (eq_false hnl), mul_zero]
        -- Equation (8b): `((M t) *ᵥ z) e = H e (v', z)`
        have hM_basis (e : Fin G.E) (z : Fin G.E → ℝ) :
            ((M t).mulVec z) e = dotProduct v' ((H e).mulVec z) := by
          have h1 : ((M t).mulVec z) e = dotProduct (Pi.single e 1) ((M t).mulVec z) := by simp
          rw [h1, hM_v' (Pi.single e 1) z, (hH_props e).2.2 v' z]
          let idx2 : Fin (k + 3) := ⟨2, by omega⟩
          have h01 : (0 : Fin (k + 3)) ≠ 1 := by intro h; exact absurd (congrArg Fin.val h) (by simp)
          have h02 : (0 : Fin (k + 3)) ≠ idx2 := by intro h; exact absurd (congrArg Fin.val h) (by simp [idx2])
          have h2eq : ((0 : Fin (k + 1)).succ.succ : Fin (k + 3)) = idx2 := Fin.ext rfl
          let σ : Equiv.Perm (Fin (k + 3)) := Equiv.swap (1 : Fin (k + 3)) idx2
          have hcomp : Fin.cons (α := fun _ => Fin G.E → ℝ) (Pi.single e 1) (Fin.cons v' (Fin.cons z vrest)) =
              (Fin.cons (α := fun _ => Fin G.E → ℝ) (Pi.single e 1) (Fin.cons z (Fin.cons v' vrest))) ∘ σ := by
            funext i
            refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun r => Fin.cases ?_ ?_ r) j) i
            · simp [σ, Equiv.swap_apply_of_ne_of_ne h01 h02]
            · have hσ1 : σ (0 : Fin (k + 2)).succ = idx2 := Equiv.swap_apply_left (1 : Fin (k + 3)) idx2
              conv_rhs => rw [Function.comp_apply, hσ1, ← h2eq]
              simp only [Fin.cons_succ, Fin.cons_zero]
            · have hσ2 : σ idx2 = (0 : Fin (k + 2)).succ := Equiv.swap_apply_right (1 : Fin (k + 3)) idx2
              conv_rhs => rw [Function.comp_apply, h2eq, hσ2]
              simp only [Fin.cons_succ, Fin.cons_zero]
            · intro s
              have hne1 : s.succ.succ.succ ≠ (1 : Fin (k + 3)) := by
                intro h; have := congrArg Fin.val h; simp at this
              have hne2 : s.succ.succ.succ ≠ idx2 := by
                intro h; have := congrArg Fin.val h; simp [idx2] at this
              simp [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          rw [← chamberForm_symm G hdim hg _ σ, ← hcomp]
          rw [chamberForm]
          simp only [hf, ite_true]
          rw [Finset.sum_eq_single e]
          · by_cases hnl : ¬ G.IsLoop e
            · rw [dite_eq_left_of_eq_true (eq_true hnl), dite_eq_left_of_eq_true (eq_true hnl)]
              simp only [Fin.cons_zero, Pi.single_eq_same, one_mul]
              have harg : (fun i : Fin (k + 2) => contractParam G e hnl
                  (Fin.cons (α := fun _ => Fin G.E → ℝ) (Pi.single e 1) (Fin.cons v' (Fin.cons z vrest)) i.succ)) =
                  Fin.cons (α := fun _ => Fin (contract G e hnl).E → ℝ) (contractParam G e hnl v')
                    (Fin.cons (contractParam G e hnl z) (fun j => contractParam G e hnl (vrest j))) := by
                funext i
                refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
                · simp only [Fin.cons_succ, Fin.cons_zero]
                · simp only [Fin.cons_succ, Fin.cons_zero]
                · intro r; simp only [Fin.cons_succ]
              rw [harg]
            · rw [dite_eq_right_of_eq_false (eq_false hnl), dite_eq_right_of_eq_false (eq_false hnl)]
          · intro f _ hfe
            by_cases hnl : ¬ G.IsLoop f
            · rw [dite_eq_left_of_eq_true (eq_true hnl)]
              simp [Fin.cons_zero, Pi.single_eq_of_ne hfe]
            · rw [dite_eq_right_of_eq_false (eq_false hnl)]
          · intro h; exact (h (Finset.mem_univ e)).elim
        -- Positivity `H e (v', v') > 0` whenever `H e ≠ 0`
        have hH_pos (e : Fin G.E) (hne0 : H e ≠ 0) : 0 < dotProduct v' ((H e).mulVec v') := by
          rw [(hH_props e).2.2 v' v']
          have hnl : ¬ G.IsLoop e := by
            intro hl; apply hne0; ext a b
            have hnot : ¬ ¬ G.IsLoop e := not_not.mpr hl
            dsimp only [H]; rw [dite_eq_right_of_eq_false (eq_false hnot)]
          rw [dite_eq_left_of_eq_true (eq_true hnl)]
          have hfe : IsFeasibleChamber (contract G e hnl) (contractParam G e hnl g) := by
            by_contra hinf
            apply hne0; ext a b
            dsimp only [H]
            rw [dite_eq_left_of_eq_true (eq_true hnl), dite_eq_right_of_eq_false (eq_false hinf)]
          apply chamberForm_pos (contract G e hnl) (by dsimp [contract]; omega)
            (isGeneric_contract G e hnl hg) hfe
          intro i
          refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
          · exact inChamber_contract G e hnl hv'_C
          · exact inChamber_contract G e hnl hv'_C
          · intro r; exact inChamber_contract G e hnl (hvrest r)
        exact ker_eq_iInter_ker_of_hyperbolic_sum (M t) H v' hv'_pos
          (fun e => (hH_props e).1) (fun e => (hH_props e).2.1) hH_pos hM_sum hM_basis
      -- Apply `isHyperbolic_of_continuous_const_ker` to `M` on `[0, 1]`!
      have hM_cont : ContinuousOn M (Set.Icc (0 : ℝ) 1) := by
        apply Continuous.continuousOn
        apply continuous_pi; intro a
        apply continuous_pi; intro b
        -- Each entry `M t a b` is affine in `t`!
        have haff (t : ℝ) : M t a b =
            (1 - t) * chamberMatrix (k + 1) G hdim g (Fin.cons v₀ vrest) a b +
            t * chamberMatrix (k + 1) G hdim g (Fin.cons v₁ vrest) a b := by
          dsimp only [M, chamberMatrix]
          let idx2 : Fin (k + 3) := ⟨2, by omega⟩
          have h02 : (0 : Fin (k + 3)) ≠ idx2 := by intro h; exact absurd (congrArg Fin.val h) (by simp [idx2])
          have h12 : (1 : Fin (k + 3)) ≠ idx2 := by intro h; exact absurd (congrArg Fin.val h) (by simp [idx2])
          have h2eq : ((0 : Fin (k + 1)).succ.succ : Fin (k + 3)) = idx2 := Fin.ext rfl
          have hupd (u : Fin G.E → ℝ) :
              Fin.cons (α := fun _ => Fin G.E → ℝ) (Pi.single a 1)
                (Fin.cons (Pi.single b 1) (Fin.cons u vrest)) =
              Function.update (Fin.cons (α := fun _ => Fin G.E → ℝ) (Pi.single a 1)
                (Fin.cons (Pi.single b 1) (Fin.cons v₀ vrest))) idx2 u := by
            funext i
            refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun r => Fin.cases ?_ ?_ r) j) i
            · simp [Function.update_of_ne h02]
            · simp [Function.update_of_ne h12]
            · conv_rhs => rw [h2eq]; rw [Function.update_self]
              simp only [Fin.cons_succ, Fin.cons_zero]
            · intro s
              have hne : s.succ.succ.succ ≠ idx2 := by
                intro h; have := congrArg Fin.val h; simp [idx2] at this
              simp [hne]
          have hvP : vPath t = (1 - t) • v₀ + t • v₁ := by
            funext e; simp [vPath]
          rw [hupd (vPath t), hvP, chamberForm_add_at, chamberForm_smul_at, chamberForm_smul_at,
            ← hupd v₀, ← hupd v₁]
        have hfun : (fun t => M t a b) = fun t =>
            (1 - t) * chamberMatrix (k + 1) G hdim g (Fin.cons v₀ vrest) a b +
            t * chamberMatrix (k + 1) G hdim g (Fin.cons v₁ vrest) a b := funext haff
        rw [hfun]
        fun_prop
      have hM0 : M 0 = chamberMatrix (k + 1) G hdim g (Fin.cons v₀ vrest) := by
        dsimp only [M]; congr 2; funext e; simp [vPath]
      have hM1 : M 1 = chamberMatrix (k + 1) G hdim g (Fin.cons v₁ vrest) := by
        dsimp only [M]; congr 2; funext e; simp [vPath]
      rw [← hM1]
      exact isHyperbolic_of_continuous_const_ker M hM_cont
        (fun t _ => chamberMatrix_isSymm G hdim hg _)
        (fun t ht z => (hker_t t ht z).trans (hker_t 0 (Set.left_mem_Icc.mpr zero_le_one) z).symm)
        (hM0 ▸ hHyp0)
    -- Replace `g, ..., g` by `vs 0, ..., vs k` one slot at a time via induction on `m ≤ k + 1`!
    have hstep : ∀ m : ℕ, m ≤ k + 1 →
        IsHyperbolic (chamberMatrix (k + 1) G hdim g (fun i => if i.val < m then vs i else g)) := by
      intro m hm
      induction m with
      | zero =>
        have heq : (fun i : Fin (k + 1) => if i.val < 0 then vs i else g) = (fun _ => g) := by
          funext i; simp
        rw [heq]
        exact chamberMatrix_unmixed_hyperbolic G hdim hg hf (inChamber_self hg)
      | succ m ih =>
        have hmlt : m < k + 1 := by omega
        let idx : Fin (k + 1) := ⟨m, hmlt⟩
        let prev : Fin (k + 1) → Fin G.E → ℝ := fun i => if i.val < m then vs i else g
        let next : Fin (k + 1) → Fin G.E → ℝ := fun i => if i.val < m + 1 then vs i else g
        have hprev_hyp := ih (by omega)
        -- Permute slot `idx` to slot `0` in `Fin (k + 1)`
        let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 idx
        let vrest : Fin k → Fin G.E → ℝ := fun j => (prev ∘ τ) j.succ
        have hMat_perm (us : Fin (k + 1) → Fin G.E → ℝ) :
            chamberMatrix (k + 1) G hdim g (us ∘ τ) = chamberMatrix (k + 1) G hdim g us := by
          ext a b; dsimp only [chamberMatrix]
          have hcomp : Fin.cons (α := fun _ => Fin G.E → ℝ) (Pi.single a 1) (Fin.cons (Pi.single b 1) (us ∘ τ)) =
              (Fin.cons (α := fun _ => Fin G.E → ℝ) (Pi.single a 1) (Fin.cons (Pi.single b 1) us)) ∘ liftPerm01 τ := by
            funext i
            refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
            · simp [liftPerm01, liftPerm0]
            · simp only [Function.comp_apply, liftPerm01, liftPerm0, Equiv.coe_fn_mk,
                Fin.cases_succ, Fin.cases_zero, Fin.cons_succ, Fin.cons_zero]
            · intro r; simp [liftPerm01, liftPerm0]
          rw [hcomp, chamberForm_symm G hdim hg]
        have hprev_cons : prev ∘ τ = Fin.cons g vrest := by
          funext i; refine Fin.cases ?_ ?_ i
          · simp [τ, prev, idx]
          · intro j; rfl
        have hnext_cons : next ∘ τ = Fin.cons (vs idx) vrest := by
          funext i; refine Fin.cases ?_ ?_ i
          · simp [τ, next, idx]
          · intro j
            simp only [Function.comp_apply, Fin.cons_succ, vrest]
            have hne : τ j.succ ≠ idx := by
              intro h; exact Fin.succ_ne_zero j (τ.injective (h.trans (Equiv.swap_apply_left 0 idx).symm))
            have hne' : (τ j.succ).val ≠ m := fun e => hne (Fin.ext e)
            have hiff : (τ j.succ).val < m + 1 ↔ (τ j.succ).val < m := by omega
            simp only [prev, next, hiff]
        have hvrest_C : ∀ j : Fin k, InChamber G g (vrest j) := fun j => by
          dsimp only [vrest, Function.comp_apply, prev]
          split_ifs
          · exact hvs _
          · exact inChamber_self hg
        rw [← hMat_perm next, hnext_cons]
        rw [← hMat_perm prev, hprev_cons] at hprev_hyp
        exact hreplace_slot0 g (vs idx) (inChamber_self hg) (hvs idx) vrest hvrest_C hprev_hyp
    have hfull : (fun i : Fin (k + 1) => if i.val < k + 1 then vs i else g) = vs := by
      funext i; simp [i.isLt]
    simpa only [hfull] using hstep (k + 1) le_rfl

end ChamberHyperbolic

end PosetBalance
