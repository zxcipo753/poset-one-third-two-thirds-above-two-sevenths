module
public import PosetBalance.SpecGate
public import PosetBalance.PosetBasics
public import PosetBalance.DiffGraphVolume
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

@[expose] public section

namespace PosetBalance

open scoped BigOperators
open Finset Filter

section OrderPolytopeGap

/-! ### Part 1: Bernstein tails and their exact telescoping antiderivatives -/

/-- Upper tail of the binomial distribution `B(n, s)`: `G_j(s) = ∑_{i=j}^n C(n,i) s^i (1-s)^{n-i}`. -/
def bernsteinTail (n j : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc j n, (Nat.choose n i : ℝ) * s ^ i * (1 - s) ^ (n - i)

private lemma bernsteinTail_zero_arg (n j : ℕ) (hj : 1 ≤ j) : bernsteinTail n j 0 = 0 := by
  unfold bernsteinTail
  apply Finset.sum_eq_zero
  intro i hi
  have hi1 : 1 ≤ i := le_trans hj (Finset.mem_Icc.mp hi).1
  rw [zero_pow (by omega : i ≠ 0), mul_zero, zero_mul]

private lemma bernsteinTail_one_arg (n j : ℕ) (hj : j ≤ n) : bernsteinTail n j 1 = 1 := by
  unfold bernsteinTail
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi hne
    have hle := (Finset.mem_Icc.mp hi).2
    have hsub : n - i ≠ 0 := by omega
    simp [hsub]
  · intro hnot
    exact (hnot (Finset.mem_Icc.mpr ⟨hj, le_rfl⟩)).elim

private lemma bernsteinTail_eq_one_sub (n j : ℕ) (hj : j ≤ n + 1) (s : ℝ) :
    1 - bernsteinTail n j s =
      ∑ i ∈ Finset.range j, (Nat.choose n i : ℝ) * s ^ i * (1 - s) ^ (n - i) := by
  have hbinom : (1 : ℝ) = ∑ i ∈ Finset.range (n + 1),
      (Nat.choose n i : ℝ) * s ^ i * (1 - s) ^ (n - i) := by
    calc (1 : ℝ) = (s + (1 - s)) ^ n := by rw [add_sub_cancel, one_pow]
      _ = ∑ m ∈ Finset.range (n + 1), s ^ m * (1 - s) ^ (n - m) * (Nat.choose n m : ℝ) :=
        add_pow s (1 - s) n
      _ = ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * s ^ i * (1 - s) ^ (n - i) :=
        Finset.sum_congr rfl (fun i _ => by ring)
  unfold bernsteinTail
  have hsplit : Finset.range (n + 1) = Finset.range j ∪ Finset.Icc j n := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range j) (Finset.Icc j n) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2
    omega
  have hsum : ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * s ^ i * (1 - s) ^ (n - i) =
      (∑ i ∈ Finset.range j, (Nat.choose n i : ℝ) * s ^ i * (1 - s) ^ (n - i)) +
      (∑ i ∈ Finset.Icc j n, (Nat.choose n i : ℝ) * s ^ i * (1 - s) ^ (n - i)) := by
    rw [hsplit, Finset.sum_union hdisj]
  linarith

private lemma bernsteinTail_one (n : ℕ) (hn : 1 ≤ n) (s : ℝ) :
    bernsteinTail n 1 s = 1 - (1 - s) ^ n := by
  have h := bernsteinTail_eq_one_sub n 1 (by omega) s
  simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
    pow_zero, mul_one, one_mul, Nat.sub_zero] at h
  linarith

private lemma nat_sub_iff_int_sub {a b j : ℕ} (hj : 1 ≤ j) :
    (b < a ∧ a - b = j) ↔ (a : ℤ) - (b : ℤ) = (j : ℤ) := by
  omega

private lemma nat_sub_iff_subNatNat {a b j : ℕ} (hj : 1 ≤ j) :
    (b < a ∧ a - b = j) ↔ Int.subNatNat a b = (j : ℤ) := by
  rw [Int.subNatNat_eq_coe]; omega

private lemma hasDerivAt_bernsteinTerm (n i : ℕ) (_hi : i ≤ n) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (Nat.choose n i : ℝ) * t ^ i * (1 - t) ^ (n - i))
      ((Nat.choose n i : ℝ) * ((i : ℝ) * s ^ (i - 1) * (1 - s) ^ (n - i) -
        ((n - i : ℕ) : ℝ) * s ^ i * (1 - s) ^ (n - i - 1))) s := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ i) ((i : ℝ) * s ^ (i - 1)) s := by
    simpa using hasDerivAt_pow i s
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (n - i))
      (((n - i : ℕ) : ℝ) * (1 - s) ^ (n - i - 1) * (-1)) s := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    exact hsub.pow (n - i)
  have hprod := (h1.const_mul (Nat.choose n i : ℝ)).mul h2
  convert hprod using 1
  ring

/-- Exact derivative of `bernsteinTail (n + 1) (i + 1) s`: telescoping gives `(n+1) C(n,i) s^i (1-s)^{n-i}`. -/
private lemma hasDerivAt_bernsteinTail_succ (n i : ℕ) (hi : i ≤ n) (s : ℝ) :
    HasDerivAt (fun t : ℝ => bernsteinTail (n + 1) (i + 1) t)
      (((n + 1 : ℕ) : ℝ) * (Nat.choose n i : ℝ) * s ^ i * (1 - s) ^ (n - i)) s := by
  -- Term-by-term derivative identity:
  -- `d/dt [C(n+1, r) t^r (1-t)^(n+1-r)] = (n+1) C(n, r-1) t^(r-1) (1-t)^(n+1-r) - (n+1) C(n, r) t^r (1-t)^(n-r)`
  let g (r : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) * (Nat.choose n r : ℝ) * s ^ r * (1 - s) ^ (n - r)
  have hterm (r : ℕ) (hr : r ∈ Finset.Icc (i + 1) (n + 1)) :
      HasDerivAt (fun t : ℝ => (Nat.choose (n + 1) r : ℝ) * t ^ r * (1 - t) ^ (n + 1 - r))
        (g (r - 1) - g r) s := by
    have hr1 : 1 ≤ r := le_trans (Nat.succ_le_succ (Nat.zero_le i)) (Finset.mem_Icc.mp hr).1
    have hr2 : r ≤ n + 1 := (Finset.mem_Icc.mp hr).2
    have hraw := hasDerivAt_bernsteinTerm (n + 1) r hr2 s
    convert hraw using 1
    have hbinom1 : (Nat.choose (n + 1) r : ℝ) * (r : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (Nat.choose n (r - 1) : ℝ) := by
      have hnat : (n + 1).choose r * r = (n + 1) * n.choose (r - 1) := by
        cases r with
        | zero => omega
        | succ k =>
          have h := Nat.add_one_mul_choose_eq n k
          simp only [Nat.add_sub_cancel]
          linarith
      exact_mod_cast hnat
    have hbinom2 : (Nat.choose (n + 1) r : ℝ) * ((n + 1 - r : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (Nat.choose n r : ℝ) := by
      by_cases htop : r = n + 1
      · subst htop
        simp
      · have hrn : r ≤ n := by omega
        have hnat : (n + 1).choose r * (n + 1 - r) = (n + 1) * n.choose r := by
          have h1 := Nat.add_one_mul_choose_eq n (n - r)
          have heq1 : n - (n - r) = r := by omega
          have heq2 : n + 1 - (n - r + 1) = r := by omega
          have hsym1 : n.choose (n - r) = n.choose r := by
            rw [← Nat.choose_symm hrn]
          have hsym2 : (n + 1).choose (n - r + 1) = (n + 1).choose r := by
            have hle' : n - r + 1 ≤ n + 1 := by omega
            rw [← Nat.choose_symm hle', heq2]
          rw [hsym1, hsym2] at h1
          have heq3 : n - r + 1 = n + 1 - r := by omega
          rw [heq3] at h1
          linarith
        exact_mod_cast hnat
    by_cases htop : r = n + 1
    · subst htop
      simp only [g, Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero,
        pow_zero, mul_one, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero,
        Nat.choose_self, Nat.cast_one, one_mul]
    · have hexp1 : n + 1 - r = n - (r - 1) := by omega
      have hexp2 : n + 1 - r - 1 = n - r := by omega
      dsimp only [g]
      rw [hexp2, hexp1]
      rw [hexp1] at hbinom2
      calc
        ((n + 1 : ℕ) : ℝ) * (Nat.choose n (r - 1) : ℝ) * s ^ (r - 1) * (1 - s) ^ (n - (r - 1)) -
          ((n + 1 : ℕ) : ℝ) * (Nat.choose n r : ℝ) * s ^ r * (1 - s) ^ (n - r)
            = ((Nat.choose (n + 1) r : ℝ) * (r : ℝ)) * s ^ (r - 1) * (1 - s) ^ (n - (r - 1)) -
              ((Nat.choose (n + 1) r : ℝ) * ((n - (r - 1) : ℕ) : ℝ)) * s ^ r * (1 - s) ^ (n - r) := by
                rw [hbinom1, hbinom2]
        _ = _ := by ring
  have hsum := HasDerivAt.fun_sum hterm
  unfold bernsteinTail
  convert hsum using 1
  -- Telescope `∑ r ∈ Icc (i + 1) (n + 1), (g (r - 1) - g r) = g i - g (n + 1) = g i`
  have hteles : ∑ r ∈ Finset.Icc (i + 1) (n + 1), (g (r - 1) - g r) = g i - g (n + 1) := by
    have hshift :
        ∑ r ∈ Finset.Icc (i + 1) (n + 1), (g (r - 1) - g r) =
        ∑ k ∈ Finset.range (n + 1 - i), (g (i + k) - g (i + k + 1)) := by
      symm
      apply Finset.sum_bij (fun k _ => i + k + 1)
      · intro k hk
        simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
      · intro _ _ _ _ h; omega
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        exact ⟨r - (i + 1), Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; simp
    rw [hshift]
    have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, (g (i + k) - g (i + k + 1)) = g i - g (i + m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have heq : i + (m + 1) = i + m + 1 := by omega
        rw [heq]; ring
    rw [htel (n + 1 - i)]
    have heq : i + (n + 1 - i) = n + 1 := by omega
    rw [heq]
  have hgn1 : g (n + 1) = 0 := by simp [g]
  rw [hteles, hgn1, sub_zero]

private lemma hasDerivAt_bernsteinTail_at_zero (n j : ℕ) (hj : 2 ≤ j) :
    HasDerivAt (bernsteinTail n j) 0 0 := by
  have hterm (i : ℕ) (hi : i ∈ Finset.Icc j n) :
      HasDerivAt (fun t : ℝ => (Nat.choose n i : ℝ) * t ^ i * (1 - t) ^ (n - i)) 0 0 := by
    have hi2 : 2 ≤ i := le_trans hj (Finset.mem_Icc.mp hi).1
    have hle : i ≤ n := (Finset.mem_Icc.mp hi).2
    have h := hasDerivAt_bernsteinTerm n i hle 0
    convert h using 1
    rw [zero_pow (by omega : i - 1 ≠ 0), zero_pow (by omega : i ≠ 0)]
    ring
  have hsum := HasDerivAt.fun_sum hterm
  unfold bernsteinTail
  convert hsum using 1
  simp

/-! ### Part 2: Exact composition-spacing bijection for strict increasing sequences -/

private abbrev StrictSeq (n N : ℕ) :=
  {z : Fin n → ℕ // StrictMono z ∧ ∀ i : Fin n, 1 ≤ z i ∧ z i ≤ N}

private noncomputable def strictSeqEquivSub (n N : ℕ) :
    StrictSeq n N ≃ {T : Finset ℕ // T ∈ (Finset.Icc 1 N).powersetCard n} :=
  { toFun := fun z =>
      ⟨Finset.image z.1 Finset.univ, Finset.mem_powersetCard.mpr
        ⟨fun a ha => by
          rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
          exact Finset.mem_Icc.mpr (z.2.2 i),
         by rw [Finset.card_image_of_injective _ z.2.1.injective, Finset.card_univ,
           Fintype.card_fin]⟩⟩
    invFun := fun T =>
      let hcard : T.1.card = n := (Finset.mem_powersetCard.mp T.2).2
      let emb := T.1.orderEmbOfFin hcard
      ⟨emb, emb.strictMono, fun i =>
        Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp T.2).1 (Finset.orderEmbOfFin_mem T.1 hcard i))⟩
    left_inv := fun z => by
      apply Subtype.ext
      have hcard : (Finset.image z.1 Finset.univ).card = n := by
        rw [Finset.card_image_of_injective _ z.2.1.injective, Finset.card_univ, Fintype.card_fin]
      exact (Finset.orderEmbOfFin_unique hcard
        (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) z.2.1).symm
    right_inv := fun T => by
      apply Subtype.ext
      have hcard : T.1.card = n := (Finset.mem_powersetCard.mp T.2).2
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem T.1 hcard i
      · intro ha
        have hmem : a ∈ Set.range (T.1.orderEmbOfFin hcard) := by
          rw [Finset.range_orderEmbOfFin]; exact ha
        rcases hmem with ⟨i, rfl⟩
        exact ⟨i, rfl⟩ }

private noncomputable instance instFintypeStrictSeq (n N : ℕ) : Fintype (StrictSeq n N) :=
  Fintype.ofEquiv _ (strictSeqEquivSub n N).symm

private lemma card_strictSeq (n N : ℕ) : Fintype.card (StrictSeq n N) = Nat.choose N n := by
  rw [Fintype.card_congr (strictSeqEquivSub n N), Fintype.card_coe, Finset.card_powersetCard,
    Nat.card_Icc]
  simp

private abbrev Comp (n S : ℕ) :=
  {d : Fin (n + 1) → ℕ // ∑ k : Fin (n + 1), d k = S}

private lemma strictSeq_prefix_sum {n N : ℕ} (hn1 : 1 ≤ n) (z : StrictSeq n N) (k : Fin n) :
    (k.val + 1) + ∑ r : Fin (n + 1), (if r.val ≤ k.val then
      (if h0 : r.val = 0 then z.1 ⟨0, hn1⟩ - 1
       else if hlt : r.val < n then z.1 ⟨r.val, hlt⟩ - z.1 ⟨r.val - 1, by omega⟩ - 1
       else N - z.1 ⟨n - 1, by omega⟩) else 0) = z.1 k := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k.val = m := ⟨_, rfl⟩
  induction m generalizing k with
  | zero =>
    have hk0 : k = ⟨0, hn1⟩ := Fin.ext hm
    have hsum : (∑ r : Fin (n + 1), if r.val ≤ k.val then
        (if h0 : r.val = 0 then z.1 ⟨0, hn1⟩ - 1
         else if hlt : r.val < n then z.1 ⟨r.val, hlt⟩ - z.1 ⟨r.val - 1, by omega⟩ - 1
         else N - z.1 ⟨n - 1, by omega⟩) else 0) = z.1 ⟨0, hn1⟩ - 1 := by
      rw [hm, Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp
      · intro r _ hr
        have hpos : ¬ r.val ≤ 0 := by
          intro h; exact hr (Fin.ext (by change r.val = 0; omega))
        simp [hpos]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, hm, hk0]
    have h1 := (z.2.2 ⟨0, hn1⟩).1
    omega
  | succ m ih =>
    have hmlt : m < n := by have := k.isLt; omega
    let k' : Fin n := ⟨m, hmlt⟩
    have hih := ih k' rfl
    let step (r : Fin (n + 1)) : ℕ :=
      if h0 : r.val = 0 then z.1 ⟨0, hn1⟩ - 1
      else if hlt : r.val < n then z.1 ⟨r.val, hlt⟩ - z.1 ⟨r.val - 1, by omega⟩ - 1
      else N - z.1 ⟨n - 1, by omega⟩
    let r_k : Fin (n + 1) := ⟨m + 1, by omega⟩
    have hsplit : (∑ r : Fin (n + 1), if r.val ≤ m + 1 then step r else 0) =
        (∑ r : Fin (n + 1), if r.val ≤ m then step r else 0) + step r_k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r_k),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ r_k)]
      have h1 : (if r_k.val ≤ m + 1 then step r_k else 0) = step r_k := by simp [r_k]
      have h2 : (if r_k.val ≤ m then step r_k else 0) = 0 := by simp [r_k]
      rw [h1, h2, zero_add, add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hne : r.val ≠ m + 1 := fun e => (Finset.mem_erase.mp hr).1 (Fin.ext e)
      have hiff : r.val ≤ m + 1 ↔ r.val ≤ m := by omega
      simp [hiff]
    have hstep_rk : step r_k = z.1 k - z.1 k' - 1 := by
      have hk_eq : (⟨m + 1, by have := k.isLt; omega⟩ : Fin n) = k := Fin.ext hm.symm
      have hk'_eq : (⟨m, hmlt⟩ : Fin n) = k' := rfl
      have hlt_k : m + 1 < n := by have := k.isLt; omega
      simp only [step, r_k, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false,
        hlt_k, dite_true, Nat.add_sub_cancel, hk_eq, hk'_eq]
    have hstrict : z.1 k' < z.1 k := z.2.1 (by change m < k.val; omega)
    have hlhs : (k.val + 1) + (∑ r : Fin (n + 1), if r.val ≤ k.val then step r else 0) =
        (m + 1 + 1) + (∑ r : Fin (n + 1), if r.val ≤ m + 1 then step r else 0) := by
      rw [hm]
    change (k.val + 1) + (∑ r : Fin (n + 1), if r.val ≤ k.val then step r else 0) = z.1 k
    rw [hlhs, hsplit, hstep_rk]
    change (m + 1) + (∑ r : Fin (n + 1), if r.val ≤ m then step r else 0) = z.1 k' at hih
    omega

/-- Spacing bijection: `StrictSeq n N ≃ Comp n (N - n)` when `n ≤ N`, with
`z b - z a = (b - a) + ∑_{r = a+1}^b d r`. -/
private noncomputable def strictSeqEquivComp {n N : ℕ} (hn1 : 1 ≤ n) (hN : n ≤ N) :
    StrictSeq n N ≃ Comp n (N - n) := by
  let toD (z : StrictSeq n N) (r : Fin (n + 1)) : ℕ :=
    if h0 : r.val = 0 then z.1 ⟨0, hn1⟩ - 1
    else if hlt : r.val < n then z.1 ⟨r.val, hlt⟩ - z.1 ⟨r.val - 1, by omega⟩ - 1
    else N - z.1 ⟨n - 1, by omega⟩
  have htoD_sum (z : StrictSeq n N) : ∑ r : Fin (n + 1), toD z r = N - n := by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    have hlast : toD z last = N - z.1 ⟨n - 1, by omega⟩ := by simp [toD, last, show n ≠ 0 by omega]
    have herase : ∑ r ∈ Finset.univ.erase last, toD z r =
        ∑ r : Fin (n + 1), if r.val ≤ n - 1 then toD z r else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext r
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
      have hlt := r.isLt
      constructor
      · intro hne; have : r.val ≠ n := fun e => hne (Fin.ext e); omega
      · intro hle h; have : r.val = n := congrArg Fin.val h; omega
    have hpref := strictSeq_prefix_sum hn1 z ⟨n - 1, by omega⟩
    have hzn := (z.2.2 ⟨n - 1, by omega⟩).2
    rw [hlast, herase]
    change (n - 1 + 1) + (∑ r : Fin (n + 1), if r.val ≤ n - 1 then toD z r else 0) =
      z.1 ⟨n - 1, by omega⟩ at hpref
    omega
  let ofD (d : Comp n (N - n)) (i : Fin n) : ℕ :=
    (i.val + 1) + ∑ r : Fin (n + 1), if r.val ≤ i.val then d.1 r else 0
  have hofD_smono (d : Comp n (N - n)) : StrictMono (ofD d) := by
    intro i j hij
    dsimp only [ofD]
    have hsum_le : (∑ r : Fin (n + 1), if r.val ≤ i.val then d.1 r else 0) ≤
        ∑ r : Fin (n + 1), if r.val ≤ j.val then d.1 r else 0 :=
      Finset.sum_le_sum (fun r _ => by
        by_cases h1 : r.val ≤ i.val
        · have h2 : r.val ≤ j.val := le_trans h1 (Nat.le_of_lt hij)
          simp [h1, h2]
        · simp [h1])
    have hij' : i.val < j.val := hij
    omega
  have hofD_bounds (d : Comp n (N - n)) (i : Fin n) : 1 ≤ ofD d i ∧ ofD d i ≤ N := by
    dsimp only [ofD]
    have hle_all : (∑ r : Fin (n + 1), if r.val ≤ i.val then d.1 r else 0) ≤
        ∑ r : Fin (n + 1), d.1 r :=
      Finset.sum_le_sum (fun r _ => by split <;> omega)
    rw [d.2] at hle_all
    have hi := i.isLt
    omega
  refine
    { toFun := fun z => ⟨toD z, htoD_sum z⟩
      invFun := fun d => ⟨ofD d, hofD_smono d, hofD_bounds d⟩
      left_inv := fun z => by
        apply Subtype.ext; funext i
        exact strictSeq_prefix_sum hn1 z i
      right_inv := fun d => by
        apply Subtype.ext; funext r
        dsimp only [toD, ofD]
        by_cases h0 : r.val = 0
        · simp only [h0, dite_true]
          have hsum0 : (∑ k : Fin (n + 1), if k.val ≤ 0 then d.1 k else 0) = d.1 r := by
            rw [Finset.sum_eq_single r]
            · simp [h0]
            · intro k _ hk
              have : ¬ k.val ≤ 0 := fun hle => hk (Fin.ext (by omega))
              simp [this]
            · intro h; exact (h (Finset.mem_univ _)).elim
          omega
        · by_cases hlt : r.val < n
          · simp only [h0, hlt, dite_false, dite_true]
            have hsplit : (∑ k : Fin (n + 1), if k.val ≤ r.val then d.1 k else 0) =
                (∑ k : Fin (n + 1), if k.val ≤ r.val - 1 then d.1 k else 0) + d.1 r := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
                  ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
              have h1 : (if r.val ≤ r.val then d.1 r else 0) = d.1 r := by simp
              have h2 : (if r.val ≤ r.val - 1 then d.1 r else 0) = 0 := by
                have : ¬ r.val ≤ r.val - 1 := by omega
                simp [this]
              rw [h1, h2, zero_add, add_comm]
              congr 1
              refine Finset.sum_congr rfl (fun k hk => ?_)
              have hne : k.val ≠ r.val := fun e => (Finset.mem_erase.mp hk).1 (Fin.ext e)
              have hiff : k.val ≤ r.val ↔ k.val ≤ r.val - 1 := by omega
              simp [hiff]
            rw [hsplit]
            omega
          · simp only [h0, hlt, dite_false]
            have hrn : r.val = n := by have := r.isLt; omega
            have hsplit : (∑ k : Fin (n + 1), d.1 k) =
                (∑ k : Fin (n + 1), if k.val ≤ n - 1 then d.1 k else 0) + d.1 r := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), add_comm]
              congr 1
              rw [← Finset.sum_filter]
              congr 1
              ext k
              simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
              have hkl := k.isLt
              constructor
              · intro hne; have : k.val ≠ r.val := fun e => hne (Fin.ext e); omega
              · intro hle heq; have : k.val = r.val := congrArg Fin.val heq; omega
            have htot := d.2
            rw [hsplit] at htot
            omega }

/-- Exact gap count on `StrictSeq n N`: for `a < b` with `j = b - a` and `K ≤ N`,
`#{z ∈ StrictSeq n N | z b - z a ≤ K} = ∑_{i=j}^n C(K, i) * C(N - K, n - i)`. -/
private theorem card_strictSeq_gap_le {n N : ℕ} (hN : n ≤ N) {a b : Fin n} (hab : a < b)
    (K : ℕ) (hK : K ≤ N) :
    (Finset.univ.filter (fun z : StrictSeq n N => z.1 b - z.1 a ≤ K)).card =
      ∑ i ∈ Finset.Icc (b.val - a.val) n, Nat.choose K i * Nat.choose (N - K) (n - i) := by
  classical
  have hn1 : 1 ≤ n := by have := b.isLt; omega
  let j := b.val - a.val
  have hj1 : 1 ≤ j := by change 1 ≤ b.val - a.val; have : a.val < b.val := hab; omega
  have hjn : j < n := by have := b.isLt; omega
  -- Step 1: Equinumerous with `z ⟨j - 1, _⟩ ≤ K` via cyclic shift of spacing coordinates in `Comp n (N - n)`
  let shift : Equiv.Perm (Fin (n + 1)) :=
    { toFun := fun r => ⟨(r.val + a.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      invFun := fun r => ⟨(r.val + (n + 1) - (a.val + 1) % (n + 1)) % (n + 1),
        Nat.mod_lt _ (Nat.succ_pos n)⟩
      left_inv := fun r => by
        apply Fin.ext
        dsimp only
        have hr := r.isLt
        have ha := a.isLt
        have hmod : (a.val + 1) % (n + 1) = a.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        by_cases h1 : r.val + a.val + 1 < n + 1
        · rw [Nat.mod_eq_of_lt h1]
          have h2 : r.val + a.val + 1 + (n + 1) - (a.val + 1) = r.val + (n + 1) := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · have hlt2 : r.val + a.val + 1 - (n + 1) < n + 1 := by omega
          have hmod2 : (r.val + a.val + 1) % (n + 1) = r.val + a.val + 1 - (n + 1) := by
            have heq : r.val + a.val + 1 = (r.val + a.val + 1 - (n + 1)) + (n + 1) := by omega
            conv_lhs => rw [heq]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          rw [hmod2]
          have h3 : r.val + a.val + 1 - (n + 1) + (n + 1) - (a.val + 1) = r.val := by omega
          rw [h3, Nat.mod_eq_of_lt hr]
      right_inv := fun r => by
        apply Fin.ext
        dsimp only
        have hr := r.isLt
        have ha := a.isLt
        have hmod : (a.val + 1) % (n + 1) = a.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        by_cases h1 : r.val < a.val + 1
        · have hlt2 : r.val + (n + 1) - (a.val + 1) < n + 1 := by omega
          rw [Nat.mod_eq_of_lt hlt2]
          have h2 : r.val + (n + 1) - (a.val + 1) + a.val + 1 = r.val + (n + 1) := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · have hmod2 : (r.val + (n + 1) - (a.val + 1)) % (n + 1) = r.val - (a.val + 1) := by
            have heq : r.val + (n + 1) - (a.val + 1) = (r.val - (a.val + 1)) + (n + 1) := by omega
            conv_lhs => rw [heq]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod2]
          have h2 : r.val - (a.val + 1) + a.val + 1 = r.val := by omega
          rw [h2, Nat.mod_eq_of_lt hr] }
  let compPerm : Comp n (N - n) ≃ Comp n (N - n) :=
    { toFun := fun d => ⟨fun r => d.1 (shift r), by
        rw [Equiv.sum_comp shift d.1]; exact d.2⟩
      invFun := fun d => ⟨fun r => d.1 (shift.symm r), by
        rw [Equiv.sum_comp shift.symm d.1]; exact d.2⟩
      left_inv := fun d => by apply Subtype.ext; funext r; simp
      right_inv := fun d => by apply Subtype.ext; funext r; simp }
  let seqEquiv : StrictSeq n N ≃ StrictSeq n N :=
    ((strictSeqEquivComp hn1 hN).trans compPerm).trans (strictSeqEquivComp hn1 hN).symm
  have hgap_eq (z : StrictSeq n N) :
      z.1 b - z.1 a = (seqEquiv z).1 ⟨j - 1, by omega⟩ := by
    let d := (strictSeqEquivComp hn1 hN) z
    have hzb : z.1 b = (b.val + 1) + ∑ r : Fin (n + 1), if r.val ≤ b.val then d.1 r else 0 :=
      (strictSeq_prefix_sum hn1 z b).symm
    have hza : z.1 a = (a.val + 1) + ∑ r : Fin (n + 1), if r.val ≤ a.val then d.1 r else 0 :=
      (strictSeq_prefix_sum hn1 z a).symm
    have hdiff_sum :
        (∑ r : Fin (n + 1), if r.val ≤ b.val then d.1 r else 0) =
        (∑ r : Fin (n + 1), if r.val ≤ a.val then d.1 r else 0) +
        (∑ r : Fin (n + 1), if a.val + 1 ≤ r.val ∧ r.val ≤ b.val then d.1 r else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hab' : a.val < b.val := hab
      by_cases h1 : r.val ≤ a.val
      · have h2 : r.val ≤ b.val := by omega
        have h3 : ¬ (a.val + 1 ≤ r.val) := by omega
        simp [h1, h2, h3]
      · by_cases h2 : r.val ≤ b.val
        · have h3 : a.val + 1 ≤ r.val ∧ r.val ≤ b.val := by omega
          simp [h1, h2, h3]
        · simp [h1, h2]
    have hlhs : z.1 b - z.1 a =
        j + ∑ r : Fin (n + 1), if a.val + 1 ≤ r.val ∧ r.val ≤ b.val then d.1 r else 0 := by
      rw [hzb, hza, hdiff_sum]
      have hab' : a.val < b.val := hab
      dsimp only [j]
      omega
    have hrhs : (seqEquiv z).1 ⟨j - 1, by omega⟩ =
        j + ∑ r : Fin (n + 1), if r.val ≤ j - 1 then d.1 (shift r) else 0 := by
      change (j - 1 + 1) + (∑ r : Fin (n + 1), if r.val ≤ j - 1 then d.1 (shift r) else 0) = _
      congr 1; omega
    rw [hlhs, hrhs]
    congr 1
    rw [← Equiv.sum_comp shift (fun r => if a.val + 1 ≤ r.val ∧ r.val ≤ b.val then d.1 r else 0)]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hiff : a.val + 1 ≤ (shift r).val ∧ (shift r).val ≤ b.val ↔ r.val ≤ j - 1 := by
      change a.val + 1 ≤ (r.val + a.val + 1) % (n + 1) ∧
          (r.val + a.val + 1) % (n + 1) ≤ b.val ↔ r.val ≤ b.val - a.val - 1
      have hr := r.isLt
      have hb := b.isLt
      have hab' : a.val < b.val := hab
      by_cases hlt : r.val + a.val + 1 < n + 1
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have hmod : (r.val + a.val + 1) % (n + 1) = r.val + a.val + 1 - (n + 1) := by
          have heq : r.val + a.val + 1 = (r.val + a.val + 1 - (n + 1)) + (n + 1) := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
    by_cases h : r.val ≤ j - 1
    · simp only [h, hiff.mpr h, and_self, ite_true]
    · simp only [h, mt hiff.mp h, ite_false]
  have hstep1 :
      (Finset.univ.filter (fun z : StrictSeq n N => z.1 b - z.1 a ≤ K)).card =
      (Finset.univ.filter (fun z : StrictSeq n N => z.1 ⟨j - 1, by omega⟩ ≤ K)).card :=
    card_filter_equiv seqEquiv _ _ (fun z => by rw [hgap_eq z])
  rw [hstep1]
  -- Step 2: Count `z ∈ StrictSeq n N` with `z (j - 1) ≤ K` by number `i` of entries `≤ K`
  let Sub := (Finset.Icc 1 N).powersetCard n
  let GoodSub := Sub.filter (fun T => j ≤ (T.filter (· ≤ K)).card)
  have hstep2 :
      (Finset.univ.filter (fun z : StrictSeq n N => z.1 ⟨j - 1, by omega⟩ ≤ K)).card = GoodSub.card := by
    let φ : StrictSeq n N ≃ {T : Finset ℕ // T ∈ Sub} :=
      { toFun := fun z =>
          ⟨Finset.image z.1 Finset.univ, Finset.mem_powersetCard.mpr
            ⟨fun a ha => by
              rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
              exact Finset.mem_Icc.mpr (z.2.2 i),
             by rw [Finset.card_image_of_injective _ z.2.1.injective, Finset.card_univ,
               Fintype.card_fin]⟩⟩
        invFun := fun T =>
          let hcard : T.1.card = n := (Finset.mem_powersetCard.mp T.2).2
          let emb := T.1.orderEmbOfFin hcard
          ⟨emb, emb.strictMono, fun i =>
            Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp T.2).1 (Finset.orderEmbOfFin_mem T.1 hcard i))⟩
        left_inv := fun z => by
          apply Subtype.ext
          have hcard : (Finset.image z.1 Finset.univ).card = n := by
            rw [Finset.card_image_of_injective _ z.2.1.injective, Finset.card_univ, Fintype.card_fin]
          exact (Finset.orderEmbOfFin_unique hcard
            (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) z.2.1).symm
        right_inv := fun T => by
          apply Subtype.ext
          have hcard : T.1.card = n := (Finset.mem_powersetCard.mp T.2).2
          ext a
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem T.1 hcard i
          · intro ha
            have hmem : a ∈ Set.range (T.1.orderEmbOfFin hcard) := by
              rw [Finset.range_orderEmbOfFin]; exact ha
            rcases hmem with ⟨i, rfl⟩
            exact ⟨i, rfl⟩ }
    have hiff (z : StrictSeq n N) :
        z.1 ⟨j - 1, by omega⟩ ≤ K ↔ j ≤ ((φ z).1.filter (· ≤ K)).card := by
      have hcard_eq : ((φ z).1.filter (· ≤ K)).card =
          (Finset.univ.filter (fun r : Fin n => z.1 r ≤ K)).card := by
        symm
        apply Finset.card_bij (fun r _ => z.1 r)
        · intro r hr
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ r),
            (Finset.mem_filter.mp hr).2⟩
        · intro _ _ _ _ h; exact z.2.1.injective h
        · intro a ha
          rcases Finset.mem_filter.mp ha with ⟨haimg, haK⟩
          rcases Finset.mem_image.mp haimg with ⟨r, _, rfl⟩
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, haK⟩, rfl⟩
      rw [hcard_eq]
      constructor
      · intro hle
        have hsub : Finset.univ.filter (fun r : Fin n => r.val < j) ⊆
            Finset.univ.filter (fun r : Fin n => z.1 r ≤ K) := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          have hr_le : r ≤ ⟨j - 1, by omega⟩ := by change r.val ≤ j - 1; omega
          exact (z.2.1.monotone hr_le).trans hle
        have hc := Finset.card_le_card hsub
        rw [Fin.card_filter_val_lt, min_eq_right hjn.le] at hc
        exact hc
      · intro hge
        by_contra hgt
        push Not at hgt
        have hsub : Finset.univ.filter (fun r : Fin n => z.1 r ≤ K) ⊆
            Finset.univ.filter (fun r : Fin n => r.val < j - 1) := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          have hlt : z.1 r < z.1 ⟨j - 1, by omega⟩ := lt_of_le_of_lt hr hgt
          exact z.2.1.lt_iff_lt.mp hlt
        have hc := Finset.card_le_card hsub
        rw [Fin.card_filter_val_lt, min_eq_right (by omega)] at hc
        omega
    have hc := card_filter_equiv φ (fun z => z.1 ⟨j - 1, by omega⟩ ≤ K)
      (fun T => j ≤ (T.1.filter (· ≤ K)).card) hiff
    rw [hc]
    symm
    apply Finset.card_bij (fun T hT => ⟨T, (Finset.mem_filter.mp hT).1⟩)
    · intro T hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2⟩
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro T hT
      exact ⟨T.1, Finset.mem_filter.mpr ⟨T.2, (Finset.mem_filter.mp hT).2⟩, rfl⟩
  rw [hstep2]
  -- Step 3: Partition `GoodSub` by `i = (T.filter (· ≤ K)).card ∈ Icc j n`
  have hmaps : ∀ T ∈ GoodSub, (T.filter (· ≤ K)).card ∈ Finset.Icc j n := by
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTsub, hge⟩
    have hcardT : T.card = n := (Finset.mem_powersetCard.mp hTsub).2
    exact Finset.mem_Icc.mpr ⟨hge, (Finset.card_filter_le _ _).trans_eq hcardT⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
  have hji : j ≤ i := (Finset.mem_Icc.mp hi).1
  let Lset := (Finset.Icc 1 K).powersetCard i
  let Rset := (Finset.Icc (K + 1) N).powersetCard (n - i)
  have hLcard : Lset.card = Nat.choose K i := by
    simp [Lset, Finset.card_powersetCard, Nat.card_Icc]
  have hRcard : Rset.card = Nat.choose (N - K) (n - i) := by
    rw [Finset.card_powersetCard, Nat.card_Icc]
    congr 1; omega
  rw [← hLcard, ← hRcard, ← Finset.card_product]
  apply Finset.card_bij (fun T _ => (T.filter (· ≤ K), T.filter (fun a => ¬ a ≤ K)))
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hGood, hcardI⟩
    rcases Finset.mem_filter.mp hGood with ⟨hSub, _⟩
    rcases Finset.mem_powersetCard.mp hSub with ⟨hIcc, hcardT⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, hcardI⟩,
      Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haT, haK⟩
      have ha1 := (Finset.mem_Icc.mp (hIcc haT)).1
      exact Finset.mem_Icc.mpr ⟨ha1, haK⟩
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haT, haK⟩
      have haN := (Finset.mem_Icc.mp (hIcc haT)).2
      exact Finset.mem_Icc.mpr ⟨by omega, haN⟩
    · have hsum := Finset.card_filter_add_card_filter_not (s := T) (p := (· ≤ K))
      dsimp only; omega
  · intro T₁ _ T₂ _ heq
    have h1 : T₁.filter (· ≤ K) = T₂.filter (· ≤ K) := congrArg Prod.fst heq
    have h2 : T₁.filter (fun a => ¬ a ≤ K) = T₂.filter (fun a => ¬ a ≤ K) := congrArg Prod.snd heq
    have hun (S : Finset ℕ) : S.filter (· ≤ K) ∪ S.filter (fun a => ¬ a ≤ K) = S := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hun T₁, ← hun T₂, h1, h2]
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hL, hR⟩
    rcases Finset.mem_powersetCard.mp hL with ⟨hLsub, hLcard'⟩
    rcases Finset.mem_powersetCard.mp hR with ⟨hRsub, hRcard'⟩
    have hdisj : Disjoint p.1 p.2 := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have h1 := (Finset.mem_Icc.mp (hLsub ha1)).2
      have h2 := (Finset.mem_Icc.mp (hRsub ha2)).1
      omega
    refine ⟨p.1 ∪ p.2, ?_, ?_⟩
    · have hfilt1 : (p.1 ∪ p.2).filter (· ≤ K) = p.1 := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨ha1 | ha2, haK⟩
          · exact ha1
          · have := (Finset.mem_Icc.mp (hRsub ha2)).1; omega
        · intro ha1
          exact ⟨Or.inl ha1, (Finset.mem_Icc.mp (hLsub ha1)).2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro a ha
        rcases Finset.mem_union.mp ha with ha1 | ha2
        · have := Finset.mem_Icc.mp (hLsub ha1); exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
        · have := Finset.mem_Icc.mp (hRsub ha2); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
      · rw [Finset.card_union_of_disjoint hdisj, hLcard', hRcard']; omega
      · rw [hfilt1, hLcard']; exact hji
      · rw [hfilt1, hLcard']
    · apply Prod.ext
      · ext a
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨ha1 | ha2, haK⟩
          · exact ha1
          · have := (Finset.mem_Icc.mp (hRsub ha2)).1; omega
        · intro ha1
          exact ⟨Or.inl ha1, (Finset.mem_Icc.mp (hLsub ha1)).2⟩
      · ext a
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨ha1 | ha2, haK⟩
          · have := (Finset.mem_Icc.mp (hLsub ha1)).2; omega
          · exact ha2
        · intro ha2
          have := (Finset.mem_Icc.mp (hRsub ha2)).1
          exact ⟨Or.inr ha2, by omega⟩

/-! ### Part 3: Limit of normalized binomial-gap counts -/

private lemma tendsto_choose_div_pow (i : ℕ) {f : ℕ → ℕ} {s : ℝ}
    (hf : Tendsto (fun N : ℕ => (f N : ℝ) / (N : ℝ)) atTop (nhds s)) :
    Tendsto (fun N : ℕ => (Nat.choose (f N) i : ℝ) / (N : ℝ) ^ i) atTop
      (nhds (s ^ i / (Nat.factorial i : ℝ))) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial i : ℝ) := by exact_mod_cast Nat.factorial_pos i
  have hprod : Tendsto (fun N : ℕ => (∏ k ∈ Finset.range i, ((f N : ℝ) - (k : ℝ)) / (N : ℝ)))
      atTop (nhds (∏ _k ∈ Finset.range i, s)) := by
    apply tendsto_finsetProd
    intro k _
    have hk : Tendsto (fun N : ℕ => (k : ℝ) / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub : Tendsto (fun N : ℕ => (f N : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ)) atTop (nhds s) := by
      simpa only [sub_zero] using hf.sub hk
    refine hsub.congr (fun N => by ring)
  rw [Finset.prod_const, Finset.card_range] at hprod
  have hdiv := hprod.div_const (Nat.factorial i : ℝ)
  -- Compare `choose (f N) i / N^i` with `(∏_{k < i} (f N - k) / N) / i!`
  -- Note when `f N < i`, BOTH sides are `0` (as a factor `f N - f N = 0` appears in the product!).
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdesc : (Nat.choose (f N) i : ℝ) * (Nat.factorial i : ℝ) =
      ∏ k ∈ Finset.range i, ((f N : ℝ) - (k : ℝ)) := by
    by_cases hle : i ≤ f N
    · have hnat : (f N).choose i * i.factorial = ∏ k ∈ Finset.range i, (f N - k) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      have hcast : ((f N).choose i : ℝ) * (i.factorial : ℝ) =
          ∏ k ∈ Finset.range i, ((f N - k : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [hcast]
      refine Finset.prod_congr rfl (fun k hk => ?_)
      have hk' : k < i := Finset.mem_range.mp hk
      rw [Nat.cast_sub (by omega)]
    · have hlt : f N < i := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
      symm
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _)
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← hdesc]
  field_simp [hfac_pos.ne', (pow_pos hNpos i).ne']

private lemma tendsto_gap_sum_div_pow (n j : ℕ) {K : ℕ → ℕ} {s : ℝ}
    (hK_le : ∀ᶠ N in atTop, K N ≤ N)
    (hK_tend : Tendsto (fun N : ℕ => (K N : ℝ) / (N : ℝ)) atTop (nhds s)) :
    Tendsto (fun N : ℕ =>
        ((∑ i ∈ Finset.Icc j n, Nat.choose (K N) i * Nat.choose (N - K N) (n - i) : ℕ) : ℝ) /
          (N : ℝ) ^ n)
      atTop (nhds (bernsteinTail n j s / (Nat.factorial n : ℝ))) := by
  have hNK_tend : Tendsto (fun N : ℕ => ((N - K N : ℕ) : ℝ) / (N : ℝ)) atTop (nhds (1 - s)) := by
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) - (K N : ℝ) / (N : ℝ)) atTop (nhds (1 - s)) :=
      tendsto_const_nhds.sub hK_tend
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hK_le] with N hN hKN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [Nat.cast_sub hKN]
    field_simp [hNpos.ne']
  have hterm (i : ℕ) (hi : i ∈ Finset.Icc j n) :
      Tendsto (fun N : ℕ =>
          ((Nat.choose (K N) i * Nat.choose (N - K N) (n - i) : ℕ) : ℝ) / (N : ℝ) ^ n)
        atTop (nhds ((Nat.choose n i : ℝ) * s ^ i * (1 - s) ^ (n - i) / (Nat.factorial n : ℝ))) := by
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    have h1 := tendsto_choose_div_pow i hK_tend
    have h2 := tendsto_choose_div_pow (n - i) hNK_tend
    have hmul := h1.mul h2
    have hlim_eq : (s ^ i / (Nat.factorial i : ℝ)) * ((1 - s) ^ (n - i) / (Nat.factorial (n - i) : ℝ)) =
        (Nat.choose n i : ℝ) * s ^ i * (1 - s) ^ (n - i) / (Nat.factorial n : ℝ) := by
      have hfac : (Nat.choose n i : ℝ) * (Nat.factorial i : ℝ) * (Nat.factorial (n - i) : ℝ) =
          (Nat.factorial n : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
      have hfi : (Nat.factorial i : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
      have hfni : (Nat.factorial (n - i) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n - i)).ne'
      have hfn : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      have hch : (Nat.choose n i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hin).ne'
      rw [← hfac]
      field_simp [hfi, hfni, hch]
    rw [hlim_eq] at hmul
    refine hmul.congr (fun N => ?_)
    have hpow : (N : ℝ) ^ n = (N : ℝ) ^ i * (N : ℝ) ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hin]
    rw [Nat.cast_mul, hpow, div_mul_div_comm]
  have hsum := tendsto_finsetSum (Finset.Icc j n) hterm
  unfold bernsteinTail
  rw [Finset.sum_div]
  refine hsum.congr (fun N => ?_)
  rw [Nat.cast_sum, Finset.sum_div]

/-! ### Part 4: Building the poset cut graph and evaluating `A(v)` -/

private lemma card_nonstrict_tuples_le (n N : ℕ) :
    ((Fintype.piFinset (fun _ : Fin n => Finset.Icc (0 : ℤ) (N : ℤ))).filter
      (fun z => (∃ i : Fin n, z i = 0) ∨ ¬ Function.Injective z)).card ≤
    (n + n * n) * (N + 1) ^ (n - 1) := by
  classical
  let Cube := Fintype.piFinset (fun _ : Fin n => Finset.Icc (0 : ℤ) (N : ℤ))
  let ZeroSet (i : Fin n) := Cube.filter (fun z => z i = 0)
  let TieSet (p : Fin n × Fin n) := if p.1 = p.2 then ∅ else Cube.filter (fun z => z p.1 = z p.2)
  have hsub : Cube.filter (fun z => (∃ i : Fin n, z i = 0) ∨ ¬ Function.Injective z) ⊆
      Finset.univ.biUnion ZeroSet ∪ Finset.univ.biUnion TieSet := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hC, ⟨i, hi⟩ | hnotinj⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨hC, hi⟩⟩)
    · unfold Function.Injective at hnotinj
      push Not at hnotinj
      rcases hnotinj with ⟨i, j, heq, hne⟩
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩)
      simp only [TieSet, hne, ite_false]
      exact Finset.mem_filter.mpr ⟨hC, heq⟩
  have hZero_card (i : Fin n) : (ZeroSet i).card ≤ (N + 1) ^ (n - 1) := by
    let Rest := {k : Fin n // k ≠ i}
    let RestCube := Fintype.piFinset (fun _ : Rest => Finset.Icc (0 : ℤ) (N : ℤ))
    have hRest_card : RestCube.card = (N + 1) ^ (n - 1) := by
      unfold RestCube
      rw [Fintype.card_piFinset]
      have hc : (Finset.Icc (0 : ℤ) (N : ℤ)).card = N + 1 := by rw [Int.card_Icc]; omega
      have hr : Fintype.card Rest = n - 1 := by
        have h1 : Fintype.card {x : Fin n // x = i} = 1 := Fintype.card_unique
        have h2 := Fintype.card_subtype_compl (fun x : Fin n => x = i)
        rw [Fintype.card_fin, h1] at h2; exact h2
      simp [hc, hr]
    rw [← hRest_card]
    apply Finset.card_le_card_of_injOn (fun z k => z k.1)
    · intro z hz
      have hC := (Finset.mem_filter.mp hz).1
      exact Fintype.mem_piFinset.mpr (fun k => Fintype.mem_piFinset.mp hC k.1)
    · intro z₁ h1 z₂ h2 heq
      have hz1 := (Finset.mem_filter.mp h1).2
      have hz2 := (Finset.mem_filter.mp h2).2
      funext k
      by_cases hk : k = i
      · subst hk; exact hz1.trans hz2.symm
      · exact congrFun heq ⟨k, hk⟩
  have hTie_card (p : Fin n × Fin n) : (TieSet p).card ≤ (N + 1) ^ (n - 1) := by
    by_cases hpe : p.1 = p.2
    · simp [TieSet, hpe]
    · simp only [TieSet, hpe, ite_false]
      let Rest := {k : Fin n // k ≠ p.1}
      let RestCube := Fintype.piFinset (fun _ : Rest => Finset.Icc (0 : ℤ) (N : ℤ))
      have hRest_card : RestCube.card = (N + 1) ^ (n - 1) := by
        unfold RestCube
        rw [Fintype.card_piFinset]
        have hc : (Finset.Icc (0 : ℤ) (N : ℤ)).card = N + 1 := by rw [Int.card_Icc]; omega
        have hr : Fintype.card Rest = n - 1 := by
          have h1 : Fintype.card {x : Fin n // x = p.1} = 1 := Fintype.card_unique
          have h2 := Fintype.card_subtype_compl (fun x : Fin n => x = p.1)
          rw [Fintype.card_fin, h1] at h2; exact h2
        simp [hc, hr]
      rw [← hRest_card]
      apply Finset.card_le_card_of_injOn (fun z k => z k.1)
      · intro z hz
        have hC := (Finset.mem_filter.mp hz).1
        exact Fintype.mem_piFinset.mpr (fun k => Fintype.mem_piFinset.mp hC k.1)
      · intro z₁ h1 z₂ h2 heq
        have hz1 := (Finset.mem_filter.mp h1).2
        have hz2 := (Finset.mem_filter.mp h2).2
        funext k
        by_cases hk : k = p.1
        · subst hk
          have hp2 : z₁ p.2 = z₂ p.2 := congrFun heq ⟨p.2, Ne.symm hpe⟩
          exact hz1.trans (hp2.trans hz2.symm)
        · exact congrFun heq ⟨k, hk⟩
  calc
    _ ≤ (Finset.univ.biUnion ZeroSet ∪ Finset.univ.biUnion TieSet).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.biUnion ZeroSet).card + (Finset.univ.biUnion TieSet).card := Finset.card_union_le _ _
    _ ≤ (∑ i : Fin n, (ZeroSet i).card) + (∑ p : Fin n × Fin n, (TieSet p).card) :=
        Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    _ ≤ (∑ _i : Fin n, (N + 1) ^ (n - 1)) + (∑ _p : Fin n × Fin n, (N + 1) ^ (n - 1)) :=
        Nat.add_le_add (Finset.sum_le_sum (fun i _ => hZero_card i))
          (Finset.sum_le_sum (fun p _ => hTie_card p))
    _ = (n + n * n) * (N + 1) ^ (n - 1) := by
        simp [Finset.sum_const, smul_eq_mul, add_mul]

/-- Proof of `ClassicalOrderPolytopeFacts.order_polytope_gap_bound` via `DiffGraphVolume`
midpoint log-concavity, exact Bernstein tails, and explicit polynomial antiderivatives. -/
theorem order_polytope_gap_bound_proved :
    ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (x y : P),
      IsIncomp x y →
      let u := probLt P y x
      let β := probAdj P y x
      0 < u → u < 1 / 9 → 0 < β →
        (((Fintype.card P : ℝ) + 1) / (Fintype.card P : ℝ)) * (u / β) *
          (Real.log (1 / u) - 1) ≤ meanRank P y - meanRank P x := by
  classical
  intro P _ _ _ x y hxy u β hu0 hu9 hβ0
  let n : ℕ := Fintype.card P
  let eP : Fin n ≃ P := (Fintype.equivFin P).symm
  let x₀ : Fin n := eP.symm x
  let y₀ : Fin n := eP.symm y
  have hxy₀ : x₀ ≠ y₀ := fun h => hxy.ne (eP.symm.injective h)
  have hn2 : 2 ≤ n := by
    have hcard : 2 ≤ Fintype.card (Fin n) := Fintype.one_lt_card_iff.mpr ⟨x₀, y₀, hxy₀⟩
    simpa using hcard
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have heP_pos : (0 : ℝ) < (extCount P : ℝ) := by exact_mod_cast extCount_pos P
  -- Build the poset cut DiffGraph `G` with edges:
  -- 0: `(some x₀, some y₀)` with parameter `v`
  -- `n` lower edges `(some i, none)` with `0`
  -- `n` upper edges `(none, some i)` with `1`
  -- order edges `(some j, some i)` for `eP i < eP j` with `0`
  let lowerEdges : List (Option (Fin n) × Option (Fin n) × Option ℝ) :=
    (List.finRange n).map (fun i => (some i, none, some 0))
  let upperEdges : List (Option (Fin n) × Option (Fin n) × Option ℝ) :=
    (List.finRange n).map (fun i => (none, some i, some 1))
  let ordEdges : List (Option (Fin n) × Option (Fin n) × Option ℝ) :=
    ((List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i, j)))).filterMap
      (fun p => if eP p.1 < eP p.2 then some (some p.2, some p.1, some 0) else none)
  let edgeList : List (Option (Fin n) × Option (Fin n) × Option ℝ) :=
    (some x₀, some y₀, none) :: (lowerEdges ++ upperEdges ++ ordEdges)
  have hlow_mem (i : Fin n) : (some i, none, some (0 : ℝ)) ∈ edgeList := by
    refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hup_mem (i : Fin n) : (none, some i, some (1 : ℝ)) ∈ edgeList := by
    refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hord_mem (i j : Fin n) (hij : eP i < eP j) : (some j, some i, some (0 : ℝ)) ∈ edgeList := by
    refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
    rw [List.mem_filterMap]
    refine ⟨(i, j), ?_, by simp [hij]⟩
    rw [List.mem_flatMap]
    exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
  let G : DiffGraph :=
    { n := n
      E := edgeList.length
      src := fun e => (edgeList.get e).1
      dst := fun e => (edgeList.get e).2.1
      strongConn := by
        have hex_to_none (i : Fin n) : ∃ e : Fin edgeList.length,
            (edgeList.get e).1 = some i ∧ (edgeList.get e).2.1 = none := by
          obtain ⟨e, he⟩ := List.mem_iff_get.mp (hlow_mem i)
          exact ⟨e, by rw [he], by rw [he]⟩
        have hex_from_none (i : Fin n) : ∃ e : Fin edgeList.length,
            (edgeList.get e).1 = none ∧ (edgeList.get e).2.1 = some i := by
          obtain ⟨e, he⟩ := List.mem_iff_get.mp (hup_mem i)
          exact ⟨e, by rw [he], by rw [he]⟩
        intro a b
        cases a with
        | none =>
          cases b with
          | none => exact ⟨[], IsDirPath.nil none⟩
          | some j =>
            obtain ⟨e, hs, hd⟩ := hex_from_none j
            exact ⟨[e], IsDirPath.cons hs (by rw [hd]; exact IsDirPath.nil _)⟩
        | some i =>
          cases b with
          | none =>
            obtain ⟨e, hs, hd⟩ := hex_to_none i
            exact ⟨[e], IsDirPath.cons hs (by rw [hd]; exact IsDirPath.nil _)⟩
          | some j =>
            obtain ⟨e₁, hs₁, hd₁⟩ := hex_to_none i
            obtain ⟨e₂, hs₂, hd₂⟩ := hex_from_none j
            exact ⟨[e₁, e₂], IsDirPath.cons hs₁
              (by rw [hd₁]; exact IsDirPath.cons hs₂ (by rw [hd₂]; exact IsDirPath.nil _))⟩ }
  let hCut (v : ℝ) (e : Fin G.E) : ℝ := (edgeList.get e).2.2.getD v
  -- Exact characterization of `gridSet G N (hCut v)`
  have hmem_cut (N : ℕ) (v : ℝ) (z : Fin n → ℤ) :
      z ∈ gridSet G N (hCut v) ↔
        (∀ i : Fin n, 0 ≤ z i ∧ z i ≤ (N : ℤ)) ∧
        (∀ i j : Fin n, eP i < eP j → z i ≤ z j) ∧
        ((z y₀ : ℝ) - (z x₀ : ℝ) ≤ (N : ℝ) * v) := by
    rw [mem_gridSet]
    constructor
    · intro hz
      refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
      · obtain ⟨e₁, he₁⟩ := List.mem_iff_get.mp (hlow_mem i)
        have h1 := hz e₁
        simp only [diffOpZ, G, hCut, he₁, evalVert, zero_sub, Option.getD_some, mul_zero,
          Int.cast_neg] at h1
        obtain ⟨e₂, he₂⟩ := List.mem_iff_get.mp (hup_mem i)
        have h2 := hz e₂
        simp only [diffOpZ, G, hCut, he₂, evalVert, sub_zero, Option.getD_some, mul_one] at h2
        exact ⟨by exact_mod_cast (show (0 : ℝ) ≤ (z i : ℝ) by linarith),
          by exact_mod_cast h2⟩
      · obtain ⟨e, he⟩ := List.mem_iff_get.mp (hord_mem i j hij)
        have h1 := hz e
        simp only [diffOpZ, G, hCut, he, evalVert, Option.getD_some, mul_zero, Int.cast_sub] at h1
        exact_mod_cast (show (z i : ℝ) ≤ (z j : ℝ) by linarith)
      · have h0 := hz ⟨0, Nat.succ_pos _⟩
        simp only [diffOpZ, G, hCut, edgeList, List.get_eq_getElem, List.getElem_cons_zero,
          evalVert, Option.getD_none, Int.cast_sub] at h0
        exact h0
    · rintro ⟨hbox, hord, hcut⟩ e
      have hmem : edgeList.get e ∈ edgeList := List.get_mem _ _
      generalize hget : edgeList.get e = t at hmem
      have hgoal : (diffOpZ G e z : ℝ) ≤ (N : ℝ) * hCut v e ↔
          ((evalVert z t.2.1 - evalVert z t.1 : ℤ) : ℝ) ≤ (N : ℝ) * t.2.2.getD v := by
        simp only [diffOpZ, G, hCut, hget]
      rw [hgoal]
      simp only [edgeList, List.mem_cons, List.mem_append] at hmem
      rcases hmem with rfl | ((hlow | hup) | ho)
      · simpa [evalVert] using hcut
      · rcases List.mem_map.mp hlow with ⟨i, _, rfl⟩
        simp only [evalVert, zero_sub, Option.getD_some, mul_zero, Int.cast_neg]
        have h1 : (0 : ℝ) ≤ (z i : ℝ) := by exact_mod_cast (hbox i).1
        linarith
      · rcases List.mem_map.mp hup with ⟨i, _, rfl⟩
        simp only [evalVert, sub_zero, Option.getD_some, mul_one]
        exact_mod_cast (hbox i).2
      · rcases List.mem_filterMap.mp ho with ⟨⟨i, j⟩, _, hp⟩
        split_ifs at hp with hij
        cases hp
        simp only [evalVert, Option.getD_some, mul_zero, Int.cast_sub]
        have h1 : (z i : ℝ) ≤ (z j : ℝ) := by exact_mod_cast hord i j hij
        linarith
  -- Define `A(v) := W_G G (hCut v) * n! / extCount P`
  let A (v : ℝ) : ℝ := W_G G (hCut v) * (Nat.factorial n : ℝ) / (extCount P : ℝ)
  -- Midpoint log-concavity of `A`:
  have hA_mid (s t : ℝ) : A s * A t ≤ A ((s + t) / 2) ^ 2 := by
    have hmid_eq : (fun e : Fin G.E => (hCut s e + hCut t e) / 2) = hCut ((s + t) / 2) := by
      funext e
      dsimp only [hCut]
      cases (edgeList.get e).2.2 with
      | none => simp
      | some c => simp
    have hwg := W_G_midpoint_log_concave G (hCut s) (hCut t)
    rw [hmid_eq] at hwg
    dsimp only [A]
    have hscale : (0 : ℝ) ≤ ((Nat.factorial n : ℝ) / (extCount P : ℝ)) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hwg hscale
    calc
      (W_G G (hCut s) * (Nat.factorial n : ℝ) / (extCount P : ℝ)) *
          (W_G G (hCut t) * (Nat.factorial n : ℝ) / (extCount P : ℝ))
          = (W_G G (hCut s) * W_G G (hCut t)) * ((Nat.factorial n : ℝ) / (extCount P : ℝ)) ^ 2 := by ring
      _ ≤ W_G G (hCut ((s + t) / 2)) ^ 2 * ((Nat.factorial n : ℝ) / (extCount P : ℝ)) ^ 2 := hmul
      _ = (W_G G (hCut ((s + t) / 2)) * (Nat.factorial n : ℝ) / (extCount P : ℝ)) ^ 2 := by ring
  -- Helper: Partition strict positive grid points of `gridSet G N (hCut v)` by `LinearExt P`!
  let StrictPos (N : ℕ) (v : ℝ) : Finset (Fin n → ℤ) :=
    (gridSet G N (hCut v)).filter (fun z => (∀ i : Fin n, 1 ≤ z i) ∧ Function.Injective z)
  have hgrid_approx (N : ℕ) (hN : 1 ≤ N) (v : ℝ) :
      ((StrictPos N v).card : ℝ) / (N : ℝ) ^ n ≤ Q_N G N (hCut v) ∧
      Q_N G N (hCut v) ≤ ((StrictPos N v).card : ℝ) / (N : ℝ) ^ n +
        ((n + n * n : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (n - 1) / (N : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hsub1 : StrictPos N v ⊆ gridSet G N (hCut v) := Finset.filter_subset _ _
    let Cube := Fintype.piFinset (fun _ : Fin n => Finset.Icc (0 : ℤ) (N : ℤ))
    let Bad := Cube.filter (fun z => (∃ i : Fin n, z i = 0) ∨ ¬ Function.Injective z)
    have hsub2 : gridSet G N (hCut v) ⊆ StrictPos N v ∪ Bad := by
      intro z hz
      have hbox := ((hmem_cut N v z).mp hz).1
      have hCube : z ∈ Cube := Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr (hbox i))
      by_cases hsp : (∀ i : Fin n, 1 ≤ z i) ∧ Function.Injective z
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hsp⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hCube, ?_⟩)
        by_cases hall : ∀ i : Fin n, 1 ≤ z i
        · exact Or.inr (fun hinj => hsp ⟨hall, hinj⟩)
        · push Not at hall
          rcases hall with ⟨i, hi⟩
          have h0 := (hbox i).1
          exact Or.inl ⟨i, by omega⟩
    have hc2 : (gridSet G N (hCut v)).card ≤ (StrictPos N v).card + (n + n * n) * (N + 1) ^ (n - 1) :=
      ((Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add_left (card_nonstrict_tuples_le n N) _)
    constructor
    · unfold Q_N
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub1)
        (pow_nonneg hNpos.le _)
    · unfold Q_N
      have hc2R : ((gridSet G N (hCut v)).card : ℝ) ≤ ((StrictPos N v).card : ℝ) +
          ((n + n * n : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (n - 1) := by exact_mod_cast hc2
      have hpow : (N : ℝ) ^ n = (N : ℝ) ^ (n - 1) * (N : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hn1]
      have hrew : ((n + n * n : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (n - 1) / (N : ℝ) ^ n =
          ((n + n * n : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (n - 1) / (N : ℝ) := by
        rw [hpow, div_pow]
        field_simp [(pow_pos hNpos (n - 1)).ne', hNpos.ne']
      calc
        ((gridSet G N (hCut v)).card : ℝ) / (N : ℝ) ^ n
            ≤ (((StrictPos N v).card : ℝ) +
                ((n + n * n : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (n - 1)) / (N : ℝ) ^ n :=
              div_le_div_of_nonneg_right hc2R (pow_nonneg hNpos.le _)
        _ = ((StrictPos N v).card : ℝ) / (N : ℝ) ^ n +
              ((n + n * n : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (n - 1) / (N : ℝ) ^ n := add_div _ _ _
        _ = _ := by rw [hrew]
  have herr_tend : Tendsto
      (fun N : ℕ => ((n + n * n : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (n - 1) / (N : ℝ))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 1) := by
      have heq : (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / (N : ℝ)) =ᶠ[atTop]
          (fun N : ℕ => (1 : ℝ) + (1 : ℝ) / (N : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        push_cast; field_simp [hNpos.ne']
      rw [Filter.tendsto_congr' heq]
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun N : ℕ => ((n + n * n : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (n - 1))
        atTop (nhds (((n + n * n : ℕ) : ℝ) * 1 ^ (n - 1))) := (h1.pow (n - 1)).const_mul _
    exact h2.div_atTop tendsto_natCast_atTop_atTop
  -- Bijection between `StrictPos N v` and pairs `(L : LinearExt P, s : StrictSeq n N)` satisfying the cut!
  have hStrictPos_card (N : ℕ) (v : ℝ) :
      (StrictPos N v).card = ∑ L : LinearExt P,
        (Finset.univ.filter (fun s : StrictSeq n N =>
          (s.1 (L.toEquiv.symm y) : ℝ) - (s.1 (L.toEquiv.symm x) : ℝ) ≤ (N : ℝ) * v)).card := by
    let Target := Σ L : LinearExt P,
      {s : StrictSeq n N // (s.1 (L.toEquiv.symm y) : ℝ) - (s.1 (L.toEquiv.symm x) : ℝ) ≤ (N : ℝ) * v}
    let toF : {z : Fin n → ℤ // z ∈ StrictPos N v} → Target := fun ⟨z, hz⟩ =>
      have hz1 := (Finset.mem_filter.mp hz).1
      have hsp := (Finset.mem_filter.mp hz).2
      have hcut := (hmem_cut N v z).mp hz1
      let k : P → ℕ := fun p => (z (eP.symm p)).toNat
      have hkinj : Function.Injective k := by
        intro a b hab
        dsimp only [k] at hab
        have ha1 := hsp.1 (eP.symm a)
        have hb1 := hsp.1 (eP.symm b)
        have heq : z (eP.symm a) = z (eP.symm b) := by omega
        exact eP.symm.injective (hsp.2 heq)
      have hksmono : StrictMono k := by
        intro a b hab
        have hle := hcut.2.1 (eP.symm a) (eP.symm b) (by simpa using hab)
        have hne : z (eP.symm a) ≠ z (eP.symm b) := fun e => hab.ne (eP.symm.injective (hsp.2 e))
        have ha1 := hsp.1 (eP.symm a)
        have hb1 := hsp.1 (eP.symm b)
        dsimp only [k]; omega
      let L : LinearExt P := LinearExt.ofKey k hkinj hksmono
      let sfn : Fin n → ℕ := fun r => k (L.toEquiv r)
      have hs_smono : StrictMono sfn := by
        intro r₁ r₂ hr
        have hrb : rankOf L (L.toEquiv r₁) < rankOf L (L.toEquiv r₂) := by
          change (L.toEquiv.symm (L.toEquiv r₁)).val < (L.toEquiv.symm (L.toEquiv r₂)).val
          simpa using hr
        exact (LinearExt.ofKey_before k hkinj hksmono _ _).mp hrb
      have hs_bd : ∀ r : Fin n, 1 ≤ sfn r ∧ sfn r ≤ N := fun r => by
        have h1 := hsp.1 (eP.symm (L.toEquiv r))
        have h2 := (hcut.1 (eP.symm (L.toEquiv r))).2
        dsimp only [sfn, k]; omega
      have hs_cut : (sfn (L.toEquiv.symm y) : ℝ) - (sfn (L.toEquiv.symm x) : ℝ) ≤ (N : ℝ) * v := by
        have hy : (sfn (L.toEquiv.symm y) : ℝ) = (z y₀ : ℝ) := by
          dsimp only [sfn, k, y₀]; rw [Equiv.apply_symm_apply]
          have h1 := hsp.1 (eP.symm y)
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        have hx : (sfn (L.toEquiv.symm x) : ℝ) = (z x₀ : ℝ) := by
          dsimp only [sfn, k, x₀]; rw [Equiv.apply_symm_apply]
          have h1 := hsp.1 (eP.symm x)
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hy, hx]; exact hcut.2.2
      ⟨L, ⟨⟨sfn, hs_smono, hs_bd⟩, hs_cut⟩⟩
    let invF : Target → {z : Fin n → ℤ // z ∈ StrictPos N v} := fun ⟨L, ⟨s, hscut⟩⟩ =>
      let z : Fin n → ℤ := fun i => (s.1 (L.toEquiv.symm (eP i)) : ℤ)
      have hz_mem : z ∈ StrictPos N v := by
        refine Finset.mem_filter.mpr ⟨(hmem_cut N v z).mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · intro i
          have hb := s.2.2 (L.toEquiv.symm (eP i))
          dsimp only [z]; omega
        · intro i j hij
          have hm : L.toEquiv.symm (eP i) ≤ L.toEquiv.symm (eP j) := L.mono _ _ hij.le
          dsimp only [z]
          exact_mod_cast s.2.1.monotone hm
        · dsimp only [z, y₀, x₀]
          simp only [Equiv.apply_symm_apply, Int.cast_natCast]
          exact hscut
        · intro i; have hb := s.2.2 (L.toEquiv.symm (eP i)); dsimp only [z]; omega
        · intro i j heq
          dsimp only [z] at heq
          have hnat : s.1 (L.toEquiv.symm (eP i)) = s.1 (L.toEquiv.symm (eP j)) := by omega
          exact eP.injective (L.toEquiv.symm.injective (s.2.1.injective hnat))
      ⟨z, hz_mem⟩
    have htoF_before (z : {z : Fin n → ℤ // z ∈ StrictPos N v}) (a b : P) :
        rankOf (toF z).1 a < rankOf (toF z).1 b ↔
          (z.1 (eP.symm a)).toNat < (z.1 (eP.symm b)).toNat := by
      rcases z with ⟨z, hz⟩
      dsimp only [toF]
      exact LinearExt.ofKey_before _ _ _ a b
    have hbij : {z : Fin n → ℤ // z ∈ StrictPos N v} ≃ Target :=
      { toFun := toF
        invFun := invF
        left_inv := fun ⟨z, hz⟩ => by
          apply Subtype.ext; funext i
          have hsp := (Finset.mem_filter.mp hz).2
          have h1 := hsp.1 i
          dsimp only [toF, invF]
          rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
          exact Int.toNat_of_nonneg (by omega)
        right_inv := fun ⟨L, ⟨s, hscut⟩⟩ => by
          have hL_eq : (toF (invF ⟨L, ⟨s, hscut⟩⟩)).1 = L := by
            apply LinearExt.ext_before
            intro a b
            refine (htoF_before (invF ⟨L, ⟨s, hscut⟩⟩) a b).trans ?_
            change ((s.1 (L.toEquiv.symm (eP (eP.symm a))) : ℤ)).toNat <
              ((s.1 (L.toEquiv.symm (eP (eP.symm b))) : ℤ)).toNat ↔
              rankOf L a < rankOf L b
            simp only [Equiv.apply_symm_apply, Int.toNat_natCast]
            exact s.2.1.lt_iff_lt
          refine Sigma.ext hL_eq ?_
          apply (Subtype.heq_iff_coe_eq (fun _ => by rw [hL_eq])).mpr
          apply Subtype.ext
          funext r
          have hval : ((toF (invF ⟨L, ⟨s, hscut⟩⟩)).2.1.1 r) =
              s.1 (L.toEquiv.symm ((toF (invF ⟨L, ⟨s, hscut⟩⟩)).1.toEquiv r)) := by
            dsimp only [toF, invF]
            simp
          rw [hval, hL_eq, Equiv.symm_apply_apply] }
    have hcard := Fintype.card_congr hbij
    rw [Fintype.card_coe, Fintype.card_sigma] at hcard
    rw [hcard]
    refine Finset.sum_congr rfl (fun L _ => ?_)
    rw [Fintype.card_subtype]
  -- Evaluate `A(s)` for `0 ≤ s ≤ 1`
  have hA_pos_formula (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      A s = u + ∑ j ∈ Finset.Icc 1 (n - 1), probGap P x y (j : ℤ) * bernsteinTail n j s := by
    let K (N : ℕ) : ℕ := ⌊(N : ℝ) * s⌋₊
    have hK_le : ∀ᶠ N : ℕ in atTop, K N ≤ N := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact Nat.floor_le_of_le (by nlinarith)
    have hK_tend : Tendsto (fun N : ℕ => (K N : ℝ) / (N : ℝ)) atTop (nhds s) := by
      have hlo : ∀ᶠ N : ℕ in atTop, s - 1 / (N : ℝ) ≤ (K N : ℝ) / (N : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        rw [le_div_iff₀ hNpos]
        have h1 : (N : ℝ) * s - 1 < (K N : ℝ) := by linarith [Nat.lt_floor_add_one ((N : ℝ) * s)]
        have heq : (s - 1 / (N : ℝ)) * (N : ℝ) = (N : ℝ) * s - 1 := by field_simp [hNpos.ne']
        linarith
      have hhi : ∀ᶠ N : ℕ in atTop, (K N : ℝ) / (N : ℝ) ≤ s := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        rw [div_le_iff₀ hNpos]
        linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) hs0)]
      have ht1 : Tendsto (fun N : ℕ => s - 1 / (N : ℝ)) atTop (nhds s) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := s)).sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht1 tendsto_const_nhds hlo hhi
    -- Limit of `(StrictPos N s).card / N^n`
    have hstrict_tend : Tendsto (fun N : ℕ => ((StrictPos N s).card : ℝ) / (N : ℝ) ^ n) atTop
        (nhds ((∑ L : LinearExt P,
          if rankOf L y < rankOf L x then (1 : ℝ)
          else bernsteinTail n (rankOf L y - rankOf L x) s) / (Nat.factorial n : ℝ))) := by
      have hL_tend (L : LinearExt P) :
          Tendsto (fun N : ℕ =>
              ((Finset.univ.filter (fun z : StrictSeq n N =>
                (z.1 (L.toEquiv.symm y) : ℝ) - (z.1 (L.toEquiv.symm x) : ℝ) ≤ (N : ℝ) * s)).card : ℝ) /
                (N : ℝ) ^ n)
            atTop (nhds ((if rankOf L y < rankOf L x then (1 : ℝ)
              else bernsteinTail n (rankOf L y - rankOf L x) s) / (Nat.factorial n : ℝ))) := by
        by_cases hyx : rankOf L y < rankOf L x
        · simp only [hyx, ite_true]
          have h1 : Tendsto (fun N : ℕ => (Nat.choose N n : ℝ) / (N : ℝ) ^ n) atTop
              (nhds ((1 : ℝ) ^ n / (Nat.factorial n : ℝ))) :=
            tendsto_choose_div_pow n (by
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with N hN
              have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show 0 < N by omega).ne'
              exact (div_self hN0).symm)
          rw [one_pow] at h1
          refine h1.congr' ?_
          filter_upwards [eventually_ge_atTop n] with N hN
          have hall : Finset.univ.filter (fun z : StrictSeq n N =>
              (z.1 (L.toEquiv.symm y) : ℝ) - (z.1 (L.toEquiv.symm x) : ℝ) ≤ (N : ℝ) * s) =
              Finset.univ := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have hlt : z.1 (L.toEquiv.symm y) < z.1 (L.toEquiv.symm x) := z.2.1 hyx
            have hltR : (z.1 (L.toEquiv.symm y) : ℝ) < (z.1 (L.toEquiv.symm x) : ℝ) := by
              exact_mod_cast hlt
            have hNs : 0 ≤ (N : ℝ) * s := by positivity
            linarith
          rw [hall, Finset.card_univ, card_strictSeq]
        · simp only [hyx, ite_false]
          have hxy_lt : L.toEquiv.symm x < L.toEquiv.symm y :=
            lt_of_le_of_ne (le_of_not_gt hyx) (L.toEquiv.symm.injective.ne hxy.ne)
          have ht := tendsto_gap_sum_div_pow n (rankOf L y - rankOf L x) hK_le hK_tend
          refine ht.congr' ?_
          filter_upwards [eventually_ge_atTop n, hK_le] with N hN hKN
          congr 2
          have hfilt_eq :
              Finset.univ.filter (fun z : StrictSeq n N =>
                (z.1 (L.toEquiv.symm y) : ℝ) - (z.1 (L.toEquiv.symm x) : ℝ) ≤ (N : ℝ) * s) =
              Finset.univ.filter (fun z : StrictSeq n N =>
                z.1 (L.toEquiv.symm y) - z.1 (L.toEquiv.symm x) ≤ K N) := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hle_z : z.1 (L.toEquiv.symm x) ≤ z.1 (L.toEquiv.symm y) :=
              z.2.1.monotone hxy_lt.le
            rw [Nat.le_floor_iff (by positivity : 0 ≤ (N : ℝ) * s), Nat.cast_sub hle_z]
          rw [hfilt_eq]
          exact (card_strictSeq_gap_le hN hxy_lt (K N) hKN).symm
      have hsum := tendsto_finsetSum Finset.univ (fun L _ => hL_tend L)
      rw [← Finset.sum_div] at hsum
      refine hsum.congr (fun N => ?_)
      rw [hStrictPos_card N s, Nat.cast_sum, Finset.sum_div]
    have hW_eq : W_G G (hCut s) =
        (∑ L : LinearExt P,
          if rankOf L y < rankOf L x then (1 : ℝ)
          else bernsteinTail n (rankOf L y - rankOf L x) s) / (Nat.factorial n : ℝ) := by
      have hupper : Tendsto (fun N : ℕ => ((StrictPos N s).card : ℝ) / (N : ℝ) ^ n +
          ((n + n * n : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (n - 1) / (N : ℝ)) atTop
          (nhds ((∑ L : LinearExt P,
            if rankOf L y < rankOf L x then (1 : ℝ)
            else bernsteinTail n (rankOf L y - rankOf L x) s) / (Nat.factorial n : ℝ))) := by
        simpa only [add_zero] using hstrict_tend.add herr_tend
      have hQ_tend := tendsto_of_tendsto_of_tendsto_of_le_of_le' hstrict_tend hupper
        (by filter_upwards [eventually_ge_atTop 1] with N hN; exact (hgrid_approx N hN s).1)
        (by filter_upwards [eventually_ge_atTop 1] with N hN; exact (hgrid_approx N hN s).2)
      exact tendsto_nhds_unique (tendsto_Q_N_W_G G (hCut s)) hQ_tend
    -- Group sum over `L` into `u` and `probGap P x y j`
    dsimp only [A]
    rw [hW_eq, div_mul_cancel₀ _ hfac_pos.ne']
    have hsum_group :
        (∑ L : LinearExt P,
          if rankOf L y < rankOf L x then (1 : ℝ)
          else bernsteinTail n (rankOf L y - rankOf L x) s) / (extCount P : ℝ) =
        u + ∑ j ∈ Finset.Icc 1 (n - 1), probGap P x y (j : ℤ) * bernsteinTail n j s := by
      have hpart :
          (∑ L : LinearExt P,
            if rankOf L y < rankOf L x then (1 : ℝ)
            else bernsteinTail n (rankOf L y - rankOf L x) s) =
          ((Finset.univ.filter (fun L : LinearExt P => rankOf L y < rankOf L x)).card : ℝ) +
          ∑ j ∈ Finset.Icc 1 (n - 1),
            ((Finset.univ.filter (fun L : LinearExt P =>
              (rankOf L y : ℤ) - (rankOf L x : ℤ) = (j : ℤ))).card : ℝ) * bernsteinTail n j s := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun L : LinearExt P => rankOf L y < rankOf L x)]
        congr 1
        · have hcongr1 : ∑ L ∈ Finset.univ.filter (fun L : LinearExt P => rankOf L y < rankOf L x),
              (if rankOf L y < rankOf L x then (1 : ℝ)
               else bernsteinTail n (rankOf L y - rankOf L x) s) =
              ∑ _L ∈ Finset.univ.filter (fun L : LinearExt P => rankOf L y < rankOf L x), (1 : ℝ) :=
            Finset.sum_congr rfl (fun L hL => by simp [(Finset.mem_filter.mp hL).2])
          rw [hcongr1, Finset.sum_const, nsmul_eq_mul, mul_one]
        · have hmaps : ∀ L ∈ Finset.univ.filter (fun L : LinearExt P => ¬ rankOf L y < rankOf L x),
              rankOf L y - rankOf L x ∈ Finset.Icc 1 (n - 1) := by
            intro L hL
            have hnot := (Finset.mem_filter.mp hL).2
            have hne : rankOf L x ≠ rankOf L y := fun e => hxy.ne (rankOf_injective L e)
            have hlt : rankOf L x < rankOf L y := by omega
            have hylt := rankOf_lt_card L y
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hfeq :
              (Finset.univ.filter (fun L : LinearExt P => ¬ rankOf L y < rankOf L x)).filter
                (fun L => rankOf L y - rankOf L x = j) =
              Finset.univ.filter (fun L : LinearExt P =>
                (rankOf L y : ℤ) - (rankOf L x : ℤ) = (j : ℤ)) := by
            ext L
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          have hcongr : ∑ L ∈ (Finset.univ.filter (fun L : LinearExt P => ¬ rankOf L y < rankOf L x)).filter
              (fun L => rankOf L y - rankOf L x = j),
              (if rankOf L y < rankOf L x then (1 : ℝ)
               else bernsteinTail n (rankOf L y - rankOf L x) s) =
              ∑ _L ∈ (Finset.univ.filter (fun L : LinearExt P => ¬ rankOf L y < rankOf L x)).filter
                (fun L => rankOf L y - rankOf L x = j), bernsteinTail n j s := by
            refine Finset.sum_congr rfl (fun L hL => ?_)
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2
            have h2 := (Finset.mem_filter.mp hL).2
            simp [h1, h2]
          rw [hcongr, hfeq, Finset.sum_const, nsmul_eq_mul]
      rw [hpart, add_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [probGap, probEvent, mul_div_right_comm]
    exact hsum_group
  -- Evaluate `A(-s)` for `0 ≤ s ≤ 1`
  have hA_neg_formula (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      A (-s) = ∑ j ∈ Finset.Icc 1 (n - 1), probGap P y x (j : ℤ) * (1 - bernsteinTail n j s) := by
    by_cases hs_zero : s = 0
    · subst hs_zero
      rw [neg_zero, hA_pos_formula 0 le_rfl zero_le_one]
      have h0 : ∑ j ∈ Finset.Icc 1 (n - 1), probGap P x y (j : ℤ) * bernsteinTail n j 0 = 0 :=
        Finset.sum_eq_zero (fun j hj => by rw [bernsteinTail_zero_arg n j (Finset.mem_Icc.mp hj).1, mul_zero])
      rw [h0, add_zero]
      have h1 : ∑ j ∈ Finset.Icc 1 (n - 1), probGap P y x (j : ℤ) * (1 - bernsteinTail n j 0) =
          ∑ j ∈ Finset.Icc 1 (n - 1), probGap P y x (j : ℤ) :=
        Finset.sum_congr rfl (fun j hj => by
          rw [bernsteinTail_zero_arg n j (Finset.mem_Icc.mp hj).1, sub_zero, mul_one])
      rw [h1]
      -- `u = probLt P y x = ∑ j ∈ Icc 1 (n - 1), probGap P y x j`
      change probEvent P (fun L => rankOf L y < rankOf L x) = _
      simp only [probGap, probEvent, ← Finset.sum_div]
      congr 1
      norm_cast
      have hmaps : ∀ L ∈ Finset.univ.filter (fun L : LinearExt P => rankOf L y < rankOf L x),
          rankOf L x - rankOf L y ∈ Finset.Icc 1 (n - 1) := by
        intro L hL
        have hlt := (Finset.mem_filter.mp hL).2
        have hxlt := rankOf_lt_card L x
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj1 := (Finset.mem_Icc.mp hj).1
      congr 1
      ext L
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact nat_sub_iff_subNatNat hj1
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
      let K' (N : ℕ) : ℕ := ⌈(N : ℝ) * s⌉₊ - 1
      have hK'_le : ∀ᶠ N : ℕ in atTop, K' N ≤ N := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have h1 : ⌈(N : ℝ) * s⌉₊ ≤ N := Nat.ceil_le.mpr (by nlinarith)
        dsimp only [K']; omega
      have hK'_tend : Tendsto (fun N : ℕ => (K' N : ℝ) / (N : ℝ)) atTop (nhds s) := by
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / s)
        have hlo : ∀ᶠ N : ℕ in atTop, s - 1 / (N : ℝ) ≤ (K' N : ℝ) / (N : ℝ) := by
          filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
          have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
          have hNs1 : 1 ≤ (N : ℝ) * s := by
            have h1 : 1 / s < (N : ℝ) := hN₀.trans_le (by exact_mod_cast le_trans (le_max_left _ _) hN)
            linarith [(div_lt_iff₀ hs_pos).mp h1]
          have hceil1 : 1 ≤ ⌈(N : ℝ) * s⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
          dsimp only [K']
          rw [Nat.cast_sub hceil1, Nat.cast_one, le_div_iff₀ hNpos]
          have heq : (s - 1 / (N : ℝ)) * (N : ℝ) = (N : ℝ) * s - 1 := by field_simp [hNpos.ne']
          linarith [Nat.le_ceil ((N : ℝ) * s)]
        have hhi : ∀ᶠ N : ℕ in atTop, (K' N : ℝ) / (N : ℝ) ≤ s := by
          filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
          have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
          have hNs1 : 1 ≤ (N : ℝ) * s := by
            have h1 : 1 / s < (N : ℝ) := hN₀.trans_le (by exact_mod_cast le_trans (le_max_left _ _) hN)
            linarith [(div_lt_iff₀ hs_pos).mp h1]
          have hceil1 : 1 ≤ ⌈(N : ℝ) * s⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
          dsimp only [K']
          rw [Nat.cast_sub hceil1, Nat.cast_one, div_le_iff₀ hNpos]
          linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (N : ℝ) * s)]
        have ht1 : Tendsto (fun N : ℕ => s - 1 / (N : ℝ)) atTop (nhds s) := by
          simpa only [sub_zero] using (tendsto_const_nhds (x := s)).sub
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht1 tendsto_const_nhds hlo hhi
      have hstrict_tend : Tendsto (fun N : ℕ => ((StrictPos N (-s)).card : ℝ) / (N : ℝ) ^ n) atTop
          (nhds ((∑ L : LinearExt P,
            if rankOf L y < rankOf L x then 1 - bernsteinTail n (rankOf L x - rankOf L y) s
            else 0) / (Nat.factorial n : ℝ))) := by
        have hL_tend (L : LinearExt P) :
            Tendsto (fun N : ℕ =>
                ((Finset.univ.filter (fun z : StrictSeq n N =>
                  (z.1 (L.toEquiv.symm y) : ℝ) - (z.1 (L.toEquiv.symm x) : ℝ) ≤ (N : ℝ) * (-s))).card : ℝ) /
                  (N : ℝ) ^ n)
              atTop (nhds ((if rankOf L y < rankOf L x then
                1 - bernsteinTail n (rankOf L x - rankOf L y) s else 0) / (Nat.factorial n : ℝ))) := by
          by_cases hyx : rankOf L y < rankOf L x
          · simp only [hyx, ite_true]
            have h1 : Tendsto (fun N : ℕ => (Nat.choose N n : ℝ) / (N : ℝ) ^ n) atTop
                (nhds (1 / (Nat.factorial n : ℝ))) := by
              have := tendsto_choose_div_pow n (f := fun N => N) (s := 1) (by
                refine tendsto_const_nhds.congr' ?_
                filter_upwards [eventually_ge_atTop 1] with N hN
                have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show 0 < N by omega).ne'
                exact (div_self hN0).symm)
              simpa only [one_pow] using this
            have h2 := tendsto_gap_sum_div_pow n (rankOf L x - rankOf L y) hK'_le hK'_tend
            have hsub := h1.sub h2
            rw [← sub_div] at hsub
            refine hsub.congr' ?_
            obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / s)
            filter_upwards [eventually_ge_atTop (max n (max N₀ 1)), hK'_le] with N hN hK'N
            have hNn : n ≤ N := le_trans (le_max_left _ _) hN
            have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
            have hNs_pos : 0 < (N : ℝ) * s := mul_pos (by exact_mod_cast hN1) hs_pos
            have hceil1 : 1 ≤ ⌈(N : ℝ) * s⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hNs_pos).ne'
            have hfilt_compl :
                (Finset.univ.filter (fun z : StrictSeq n N =>
                  (z.1 (L.toEquiv.symm y) : ℝ) - (z.1 (L.toEquiv.symm x) : ℝ) ≤ (N : ℝ) * (-s))).card +
                (Finset.univ.filter (fun z : StrictSeq n N =>
                  z.1 (L.toEquiv.symm x) - z.1 (L.toEquiv.symm y) ≤ K' N)).card = Nat.choose N n := by
              have hdisj : Disjoint
                  (Finset.univ.filter (fun z : StrictSeq n N =>
                    (z.1 (L.toEquiv.symm y) : ℝ) - (z.1 (L.toEquiv.symm x) : ℝ) ≤ (N : ℝ) * (-s)))
                  (Finset.univ.filter (fun z : StrictSeq n N =>
                    z.1 (L.toEquiv.symm x) - z.1 (L.toEquiv.symm y) ≤ K' N)) := by
                rw [Finset.disjoint_left]
                intro z h1 h2
                have ha := (Finset.mem_filter.mp h1).2
                have hb := (Finset.mem_filter.mp h2).2
                have hle_z : z.1 (L.toEquiv.symm y) ≤ z.1 (L.toEquiv.symm x) :=
                  z.2.1.monotone (le_of_lt hyx)
                have hge_ceil : ⌈(N : ℝ) * s⌉₊ ≤ z.1 (L.toEquiv.symm x) - z.1 (L.toEquiv.symm y) := by
                  rw [Nat.ceil_le, Nat.cast_sub hle_z]; linarith
                dsimp only [K'] at hb; omega
              have hunion :
                  Finset.univ.filter (fun z : StrictSeq n N =>
                    (z.1 (L.toEquiv.symm y) : ℝ) - (z.1 (L.toEquiv.symm x) : ℝ) ≤ (N : ℝ) * (-s)) ∪
                  Finset.univ.filter (fun z : StrictSeq n N =>
                    z.1 (L.toEquiv.symm x) - z.1 (L.toEquiv.symm y) ≤ K' N) = Finset.univ := by
                ext z
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                have hle_z : z.1 (L.toEquiv.symm y) ≤ z.1 (L.toEquiv.symm x) :=
                  z.2.1.monotone (le_of_lt hyx)
                by_cases hc : ⌈(N : ℝ) * s⌉₊ ≤ z.1 (L.toEquiv.symm x) - z.1 (L.toEquiv.symm y)
                · left
                  have h1 : (N : ℝ) * s ≤ ((z.1 (L.toEquiv.symm x) - z.1 (L.toEquiv.symm y) : ℕ) : ℝ) :=
                    Nat.ceil_le.mp hc
                  rw [Nat.cast_sub hle_z] at h1
                  linarith
                · right; dsimp only [K']; omega
              rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_strictSeq]
            rw [card_strictSeq_gap_le hNn hyx (K' N) hK'N] at hfilt_compl
            have hcomplR :
                ((Finset.univ.filter (fun z : StrictSeq n N =>
                  (z.1 (L.toEquiv.symm y) : ℝ) - (z.1 (L.toEquiv.symm x) : ℝ) ≤ (N : ℝ) * (-s))).card : ℝ) =
                (Nat.choose N n : ℝ) -
                ((∑ i ∈ Finset.Icc (rankOf L x - rankOf L y) n,
                  Nat.choose (K' N) i * Nat.choose (N - K' N) (n - i) : ℕ) : ℝ) := by
              have h1 : ((Finset.univ.filter (fun z : StrictSeq n N =>
                  (z.1 (L.toEquiv.symm y) : ℝ) - (z.1 (L.toEquiv.symm x) : ℝ) ≤ (N : ℝ) * (-s))).card : ℝ) +
                ((∑ i ∈ Finset.Icc (rankOf L x - rankOf L y) n,
                  Nat.choose (K' N) i * Nat.choose (N - K' N) (n - i) : ℕ) : ℝ) =
                (Nat.choose N n : ℝ) := by exact_mod_cast hfilt_compl
              linarith
            rw [hcomplR, sub_div]
          · simp only [hyx, ite_false, zero_div]
            have hxy_lt : L.toEquiv.symm x < L.toEquiv.symm y :=
              lt_of_le_of_ne (le_of_not_gt hyx) (L.toEquiv.symm.injective.ne hxy.ne)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with N hN
            have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
            have hempty : Finset.univ.filter (fun z : StrictSeq n N =>
                (z.1 (L.toEquiv.symm y) : ℝ) - (z.1 (L.toEquiv.symm x) : ℝ) ≤ (N : ℝ) * (-s)) = ∅ := by
              ext z
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, notMem_empty, iff_false, not_le]
              have hlt : z.1 (L.toEquiv.symm x) < z.1 (L.toEquiv.symm y) := z.2.1 hxy_lt
              have hltR : (z.1 (L.toEquiv.symm x) : ℝ) < (z.1 (L.toEquiv.symm y) : ℝ) := by
                exact_mod_cast hlt
              have hNs : 0 < (N : ℝ) * s := mul_pos hNpos hs_pos
              linarith
            rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
        have hsum := tendsto_finsetSum Finset.univ (fun L _ => hL_tend L)
        rw [← Finset.sum_div] at hsum
        refine hsum.congr (fun N => ?_)
        rw [hStrictPos_card N (-s), Nat.cast_sum, Finset.sum_div]
      have hW_eq : W_G G (hCut (-s)) =
          (∑ L : LinearExt P,
            if rankOf L y < rankOf L x then 1 - bernsteinTail n (rankOf L x - rankOf L y) s
            else 0) / (Nat.factorial n : ℝ) := by
        have hupper : Tendsto (fun N : ℕ => ((StrictPos N (-s)).card : ℝ) / (N : ℝ) ^ n +
            ((n + n * n : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (n - 1) / (N : ℝ)) atTop
            (nhds ((∑ L : LinearExt P,
              if rankOf L y < rankOf L x then 1 - bernsteinTail n (rankOf L x - rankOf L y) s
              else 0) / (Nat.factorial n : ℝ))) := by
          simpa only [add_zero] using hstrict_tend.add herr_tend
        have hQ_tend := tendsto_of_tendsto_of_tendsto_of_le_of_le' hstrict_tend hupper
          (by filter_upwards [eventually_ge_atTop 1] with N hN; exact (hgrid_approx N hN (-s)).1)
          (by filter_upwards [eventually_ge_atTop 1] with N hN; exact (hgrid_approx N hN (-s)).2)
        exact tendsto_nhds_unique (tendsto_Q_N_W_G G (hCut (-s))) hQ_tend
      dsimp only [A]
      rw [hW_eq, div_mul_cancel₀ _ hfac_pos.ne']
      have hpart :
          (∑ L : LinearExt P,
            if rankOf L y < rankOf L x then 1 - bernsteinTail n (rankOf L x - rankOf L y) s
            else 0) =
          ∑ j ∈ Finset.Icc 1 (n - 1),
            ((Finset.univ.filter (fun L : LinearExt P =>
              (rankOf L x : ℤ) - (rankOf L y : ℤ) = (j : ℤ))).card : ℝ) *
              (1 - bernsteinTail n j s) := by
        rw [← Finset.sum_filter]
        have hmaps : ∀ L ∈ Finset.univ.filter (fun L : LinearExt P => rankOf L y < rankOf L x),
            rankOf L x - rankOf L y ∈ Finset.Icc 1 (n - 1) := by
          intro L hL
          have hlt := (Finset.mem_filter.mp hL).2
          have hxlt := rankOf_lt_card L x
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj1 := (Finset.mem_Icc.mp hj).1
        have hfeq :
            (Finset.univ.filter (fun L : LinearExt P => rankOf L y < rankOf L x)).filter
              (fun L => rankOf L x - rankOf L y = j) =
            Finset.univ.filter (fun L : LinearExt P =>
              (rankOf L x : ℤ) - (rankOf L y : ℤ) = (j : ℤ)) := by
          ext L
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hcongr : ∑ L ∈ (Finset.univ.filter (fun L : LinearExt P => rankOf L y < rankOf L x)).filter
            (fun L => rankOf L x - rankOf L y = j),
            (1 - bernsteinTail n (rankOf L x - rankOf L y) s) =
            ∑ _L ∈ (Finset.univ.filter (fun L : LinearExt P => rankOf L y < rankOf L x)).filter
              (fun L => rankOf L x - rankOf L y = j), (1 - bernsteinTail n j s) := by
          refine Finset.sum_congr rfl (fun L hL => ?_)
          rw [(Finset.mem_filter.mp hL).2]
        rw [hcongr, hfeq, Finset.sum_const, nsmul_eq_mul]
      rw [hpart, Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [probGap, probEvent, mul_div_right_comm]
  -- Part 5: Values `A(0) = u`, `A(1) = 1`, `HasDerivAt A (n * β) 0`, tangent bound, MVT!
  have hA0 : A 0 = u := by
    rw [hA_pos_formula 0 le_rfl zero_le_one]
    have h0 : ∑ j ∈ Finset.Icc 1 (n - 1), probGap P x y (j : ℤ) * bernsteinTail n j 0 = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [bernsteinTail_zero_arg n j (Finset.mem_Icc.mp hj).1, mul_zero])
    linarith
  have hsum_pos_prob : ∑ j ∈ Finset.Icc 1 (n - 1), probGap P x y (j : ℤ) = 1 - u := by
    have htot := probLt_add_symm P hxy.ne
    have hxy_sum : probLt P x y = ∑ j ∈ Finset.Icc 1 (n - 1), probGap P x y (j : ℤ) := by
      change probEvent P (fun L => rankOf L x < rankOf L y) = _
      simp only [probGap, probEvent, ← Finset.sum_div]
      congr 1; norm_cast
      have hmaps : ∀ L ∈ Finset.univ.filter (fun L : LinearExt P => rankOf L x < rankOf L y),
          rankOf L y - rankOf L x ∈ Finset.Icc 1 (n - 1) := by
        intro L hL
        have hlt := (Finset.mem_filter.mp hL).2
        have hylt := rankOf_lt_card L y
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj1 := (Finset.mem_Icc.mp hj).1
      congr 1; ext L
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact nat_sub_iff_subNatNat hj1
    linarith
  have hA1 : A 1 = 1 := by
    rw [hA_pos_formula 1 zero_le_one le_rfl]
    have h1 : ∑ j ∈ Finset.Icc 1 (n - 1), probGap P x y (j : ℤ) * bernsteinTail n j 1 =
        ∑ j ∈ Finset.Icc 1 (n - 1), probGap P x y (j : ℤ) :=
      Finset.sum_congr rfl (fun j hj => by
        rw [bernsteinTail_one_arg n j (by have := (Finset.mem_Icc.mp hj).2; omega), mul_one])
    linarith
  have hA_le_one (v : ℝ) (hv : v ≤ 1) : A v ≤ 1 := by
    rw [← hA1]
    dsimp only [A]
    apply div_le_div_of_nonneg_right _ heP_pos.le
    apply mul_le_mul_of_nonneg_right _ hfac_pos.le
    apply W_G_mono G
    intro e
    dsimp only [hCut]
    cases (edgeList.get e).2.2 with
    | none => exact hv
    | some c => exact le_rfl
  -- Two-sided derivative of `A` at `0` equals `n * β`
  have hA_deriv0 : HasDerivAt A ((n : ℝ) * β) 0 := by
    let Fpos (s : ℝ) : ℝ := u + ∑ j ∈ Finset.Icc 1 (n - 1), probGap P x y (j : ℤ) * bernsteinTail n j s
    let Fneg (s : ℝ) : ℝ := ∑ j ∈ Finset.Icc 1 (n - 1), probGap P y x (j : ℤ) * (1 - bernsteinTail n j (-s))
    have hFpos_deriv : HasDerivAt Fpos ((n : ℝ) * β) 0 := by
      have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 (n - 1)) :
          HasDerivAt (fun s => probGap P x y (j : ℤ) * bernsteinTail n j s)
            (if j = 1 then (n : ℝ) * probGap P x y 1 else 0) 0 := by
        by_cases hj1 : j = 1
        · subst hj1
          simp only [ite_true, Nat.cast_one]
          have hd : HasDerivAt (bernsteinTail n 1) (n : ℝ) 0 := by
            have h1 : HasDerivAt (fun s : ℝ => 1 - (1 - s) ^ n) (n : ℝ) 0 := by
              have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) 0 := by
                simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
              have hpow := (hsub.pow n).const_sub 1
              convert hpow using 1
              simp
            exact h1.congr_of_eventuallyEq (Eventually.of_forall (fun s => bernsteinTail_one n hn1 s))
          convert hd.const_mul (probGap P x y 1) using 1
          ring
        · simp only [hj1, ite_false]
          have hj2 : 2 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
          simpa using (hasDerivAt_bernsteinTail_at_zero n j hj2).const_mul (probGap P x y (j : ℤ))
      have hsum := (HasDerivAt.fun_sum hterm).const_add u
      have hsum_val : (∑ j ∈ Finset.Icc 1 (n - 1), if j = 1 then (n : ℝ) * probGap P x y 1 else 0) =
          (n : ℝ) * β := by
        rw [Finset.sum_ite_eq']
        have h1mem : 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        simp only [h1mem, ite_true]
        have heq : probGap P x y 1 = β := by
          have hsym := probAdj_symm hxy
          dsimp only [β]
          rw [← hsym]
          exact probEvent_congr P (fun L => by omega)
        rw [heq]
      rwa [hsum_val] at hsum
    have hFneg_deriv : HasDerivAt Fneg ((n : ℝ) * β) 0 := by
      have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 (n - 1)) :
          HasDerivAt (fun s => probGap P y x (j : ℤ) * (1 - bernsteinTail n j (-s)))
            (if j = 1 then (n : ℝ) * probGap P y x 1 else 0) 0 := by
        by_cases hj1 : j = 1
        · subst hj1
          simp only [ite_true, Nat.cast_one]
          have hd : HasDerivAt (fun s => 1 - bernsteinTail n 1 (-s)) (n : ℝ) 0 := by
            have h1 : HasDerivAt (fun s : ℝ => (1 + s) ^ n) (n : ℝ) 0 := by
              have hadd : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := by
                simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
              simpa using hadd.fun_pow n
            exact h1.congr_of_eventuallyEq (Eventually.of_forall (fun s => by
              dsimp only; rw [bernsteinTail_one n hn1 (-s)]; ring))
          convert hd.const_mul (probGap P y x 1) using 1
          ring
        · simp only [hj1, ite_false]
          have hj2 : 2 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
          have hcomp : HasDerivAt (fun s : ℝ => bernsteinTail n j (-s)) 0 0 := by
            have h0 : HasDerivAt (bernsteinTail n j) 0 (-(0 : ℝ)) := by
              simpa using hasDerivAt_bernsteinTail_at_zero n j hj2
            have hc := HasDerivAt.comp (0 : ℝ) h0 (hasDerivAt_neg (0 : ℝ))
            rw [zero_mul] at hc
            exact hc
          simpa using (hcomp.const_sub 1).const_mul (probGap P y x (j : ℤ))
      have hsum := HasDerivAt.fun_sum hterm
      have hsum_val : (∑ j ∈ Finset.Icc 1 (n - 1), if j = 1 then (n : ℝ) * probGap P y x 1 else 0) =
          (n : ℝ) * β := by
        rw [Finset.sum_ite_eq']
        have h1mem : 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        simp only [h1mem, ite_true]
        have heq : probGap P y x 1 = β := probEvent_congr P (fun L => by omega)
        rw [heq]
      rwa [hsum_val] at hsum
    have hright : HasDerivWithinAt A ((n : ℝ) * β) (Set.Ici 0) 0 := by
      refine hFpos_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · have hIco : Set.Ico (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
          Ico_mem_nhdsGE zero_lt_one
        filter_upwards [hIco] with s hs
        exact hA_pos_formula s hs.1 hs.2.le
      · exact hA_pos_formula 0 le_rfl zero_le_one
    have hleft : HasDerivWithinAt A ((n : ℝ) * β) (Set.Iic 0) 0 := by
      refine hFneg_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · have hIoc : Set.Ioc (-1 : ℝ) 0 ∈ nhdsWithin (0 : ℝ) (Set.Iic 0) :=
          Ioc_mem_nhdsLE (by norm_num)
        filter_upwards [hIoc] with s hs
        have h := hA_neg_formula (-s) (by linarith [hs.2]) (by linarith [hs.1])
        simpa [Fneg] using h
      · have h := hA_neg_formula 0 le_rfl zero_le_one
        simpa [Fneg] using h
    have hunion : HasDerivWithinAt A ((n : ℝ) * β) (Set.Iic 0 ∪ Set.Ici 0) 0 :=
      hleft.union hright
    rw [Set.Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  -- Global tangent bound `A(v) ≤ u * exp(c * v)` for all `v ∈ ℝ`!
  let c : ℝ := (n : ℝ) * β / u
  have hc_pos : 0 < c := div_pos (mul_pos hn_pos hβ0) hu0
  have hA_exp_bound (v : ℝ) : A v ≤ u * Real.exp (c * v) := by
    by_cases hv0 : v = 0
    · subst hv0; simp [hA0]
    by_cases hAv0 : A v ≤ 0
    · exact hAv0.trans (mul_pos hu0 (Real.exp_pos _)).le
    have hAv_pos : 0 < A v := lt_of_not_ge hAv0
    have hiter : ∀ k : ℕ, 0 < A (v / (2 : ℝ) ^ k) ∧
        Real.log (A v) - Real.log u ≤ (2 : ℝ) ^ k * (Real.log (A (v / (2 : ℝ) ^ k)) - Real.log u) := by
      intro k
      induction k with
      | zero => simpa using hAv_pos
      | succ k ih =>
        have hmid := hA_mid 0 (v / (2 : ℝ) ^ k)
        have harg : (0 + v / (2 : ℝ) ^ k) / 2 = v / (2 : ℝ) ^ (k + 1) := by
          rw [pow_succ]; ring
        rw [hA0, harg] at hmid
        have hprod_pos : 0 < u * A (v / (2 : ℝ) ^ k) := mul_pos hu0 ih.1
        have hAn_nn : 0 ≤ A (v / (2 : ℝ) ^ (k + 1)) := by
          dsimp only [A]
          exact div_nonneg (mul_nonneg (W_G_nonneg G _) hfac_pos.le) heP_pos.le
        have hAn_pos : 0 < A (v / (2 : ℝ) ^ (k + 1)) := by
          by_contra hle0
          have heq0 : A (v / (2 : ℝ) ^ (k + 1)) = 0 := le_antisymm (le_of_not_gt hle0) hAn_nn
          rw [heq0, zero_pow two_ne_zero] at hmid
          linarith
        refine ⟨hAn_pos, ?_⟩
        have hlog := Real.log_le_log hprod_pos hmid
        rw [Real.log_mul hu0.ne' ih.1.ne', Real.log_pow] at hlog
        have hstep : Real.log (A (v / (2 : ℝ) ^ k)) - Real.log u ≤
            2 * (Real.log (A (v / (2 : ℝ) ^ (k + 1))) - Real.log u) := by
          push_cast at hlog; linarith
        calc
          Real.log (A v) - Real.log u
              ≤ (2 : ℝ) ^ k * (Real.log (A (v / (2 : ℝ) ^ k)) - Real.log u) := ih.2
          _ ≤ (2 : ℝ) ^ k * (2 * (Real.log (A (v / (2 : ℝ) ^ (k + 1))) - Real.log u)) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (2 : ℝ) ^ (k + 1) * (Real.log (A (v / (2 : ℝ) ^ (k + 1))) - Real.log u) := by
              rw [pow_succ]; ring
    have hlogA_deriv : HasDerivAt (fun t => Real.log (A t)) c 0 := by
      have h1 := hA_deriv0.log (by rw [hA0]; exact hu0.ne')
      simpa only [hA0, c] using h1
    have hslope : Tendsto (fun k : ℕ =>
        (2 : ℝ) ^ k * (Real.log (A (v / (2 : ℝ) ^ k)) - Real.log u)) atTop (nhds (c * v)) := by
      have hseq0 : Tendsto (fun k : ℕ => v / (2 : ℝ) ^ k) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      have hne0 : ∀ᶠ k : ℕ in atTop, v / (2 : ℝ) ^ k ≠ 0 :=
        Eventually.of_forall (fun k => div_ne_zero hv0 (pow_ne_zero k two_ne_zero))
      have hdq := (hasDerivAt_iff_tendsto_slope.mp hlogA_deriv).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq0
          (by filter_upwards [hne0] with k hk; exact hk))
      have hmul := hdq.mul_const v
      refine hmul.congr (fun k => ?_)
      simp only [Function.comp_apply, slope_def_field, sub_zero, hA0]
      have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      field_simp [hv0, h2k]
    have hlog_le : Real.log (A v) - Real.log u ≤ c * v :=
      ge_of_tendsto hslope (Eventually.of_forall (fun k => (hiter k).2))
    have hlog_le' : Real.log (A v) ≤ Real.log (u * Real.exp (c * v)) := by
      rw [Real.log_mul hu0.ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith
    exact (Real.log_le_log_iff hAv_pos (mul_pos hu0 (Real.exp_pos _))).mp hlog_le'
  -- Cutoff `v_* = log (1 / u) / c ∈ (0, 1]`
  let vstar : ℝ := Real.log (1 / u) / c
  have hu1 : u < 1 := by linarith
  have hvstar_pos : 0 < vstar := div_pos (Real.log_pos ((one_lt_div hu0).mpr hu1)) hc_pos
  have hvstar_le1 : vstar ≤ 1 := by
    have h1 := hA_exp_bound 1
    rw [hA1, mul_one] at h1
    have h2 : 1 / u ≤ Real.exp c := (div_le_iff₀ hu0).mpr (by linarith)
    have h3 : Real.log (1 / u) ≤ c := by
      rw [← Real.log_exp c]
      exact Real.log_le_log (div_pos one_pos hu0) h2
    exact (div_le_one hc_pos).mpr h3
  -- Explicit polynomial antiderivatives `P_+` and `P_-`!
  let Ppos (s : ℝ) : ℝ :=
    ∑ j ∈ Finset.Icc 1 (n - 1), probGap P x y (j : ℤ) *
      (∑ i ∈ Finset.range j, bernsteinTail (n + 1) (i + 1) s / ((n + 1 : ℕ) : ℝ))
  let Pneg (s : ℝ) : ℝ :=
    ∑ j ∈ Finset.Icc 1 (n - 1), probGap P y x (j : ℤ) *
      (∑ i ∈ Finset.range j, bernsteinTail (n + 1) (i + 1) s / ((n + 1 : ℕ) : ℝ))
  have hPpos0 : Ppos 0 = 0 := by
    dsimp only [Ppos]
    apply Finset.sum_eq_zero; intro j _
    have h0 : ∑ i ∈ Finset.range j, bernsteinTail (n + 1) (i + 1) 0 / ((n + 1 : ℕ) : ℝ) = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [bernsteinTail_zero_arg (n + 1) (i + 1) (Nat.succ_pos i), zero_div])
    rw [h0, mul_zero]
  have hPneg0 : Pneg 0 = 0 := by
    dsimp only [Pneg]
    apply Finset.sum_eq_zero; intro j _
    have h0 : ∑ i ∈ Finset.range j, bernsteinTail (n + 1) (i + 1) 0 / ((n + 1 : ℕ) : ℝ) = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [bernsteinTail_zero_arg (n + 1) (i + 1) (Nat.succ_pos i), zero_div])
    rw [h0, mul_zero]
  have hPpos1 : Ppos 1 =
      (∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * probGap P x y (j : ℤ)) / ((n + 1 : ℕ) : ℝ) := by
    dsimp only [Ppos]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjn := (Finset.mem_Icc.mp hj).2
    have hsum1 : ∑ i ∈ Finset.range j, bernsteinTail (n + 1) (i + 1) 1 / ((n + 1 : ℕ) : ℝ) =
        (j : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      have hcongr : ∀ i ∈ Finset.range j,
          bernsteinTail (n + 1) (i + 1) 1 / ((n + 1 : ℕ) : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) := by
        intro i hi
        have hij : i < j := Finset.mem_range.mp hi
        rw [bernsteinTail_one_arg (n + 1) (i + 1) (by omega)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hsum1]; ring
  have hPneg1 : Pneg 1 =
      (∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * probGap P y x (j : ℤ)) / ((n + 1 : ℕ) : ℝ) := by
    dsimp only [Pneg]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjn := (Finset.mem_Icc.mp hj).2
    have hsum1 : ∑ i ∈ Finset.range j, bernsteinTail (n + 1) (i + 1) 1 / ((n + 1 : ℕ) : ℝ) =
        (j : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      have hcongr : ∀ i ∈ Finset.range j,
          bernsteinTail (n + 1) (i + 1) 1 / ((n + 1 : ℕ) : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) := by
        intro i hi
        have hij : i < j := Finset.mem_range.mp hi
        rw [bernsteinTail_one_arg (n + 1) (i + 1) (by omega)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hsum1]; ring
  have hPpos_deriv (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : HasDerivAt Ppos (1 - A s) s := by
    have hinner (j : ℕ) (hj : j ∈ Finset.Icc 1 (n - 1)) :
        HasDerivAt (fun t => ∑ i ∈ Finset.range j, bernsteinTail (n + 1) (i + 1) t / ((n + 1 : ℕ) : ℝ))
          (1 - bernsteinTail n j s) s := by
      have hjn := (Finset.mem_Icc.mp hj).2
      have hterm (i : ℕ) (hi : i ∈ Finset.range j) :
          HasDerivAt (fun t => bernsteinTail (n + 1) (i + 1) t / ((n + 1 : ℕ) : ℝ))
            ((Nat.choose n i : ℝ) * s ^ i * (1 - s) ^ (n - i)) s := by
        have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
        have hd := (hasDerivAt_bernsteinTail_succ n i hin s).div_const ((n + 1 : ℕ) : ℝ)
        convert hd using 1
        have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hpos]
      have hsum := HasDerivAt.fun_sum hterm
      rwa [← bernsteinTail_eq_one_sub n j (by omega) s] at hsum
    have hsum := HasDerivAt.fun_sum (fun j hj => (hinner j hj).const_mul (probGap P x y (j : ℤ)))
    convert hsum using 1
    rw [hA_pos_formula s hs0 hs1]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_pos_prob]
    ring
  have hPneg_deriv (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : HasDerivAt Pneg (A (-s)) s := by
    have hinner (j : ℕ) (hj : j ∈ Finset.Icc 1 (n - 1)) :
        HasDerivAt (fun t => ∑ i ∈ Finset.range j, bernsteinTail (n + 1) (i + 1) t / ((n + 1 : ℕ) : ℝ))
          (1 - bernsteinTail n j s) s := by
      have hjn := (Finset.mem_Icc.mp hj).2
      have hterm (i : ℕ) (hi : i ∈ Finset.range j) :
          HasDerivAt (fun t => bernsteinTail (n + 1) (i + 1) t / ((n + 1 : ℕ) : ℝ))
            ((Nat.choose n i : ℝ) * s ^ i * (1 - s) ^ (n - i)) s := by
        have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
        have hd := (hasDerivAt_bernsteinTail_succ n i hin s).div_const ((n + 1 : ℕ) : ℝ)
        convert hd using 1
        have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hpos]
      have hsum := HasDerivAt.fun_sum hterm
      rwa [← bernsteinTail_eq_one_sub n j (by omega) s] at hsum
    have hsum := HasDerivAt.fun_sum (fun j hj => (hinner j hj).const_mul (probGap P y x (j : ℤ)))
    convert hsum using 1
    exact hA_neg_formula s hs0 hs1
  -- MVT step 1: `Ppos vstar ≥ vstar - (1 - u) / c`
  let Qpos (s : ℝ) : ℝ := s - (u / c) * (Real.exp (c * s) - 1)
  have hQpos_deriv (s : ℝ) : HasDerivAt Qpos (1 - u * Real.exp (c * s)) s := by
    have h1 : HasDerivAt (fun t => Real.exp (c * t)) (Real.exp (c * s) * c) s := by
      simpa [mul_one] using ((hasDerivAt_id s).const_mul c).exp
    have h2 := (hasDerivAt_id s).fun_sub (((h1.sub_const 1)).const_mul (u / c))
    change HasDerivAt (fun i => id i - u / c * (Real.exp (c * i) - 1)) _ s
    convert h2 using 1
    have hc0 : c ≠ 0 := hc_pos.ne'
    field_simp [hc0]
  have hPpos_vstar : vstar - (1 - u) / c ≤ Ppos vstar := by
    have hmono : MonotoneOn (fun s => Ppos s - Qpos s) (Set.Icc 0 vstar) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 vstar)
      · intro s hs
        exact ((hPpos_deriv s hs.1 (hs.2.trans hvstar_le1)).fun_sub (hQpos_deriv s)).continuousAt.continuousWithinAt
      · intro s hs
        exact ((hPpos_deriv s (interior_subset hs).1 ((interior_subset hs).2.trans hvstar_le1)).fun_sub
          (hQpos_deriv s)).hasDerivWithinAt
      · intro s hs
        have hle := hA_exp_bound s
        linarith
    have h0le := hmono (Set.left_mem_Icc.mpr hvstar_pos.le) (Set.right_mem_Icc.mpr hvstar_pos.le) hvstar_pos.le
    have hQpos0 : Qpos 0 = 0 := by simp [Qpos]
    have hQpos_v : Qpos vstar = vstar - (1 - u) / c := by
      dsimp only [Qpos, vstar]
      have hexp : Real.exp (c * (Real.log (1 / u) / c)) = 1 / u := by
        rw [mul_div_cancel₀ _ hc_pos.ne', Real.exp_log (div_pos one_pos hu0)]
      rw [hexp]
      field_simp [hu0.ne', hc_pos.ne']
    linarith [hPpos0, hQpos0, hQpos_v]
  -- MVT step 2: `Ppos 1 ≥ Ppos vstar`
  have hPpos_ge : Ppos vstar ≤ Ppos 1 := by
    have hmono : MonotoneOn Ppos (Set.Icc vstar 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc vstar 1)
      · intro s hs
        exact (hPpos_deriv s (hvstar_pos.le.trans hs.1) hs.2).continuousAt.continuousWithinAt
      · intro s hs
        exact (hPpos_deriv s (hvstar_pos.le.trans (interior_subset hs).1)
          (interior_subset hs).2).hasDerivWithinAt
      · intro s hs
        linarith [hA_le_one s (interior_subset hs).2]
    exact hmono (Set.left_mem_Icc.mpr hvstar_le1) (Set.right_mem_Icc.mpr hvstar_le1) hvstar_le1
  -- MVT step 3: `Pneg 1 ≤ u / c`
  let Qneg (s : ℝ) : ℝ := (u / c) * (1 - Real.exp (-c * s))
  have hQneg_deriv (s : ℝ) : HasDerivAt Qneg (u * Real.exp (-c * s)) s := by
    have h1 : HasDerivAt (fun t => Real.exp (-c * t)) (Real.exp (-c * s) * (-c)) s := by
      simpa [mul_one] using ((hasDerivAt_id s).const_mul (-c)).exp
    have h2 := (h1.const_sub 1).const_mul (u / c)
    convert h2 using 1
    have hc0 : c ≠ 0 := hc_pos.ne'
    field_simp [hc0]
  have hPneg_le : Pneg 1 ≤ u / c := by
    have hmono : MonotoneOn (fun s => Qneg s - Pneg s) (Set.Icc 0 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      · intro s hs
        exact ((hQneg_deriv s).fun_sub (hPneg_deriv s hs.1 hs.2)).continuousAt.continuousWithinAt
      · intro s hs
        exact ((hQneg_deriv s).fun_sub (hPneg_deriv s (interior_subset hs).1
          (interior_subset hs).2)).hasDerivWithinAt
      · intro s hs
        have hle := hA_exp_bound (-s)
        have heq : c * (-s) = -c * s := by ring
        rw [heq] at hle
        linarith
    have h0le := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
    have hQneg0 : Qneg 0 = 0 := by simp [Qneg]
    have hQneg1 : Qneg 1 ≤ u / c := by
      dsimp only [Qneg]
      have h1 : 1 - Real.exp (-c * 1) ≤ 1 := by linarith [Real.exp_pos (-c * 1)]
      nlinarith [div_pos hu0 hc_pos]
    linarith [hPneg0, hQneg0]
  -- Combine `Ppos 1 - Pneg 1 = (meanRank P y - meanRank P x) / (n + 1)`
  have hmean_eq : meanRank P y - meanRank P x =
      (∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * probGap P x y (j : ℤ)) -
      (∑ j ∈ Finset.Icc 1 (n - 1), (j : ℝ) * probGap P y x (j : ℤ)) := by
    rw [meanRank_sub_eq_expectation]
    simp only [probGap, probEvent, ← mul_div_assoc, ← Finset.sum_div, ← sub_div, expectation]
    congr 1
    have hsplit_L :
        (∑ L : LinearExt P, ((rankOf L y : ℝ) - (rankOf L x : ℝ))) =
        (∑ L ∈ Finset.univ.filter (fun L : LinearExt P => rankOf L x < rankOf L y),
          ((rankOf L y : ℝ) - (rankOf L x : ℝ))) -
        (∑ L ∈ Finset.univ.filter (fun L : LinearExt P => rankOf L y < rankOf L x),
          ((rankOf L x : ℝ) - (rankOf L y : ℝ))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun L : LinearExt P => rankOf L x < rankOf L y)]
      have hcompl : Finset.univ.filter (fun L : LinearExt P => ¬ rankOf L x < rankOf L y) =
          Finset.univ.filter (fun L : LinearExt P => rankOf L y < rankOf L x) := by
        ext L
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hne : rankOf L x ≠ rankOf L y := fun e => hxy.ne (rankOf_injective L e)
        omega
      rw [hcompl, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun L _ => by ring)
    rw [hsplit_L]
    congr 1
    · have hmaps : ∀ L ∈ Finset.univ.filter (fun L : LinearExt P => rankOf L x < rankOf L y),
          rankOf L y - rankOf L x ∈ Finset.Icc 1 (n - 1) := by
        intro L hL
        have hlt := (Finset.mem_filter.mp hL).2
        have hylt := rankOf_lt_card L y
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hfeq :
          (Finset.univ.filter (fun L : LinearExt P => rankOf L x < rankOf L y)).filter
            (fun L => rankOf L y - rankOf L x = j) =
          Finset.univ.filter (fun L : LinearExt P =>
            (rankOf L y : ℤ) - (rankOf L x : ℤ) = (j : ℤ)) := by
        ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact nat_sub_iff_int_sub hj1
      have hcongr : ∑ L ∈ (Finset.univ.filter (fun L : LinearExt P => rankOf L x < rankOf L y)).filter
          (fun L => rankOf L y - rankOf L x = j), ((rankOf L y : ℝ) - (rankOf L x : ℝ)) =
          ∑ _L ∈ (Finset.univ.filter (fun L : LinearExt P => rankOf L x < rankOf L y)).filter
            (fun L => rankOf L y - rankOf L x = j), (j : ℝ) := by
        refine Finset.sum_congr rfl (fun L hL => ?_)
        have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2
        have heq := (Finset.mem_filter.mp hL).2
        rw [← heq, Nat.cast_sub hlt.le]
      rw [hcongr, hfeq, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · have hmaps : ∀ L ∈ Finset.univ.filter (fun L : LinearExt P => rankOf L y < rankOf L x),
          rankOf L x - rankOf L y ∈ Finset.Icc 1 (n - 1) := by
        intro L hL
        have hlt := (Finset.mem_filter.mp hL).2
        have hxlt := rankOf_lt_card L x
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hfeq :
          (Finset.univ.filter (fun L : LinearExt P => rankOf L y < rankOf L x)).filter
            (fun L => rankOf L x - rankOf L y = j) =
          Finset.univ.filter (fun L : LinearExt P =>
            (rankOf L x : ℤ) - (rankOf L y : ℤ) = (j : ℤ)) := by
        ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact nat_sub_iff_int_sub hj1
      have hcongr : ∑ L ∈ (Finset.univ.filter (fun L : LinearExt P => rankOf L y < rankOf L x)).filter
          (fun L => rankOf L x - rankOf L y = j), ((rankOf L x : ℝ) - (rankOf L y : ℝ)) =
          ∑ _L ∈ (Finset.univ.filter (fun L : LinearExt P => rankOf L y < rankOf L x)).filter
            (fun L => rankOf L x - rankOf L y = j), (j : ℝ) := by
        refine Finset.sum_congr rfl (fun L hL => ?_)
        have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2
        have heq := (Finset.mem_filter.mp hL).2
        rw [← heq, Nat.cast_sub hlt.le]
      rw [hcongr, hfeq, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hdiff_lb : (Real.log (1 / u) - 1) / c ≤ Ppos 1 - Pneg 1 := by
    have h1 : vstar - 1 / c ≤ Ppos 1 - Pneg 1 := by
      have heq : (1 - u) / c + u / c = 1 / c := by ring
      linarith [hPpos_vstar, hPpos_ge, hPneg_le]
    have heq : (Real.log (1 / u) - 1) / c = vstar - 1 / c := by dsimp only [vstar]; ring
    linarith
  have hPdiff : Ppos 1 - Pneg 1 = (meanRank P y - meanRank P x) / ((n + 1 : ℕ) : ℝ) := by
    rw [hPpos1, hPneg1, ← sub_div, ← hmean_eq]
  rw [hPdiff] at hdiff_lb
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hmul := (div_le_div_iff₀ hc_pos hn1_pos).mp hdiff_lb
  -- Convert `((n + 1) / n) * (u / β) * (log (1 / u) - 1) ≤ meanRank P y - meanRank P x`
  have hrew : (((n : ℝ) + 1) / (n : ℝ)) * (u / β) * (Real.log (1 / u) - 1) =
      (Real.log (1 / u) - 1) * ((n + 1 : ℕ) : ℝ) / c := by
    dsimp only [c]
    push_cast
    field_simp [hn_pos.ne', hβ0.ne', hu0.ne']
  change (((n : ℝ) + 1) / (n : ℝ)) * (u / β) * (Real.log (1 / u) - 1) ≤ meanRank P y - meanRank P x
  rw [hrew, div_le_iff₀ hc_pos]
  linarith

end OrderPolytopeGap

end PosetBalance
