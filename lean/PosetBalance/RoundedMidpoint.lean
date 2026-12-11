module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace PosetBalance

open scoped BigOperators
open Finset

/-! ### Discrete rounded-midpoint inequality `(1)` on `ℤ^d` -/

/-- `c` is a rounded midpoint of `a` and `b` (either `⌊(a+b)/2⌋` or `⌈(a+b)/2⌉`). -/
def IsRoundedMid (a b c : ℤ) : Prop :=
  a + b - 1 ≤ 2 * c ∧ 2 * c ≤ a + b + 1

/-- 1D set-level rounded-midpoint cardinality inequality:
if `D` contains both roundings of `(u + w) / 2` for all `u ∈ U, w ∈ W`, then `|U| + |W| ≤ 2 |D|`. -/
theorem card_rounded_midpoint_1d {U W D : Finset ℤ}
    (hU : U.Nonempty) (hW : W.Nonempty)
    (hD : ∀ u ∈ U, ∀ w ∈ W, ∀ c : ℤ, IsRoundedMid u w c → c ∈ D) :
    U.card + W.card ≤ 2 * D.card := by
  classical
  -- Step 1: `S = U + W` has `|U| + |W| - 1 ≤ |S|`
  let S : Finset ℤ := (U ×ˢ W).image (fun p => p.1 + p.2)
  let w0 : ℤ := W.min' hW
  let u1 : ℤ := U.max' hU
  let S1 : Finset ℤ := U.image (· + w0)
  let S2 : Finset ℤ := (W.erase w0).image (u1 + ·)
  have hS1_sub : S1 ⊆ S := by
    intro s hs
    rcases mem_image.mp hs with ⟨u, hu, rfl⟩
    exact mem_image.mpr ⟨(u, w0), mem_product.mpr ⟨hu, W.min'_mem hW⟩, rfl⟩
  have hS2_sub : S2 ⊆ S := by
    intro s hs
    rcases mem_image.mp hs with ⟨w, hw, rfl⟩
    exact mem_image.mpr ⟨(u1, w), mem_product.mpr ⟨U.max'_mem hU, mem_of_mem_erase hw⟩, rfl⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    rcases mem_image.mp h1 with ⟨u, hu, rfl⟩
    rcases mem_image.mp h2 with ⟨w, hw, heq⟩
    have hu_le : u ≤ u1 := U.le_max' u hu
    have hw_gt : w0 < w := lt_of_le_of_ne (W.min'_le w (mem_of_mem_erase hw))
      (Ne.symm (mem_erase.mp hw).1)
    omega
  have hS1_card : S1.card = U.card :=
    Finset.card_image_of_injective U (fun _ _ h => by omega)
  have hS2_card : S2.card = W.card - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega),
      Finset.card_erase_of_mem (W.min'_mem hW)]
  have hS_ge : U.card + W.card - 1 ≤ S.card := by
    have h1 := Finset.card_le_card (Finset.union_subset hS1_sub hS2_sub)
    rw [Finset.card_union_of_disjoint hdisj, hS1_card, hS2_card] at h1
    have hWpos : 1 ≤ W.card := Finset.card_pos.mpr hW
    omega
  -- Step 2: `D` is nonempty
  have hDne : D.Nonempty := by
    let c0 : ℤ := (u1 + w0) / 2
    refine ⟨c0, hD u1 (U.max'_mem hU) w0 (W.min'_mem hW) c0 ?_⟩
    dsimp [IsRoundedMid, c0]
    omega
  let dmax : ℤ := D.max' hDne
  -- Step 3: Split `S` into even and odd elements
  let Seven : Finset ℤ := S.filter (fun s => s % 2 = 0)
  let Sodd : Finset ℤ := S.filter (fun s => s % 2 ≠ 0)
  have hS_split : S.card = Seven.card + Sodd.card := by
    have hdisjEO : Disjoint Seven Sodd := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : Seven ∪ Sodd = S := by
      ext s
      simp only [Seven, Sodd, mem_union, mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisjEO, hunion]
  have hSeven_le : Seven.card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun s : ℤ => s / 2)
    · intro s hs
      have hmem := mem_filter.mp hs
      rcases mem_image.mp hmem.1 with ⟨⟨u, w⟩, huw, hsum⟩
      rcases mem_product.mp huw with ⟨hu, hw⟩
      have hmid : IsRoundedMid u w (s / 2) := by
        dsimp [IsRoundedMid]
        omega
      exact hD u hu w hw (s / 2) hmid
    · intro s₁ h1 s₂ h2 heq
      have hm1 := (mem_filter.mp h1).2
      have hm2 := (mem_filter.mp h2).2
      dsimp only at heq
      omega
  have hSodd_le : Sodd.card ≤ (D.erase dmax).card := by
    apply Finset.card_le_card_of_injOn (fun s : ℤ => (s - 1) / 2)
    · intro s hs
      have hmem := mem_filter.mp hs
      rcases mem_image.mp hmem.1 with ⟨⟨u, w⟩, huw, hsum⟩
      rcases mem_product.mp huw with ⟨hu, hw⟩
      have hk1 : (s - 1) / 2 ∈ D := hD u hu w hw ((s - 1) / 2) (by dsimp [IsRoundedMid]; omega)
      have hk2 : (s - 1) / 2 + 1 ∈ D :=
        hD u hu w hw ((s - 1) / 2 + 1) (by dsimp [IsRoundedMid]; omega)
      have hle_max : (s - 1) / 2 + 1 ≤ dmax := D.le_max' _ hk2
      exact mem_coe.mpr (mem_erase.mpr ⟨by dsimp only; omega, hk1⟩)
    · intro s₁ h1 s₂ h2 heq
      have hm1 := (mem_filter.mp h1).2
      have hm2 := (mem_filter.mp h2).2
      dsimp only at heq
      omega
  have hDerase : (D.erase dmax).card = D.card - 1 := Finset.card_erase_of_mem (D.max'_mem hDne)
  have hDpos : 1 ≤ D.card := Finset.card_pos.mpr hDne
  omega

/-- Finite layer-cake telescope for any value `y` lying in a finite sorted grid `t_0 < ... < t_m`
with `t_0 = 0`. -/
private lemma finset_layercake_single {m : ℕ} (t : Fin (m + 1) ↪o ℝ)
    (ht0 : t 0 = 0) {y : ℝ} (hy : y ∈ Set.range t) :
    y = ∑ i : Fin m, (t i.succ - t i.castSucc) * (if t i.succ ≤ y then (1 : ℝ) else 0) := by
  rcases hy with ⟨j, rfl⟩
  induction j using Fin.induction with
  | zero =>
    rw [ht0]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hgt : (0 : ℝ) < t i.succ := ht0 ▸ t.strictMono (Fin.succ_pos i)
    simp [not_le_of_gt hgt]
  | succ k ih =>
    have hsplit :
        (∑ i : Fin m, (t i.succ - t i.castSucc) * (if t i.succ ≤ t k.succ then (1 : ℝ) else 0)) =
        (∑ i : Fin m, (t i.succ - t i.castSucc) * (if t i.succ ≤ t k.castSucc then (1 : ℝ) else 0)) +
        (t k.succ - t k.castSucc) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have htk_eq : (t k.succ - t k.castSucc) * (if t k.succ ≤ t k.succ then (1 : ℝ) else 0) =
          t k.succ - t k.castSucc := by simp
      have htk_zero : (t k.succ - t k.castSucc) * (if t k.succ ≤ t k.castSucc then (1 : ℝ) else 0) = 0 := by
        have hlt : t k.castSucc < t k.succ := t.strictMono Fin.castSucc_lt_succ
        simp [not_le_of_gt hlt]
      rw [htk_eq, htk_zero, zero_add, add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hne : i ≠ k := (Finset.mem_erase.mp hi).1
      have hiff : t i.succ ≤ t k.succ ↔ t i.succ ≤ t k.castSucc := by
        rw [t.le_iff_le, t.le_iff_le]
        constructor <;> intro h
        · change i.val + 1 ≤ k.val + 1 at h
          change i.val + 1 ≤ k.val
          have : i.val ≠ k.val := fun e => hne (Fin.ext e)
          omega
        · change i.val + 1 ≤ k.val at h
          change i.val + 1 ≤ k.val + 1
          omega
      simp [hiff]
    rw [hsplit, ← ih]
    ring

/-- 1D functional rounded-midpoint inequality on finite subsets of `ℤ`. -/
theorem rounded_midpoint_1d {SU SW SD : Finset ℤ} {f g H : ℤ → ℝ}
    (hf : ∀ u ∈ SU, 0 ≤ f u) (hg : ∀ w ∈ SW, 0 ≤ g w) (hH : ∀ c ∈ SD, 0 ≤ H c)
    (hle : ∀ u ∈ SU, ∀ w ∈ SW, ∀ c : ℤ, IsRoundedMid u w c →
      c ∈ SD ∧ Real.sqrt (f u * g w) ≤ H c) :
    (∑ u ∈ SU, f u) * (∑ w ∈ SW, g w) ≤ (∑ c ∈ SD, H c) ^ 2 := by
  classical
  have hsumH_nn : 0 ≤ ∑ c ∈ SD, H c := Finset.sum_nonneg hH
  -- Handle zero-sum cases
  by_cases hfp : ∃ u ∈ SU, 0 < f u
  swap
  · push Not at hfp
    have hf0 : ∑ u ∈ SU, f u = 0 :=
      Finset.sum_eq_zero (fun u hu => le_antisymm (hfp u hu) (hf u hu))
    rw [hf0, zero_mul]
    exact sq_nonneg _
  by_cases hgp : ∃ w ∈ SW, 0 < g w
  swap
  · push Not at hgp
    have hg0 : ∑ w ∈ SW, g w = 0 :=
      Finset.sum_eq_zero (fun w hw => le_antisymm (hgp w hw) (hg w hw))
    rw [hg0, mul_zero]
    exact sq_nonneg _
  -- Maximize `f` on `SU` and `g` on `SW`
  have hSUne : SU.Nonempty := by rcases hfp with ⟨u, hu, _⟩; exact ⟨u, hu⟩
  have hSWne : SW.Nonempty := by rcases hgp with ⟨w, hw, _⟩; exact ⟨w, hw⟩
  obtain ⟨u₀, hu₀, hMf_max⟩ := SU.exists_max_image f hSUne
  obtain ⟨w₀, hw₀, hMg_max⟩ := SW.exists_max_image g hSWne
  let Mf : ℝ := f u₀
  let Mg : ℝ := g w₀
  have hMf_pos : 0 < Mf := by
    rcases hfp with ⟨u, hu, hpos⟩
    exact lt_of_lt_of_le hpos (hMf_max u hu)
  have hMg_pos : 0 < Mg := by
    rcases hgp with ⟨w, hw, hpos⟩
    exact lt_of_lt_of_le hpos (hMg_max w hw)
  let Mh : ℝ := Real.sqrt (Mf * Mg)
  have hMh_pos : 0 < Mh := Real.sqrt_pos.mpr (mul_pos hMf_pos hMg_pos)
  let f' : ℤ → ℝ := fun u => f u / Mf
  let g' : ℤ → ℝ := fun w => g w / Mg
  let H' : ℤ → ℝ := fun c => min 1 (H c / Mh)
  have hf'_mem (u : ℤ) (hu : u ∈ SU) : 0 ≤ f' u ∧ f' u ≤ 1 :=
    ⟨div_nonneg (hf u hu) hMf_pos.le, (div_le_one hMf_pos).mpr (hMf_max u hu)⟩
  have hg'_mem (w : ℤ) (hw : w ∈ SW) : 0 ≤ g' w ∧ g' w ≤ 1 :=
    ⟨div_nonneg (hg w hw) hMg_pos.le, (div_le_one hMg_pos).mpr (hMg_max w hw)⟩
  have hH'_mem (c : ℤ) (hc : c ∈ SD) : 0 ≤ H' c ∧ H' c ≤ 1 :=
    ⟨le_min zero_le_one (div_nonneg (hH c hc) hMh_pos.le), min_le_left _ _⟩
  -- Build sorted level set `Vals` containing `0, 1` and all values of `f', g', H'`
  let Vals : Finset ℝ := ({(0 : ℝ), 1} ∪ SU.image f') ∪ (SW.image g' ∪ SD.image H')
  have h0_mem : (0 : ℝ) ∈ Vals := by simp [Vals]
  have h1_mem : (1 : ℝ) ∈ Vals := by simp [Vals]
  have hVals_nn : ∀ y ∈ Vals, 0 ≤ y := by
    intro y hy
    simp only [Vals, mem_union, mem_insert, mem_singleton, mem_image] at hy
    rcases hy with ((rfl | rfl) | ⟨u, hu, rfl⟩) | (⟨w, hw, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact le_rfl
    · exact zero_le_one
    · exact (hf'_mem u hu).1
    · exact (hg'_mem w hw).1
    · exact (hH'_mem c hc).1
  have hVals_card_ge : 2 ≤ Vals.card := by
    have hsub : ({(0 : ℝ), 1} : Finset ℝ) ⊆ Vals := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have h2 : ({(0 : ℝ), 1} : Finset ℝ).card = 2 := by norm_num
    exact h2 ▸ Finset.card_le_card hsub
  let m : ℕ := Vals.card - 1
  have hm_eq : Vals.card = m + 1 := by omega
  let t : Fin (m + 1) ↪o ℝ := Vals.orderEmbOfFin hm_eq
  have ht0 : t 0 = 0 := by
    have h0_range : (0 : ℝ) ∈ Set.range t := by
      rw [Finset.range_orderEmbOfFin]; exact h0_mem
    rcases h0_range with ⟨k, hk⟩
    have hle0 : t 0 ≤ t k := t.monotone (Fin.zero_le k)
    have hge0 : 0 ≤ t 0 := hVals_nn (t 0) (Finset.orderEmbOfFin_mem Vals hm_eq 0)
    linarith
  have hsum_lc (S : Finset ℤ) (φ : ℤ → ℝ) (hφ : ∀ x ∈ S, φ x ∈ Vals) :
      ∑ x ∈ S, φ x =
        ∑ i : Fin m, (t i.succ - t i.castSucc) * ((S.filter (fun x => t i.succ ≤ φ x)).card : ℝ) := by
    have h1 : ∀ x ∈ S, φ x =
        ∑ i : Fin m, (t i.succ - t i.castSucc) * (if t i.succ ≤ φ x then (1 : ℝ) else 0) := by
      intro x hx
      apply finset_layercake_single t ht0
      rw [Finset.range_orderEmbOfFin]
      exact hφ x hx
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum, Finset.sum_boole]
  -- Level-by-level cardinality comparison
  have hlevel_card (i : Fin m) :
      (SU.filter (fun u => t i.succ ≤ f' u)).card + (SW.filter (fun w => t i.succ ≤ g' w)).card ≤
        2 * (SD.filter (fun c => t i.succ ≤ H' c)).card := by
    have ht_le_1 : t i.succ ≤ 1 := by
      have hmem := Finset.orderEmbOfFin_mem Vals hm_eq i.succ
      simp only [Vals, mem_union, mem_insert, mem_singleton, mem_image] at hmem
      rcases hmem with ((h | h) | ⟨u, hu, h⟩) | (⟨w, hw, h⟩ | ⟨c, hc, h⟩)
      · linarith
      · linarith
      · exact h ▸ (hf'_mem u hu).2
      · exact h ▸ (hg'_mem w hw).2
      · exact h ▸ (hH'_mem c hc).2
    have ht_pos : 0 < t i.succ := by
      rw [← ht0]
      exact t.strictMono (Fin.succ_pos i)
    apply card_rounded_midpoint_1d
    · refine ⟨u₀, mem_filter.mpr ⟨hu₀, ?_⟩⟩
      have hf1 : f' u₀ = 1 := div_self hMf_pos.ne'
      rwa [hf1]
    · refine ⟨w₀, mem_filter.mpr ⟨hw₀, ?_⟩⟩
      have hg1 : g' w₀ = 1 := div_self hMg_pos.ne'
      rwa [hg1]
    · intro u hu w hw c hmid
      have hu' := mem_filter.mp hu
      have hw' := mem_filter.mp hw
      have ⟨hcSD, hcle⟩ := hle u hu'.1 w hw'.1 c hmid
      refine mem_filter.mpr ⟨hcSD, le_min ht_le_1 ?_⟩
      rw [le_div_iff₀ hMh_pos]
      have hfu : t i.succ * Mf ≤ f u := (le_div_iff₀ hMf_pos).mp hu'.2
      have hgw : t i.succ * Mg ≤ g w := (le_div_iff₀ hMg_pos).mp hw'.2
      have hprod : (t i.succ * Mh) ^ 2 ≤ f u * g w := by
        have hsq : Mh ^ 2 = Mf * Mg := Real.sq_sqrt (mul_pos hMf_pos hMg_pos).le
        have hrew : (t i.succ * Mh) ^ 2 = (t i.succ * Mf) * (t i.succ * Mg) := by
          calc
            (t i.succ * Mh) ^ 2 = t i.succ ^ 2 * Mh ^ 2 := by ring
            _ = t i.succ ^ 2 * (Mf * Mg) := by rw [hsq]
            _ = (t i.succ * Mf) * (t i.succ * Mg) := by ring
        rw [hrew]
        exact mul_le_mul hfu hgw (mul_nonneg ht_pos.le hMg_pos.le) (hf u hu'.1)
      have hsqrt : t i.succ * Mh ≤ Real.sqrt (f u * g w) := by
        rw [← Real.sqrt_sq (mul_nonneg ht_pos.le hMh_pos.le)]
        exact Real.sqrt_le_sqrt hprod
      exact hsqrt.trans hcle
  -- Sum over levels
  have hsum_norm : (∑ u ∈ SU, f' u) + (∑ w ∈ SW, g' w) ≤ 2 * ∑ c ∈ SD, H' c := by
    have hf'_val : ∀ u ∈ SU, f' u ∈ Vals := fun u hu =>
      mem_union_left _ (mem_union_right _ (mem_image_of_mem f' hu))
    have hg'_val : ∀ w ∈ SW, g' w ∈ Vals := fun w hw =>
      mem_union_right _ (mem_union_left _ (mem_image_of_mem g' hw))
    have hH'_val : ∀ c ∈ SD, H' c ∈ Vals := fun c hc =>
      mem_union_right _ (mem_union_right _ (mem_image_of_mem H' hc))
    rw [hsum_lc SU f' hf'_val, hsum_lc SW g' hg'_val, hsum_lc SD H' hH'_val,
        ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hdiff_nn : 0 ≤ t i.succ - t i.castSucc :=
      sub_nonneg.mpr (t.monotone (Fin.castSucc_lt_succ (i := i)).le)
    have hcardR :
        ((SU.filter (fun u => t i.succ ≤ f' u)).card : ℝ) +
        ((SW.filter (fun w => t i.succ ≤ g' w)).card : ℝ) ≤
        2 * ((SD.filter (fun c => t i.succ ≤ H' c)).card : ℝ) := by
      exact_mod_cast hlevel_card i
    nlinarith
  have hH'_le : ∑ c ∈ SD, H' c ≤ (∑ c ∈ SD, H c) / Mh := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun c _ => min_le_right _ _)
  have hAMGM :
      4 * ((∑ u ∈ SU, f' u) * (∑ w ∈ SW, g' w)) ≤ ((∑ u ∈ SU, f' u) + (∑ w ∈ SW, g' w)) ^ 2 := by
    nlinarith [sq_nonneg ((∑ u ∈ SU, f' u) - (∑ w ∈ SW, g' w))]
  have hsum_f' : ∑ u ∈ SU, f' u = (∑ u ∈ SU, f u) / Mf := (Finset.sum_div _ _ _).symm
  have hsum_g' : ∑ w ∈ SW, g' w = (∑ w ∈ SW, g w) / Mg := (Finset.sum_div _ _ _).symm
  have hsum_nn : 0 ≤ (∑ u ∈ SU, f' u) + (∑ w ∈ SW, g' w) :=
    add_nonneg (Finset.sum_nonneg (fun u hu => (hf'_mem u hu).1))
      (Finset.sum_nonneg (fun w hw => (hg'_mem w hw).1))
  have hsq_norm : (∑ u ∈ SU, f' u) * (∑ w ∈ SW, g' w) ≤ ((∑ c ∈ SD, H c) / Mh) ^ 2 := by
    have h1 : (∑ u ∈ SU, f' u) + (∑ w ∈ SW, g' w) ≤ 2 * ((∑ c ∈ SD, H c) / Mh) := by linarith
    have h2 : ((∑ u ∈ SU, f' u) + (∑ w ∈ SW, g' w)) ^ 2 ≤
        (2 * ((∑ c ∈ SD, H c) / Mh)) ^ 2 := by nlinarith
    nlinarith
  rw [hsum_f', hsum_g', div_mul_div_comm, div_pow, Real.sq_sqrt (mul_pos hMf_pos hMg_pos).le] at hsq_norm
  exact (div_le_div_iff_of_pos_right (mul_pos hMf_pos hMg_pos)).mp hsq_norm

/-- `d`-dimensional rounded-midpoint inequality `(1)` on finite subsets of `Fin d → ℤ`. -/
theorem rounded_midpoint_nd {d : ℕ} {SU SW SD : Finset (Fin d → ℤ)}
    {f g H : (Fin d → ℤ) → ℝ}
    (hf : ∀ a ∈ SU, 0 ≤ f a) (hg : ∀ b ∈ SW, 0 ≤ g b) (hH : ∀ c ∈ SD, 0 ≤ H c)
    (hle : ∀ a ∈ SU, ∀ b ∈ SW, ∀ c : Fin d → ℤ,
      (∀ i : Fin d, IsRoundedMid (a i) (b i) (c i)) → c ∈ SD ∧ Real.sqrt (f a * g b) ≤ H c) :
    (∑ a ∈ SU, f a) * (∑ b ∈ SW, g b) ≤ (∑ c ∈ SD, H c) ^ 2 := by
  classical
  induction d with
  | zero =>
    let z0 : Fin 0 → ℤ := fun i => i.elim0
    have huniq : ∀ x : Fin 0 → ℤ, x = z0 := fun x => funext (fun i => i.elim0)
    by_cases hU : z0 ∈ SU
    · by_cases hW : z0 ∈ SW
      · have hSUeq : SU = {z0} := by
          ext x; rw [huniq x]; simp [hU]
        have hSWeq : SW = {z0} := by
          ext x; rw [huniq x]; simp [hW]
        have ⟨hzD, hsqrt⟩ := hle z0 hU z0 hW z0 (fun i => i.elim0)
        have hSDeq : SD = {z0} := by
          ext x; rw [huniq x]; simp [hzD]
        rw [hSUeq, hSWeq, hSDeq]
        simp only [Finset.sum_singleton]
        have hprod_nn : 0 ≤ f z0 * g z0 := mul_nonneg (hf z0 hU) (hg z0 hW)
        have hsq : Real.sqrt (f z0 * g z0) ^ 2 = f z0 * g z0 := Real.sq_sqrt hprod_nn
        nlinarith [Real.sqrt_nonneg (f z0 * g z0), hH z0 hzD]
      · have hSWeq : SW = ∅ := by
          ext x; rw [huniq x]; simp [hW]
        rw [hSWeq, Finset.sum_empty, mul_zero]
        exact sq_nonneg _
    · have hSUeq : SU = ∅ := by
        ext x; rw [huniq x]; simp [hU]
      rw [hSUeq, Finset.sum_empty, zero_mul]
      exact sq_nonneg _
  | succ d ih =>
    -- Project onto `Fin.tail : (Fin (d+1) → ℤ) → (Fin d → ℤ)` and head coordinate `x 0 : ℤ`
    let SU' : Finset (Fin d → ℤ) := SU.image Fin.tail
    let SW' : Finset (Fin d → ℤ) := SW.image Fin.tail
    let SD' : Finset (Fin d → ℤ) := SD.image Fin.tail
    let fiber (S : Finset (Fin (d + 1) → ℤ)) (t : Fin d → ℤ) : Finset ℤ :=
      (S.filter (fun x => Fin.tail x = t)).image (fun x => x 0)
    let F : (Fin d → ℤ) → ℝ := fun t => ∑ u ∈ fiber SU t, f (Fin.cons u t)
    let G : (Fin d → ℤ) → ℝ := fun t => ∑ w ∈ fiber SW t, g (Fin.cons w t)
    let K : (Fin d → ℤ) → ℝ := fun t => ∑ c ∈ fiber SD t, H (Fin.cons c t)
    have hsum_decomp (S : Finset (Fin (d + 1) → ℤ)) (φ : (Fin (d + 1) → ℤ) → ℝ) :
        ∑ x ∈ S, φ x = ∑ t ∈ S.image Fin.tail, ∑ u ∈ fiber S t, φ (Fin.cons u t) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Fin.tail) (fun x hx => Finset.mem_image_of_mem _ hx)]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have hbij : Finset.sum (S.filter (fun x => Fin.tail x = t)) φ =
          Finset.sum (fiber S t) (fun u => φ (Fin.cons u t)) := by
        apply Finset.sum_bij (fun x _ => x 0)
        · intro x hx; exact Finset.mem_image_of_mem _ hx
        · intro x₁ hx₁ x₂ hx₂ heq
          have ht1 := (mem_filter.mp hx₁).2
          have ht2 := (mem_filter.mp hx₂).2
          funext i
          refine Fin.cases heq (fun j => ?_) i
          exact congrFun (ht1.trans ht2.symm) j
        · intro u hu
          rcases mem_image.mp hu with ⟨x, hx, rfl⟩
          exact ⟨x, hx, rfl⟩
        · intro x hx
          have ht := (mem_filter.mp hx).2
          congr 1
          funext i
          refine Fin.cases rfl (fun j => ?_) i
          simpa [Fin.cons_succ, Fin.tail] using congrFun ht j
      exact hbij
    have hmem_cons {S : Finset (Fin (d + 1) → ℤ)} {t : Fin d → ℤ} {u : ℤ}
        (hu : u ∈ fiber S t) : Fin.cons u t ∈ S := by
      rcases mem_image.mp hu with ⟨x, hx, rfl⟩
      have hxm := mem_filter.mp hx
      have heq : Fin.cons (x 0) t = x := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        simpa [Fin.cons_succ, Fin.tail] using (congrFun hxm.2 j).symm
      rw [heq]
      exact hxm.1
    have hF_nn : ∀ t ∈ SU', 0 ≤ F t := fun t _ =>
      Finset.sum_nonneg (fun u hu => hf _ (hmem_cons hu))
    have hG_nn : ∀ t ∈ SW', 0 ≤ G t := fun t _ =>
      Finset.sum_nonneg (fun w hw => hg _ (hmem_cons hw))
    have hK_nn : ∀ t ∈ SD', 0 ≤ K t := fun t _ =>
      Finset.sum_nonneg (fun c hc => hH _ (hmem_cons hc))
    have hle_tail : ∀ a' ∈ SU', ∀ b' ∈ SW', ∀ c' : Fin d → ℤ,
        (∀ j : Fin d, IsRoundedMid (a' j) (b' j) (c' j)) →
        c' ∈ SD' ∧ Real.sqrt (F a' * G b') ≤ K c' := by
      intro a' ha' b' hb' c' hmid'
      rcases mem_image.mp ha' with ⟨xa, hxa, rfl⟩
      rcases mem_image.mp hb' with ⟨xb, hxb, rfl⟩
      have hc0_mem : Fin.cons (α := fun _ => ℤ) ((xa 0 + xb 0) / 2) c' ∈ SD := by
        have hmid_full : ∀ i : Fin (d + 1), IsRoundedMid (xa i) (xb i)
            (Fin.cons (α := fun _ => ℤ) ((xa 0 + xb 0) / 2) c' i) := by
          intro i
          refine Fin.cases ?_ (fun j => hmid' j) i
          dsimp [IsRoundedMid]
          simp only [Fin.cons_zero]
          omega
        exact (hle xa hxa xb hxb _ hmid_full).1
      have hc'_mem : c' ∈ SD' := by
        refine mem_image.mpr ⟨Fin.cons (α := fun _ => ℤ) ((xa 0 + xb 0) / 2) c', hc0_mem, ?_⟩
        funext j; simp
      refine ⟨hc'_mem, ?_⟩
      have h1d := rounded_midpoint_1d
        (SU := fiber SU (Fin.tail xa)) (SW := fiber SW (Fin.tail xb)) (SD := fiber SD c')
        (f := fun u => f (Fin.cons u (Fin.tail xa)))
        (g := fun w => g (Fin.cons w (Fin.tail xb)))
        (H := fun c => H (Fin.cons c c'))
        (fun u hu => hf _ (hmem_cons hu))
        (fun w hw => hg _ (hmem_cons hw))
        (fun c hc => hH _ (hmem_cons hc))
        (by
          intro u hu w hw c hmid0
          have hmid_full : ∀ i : Fin (d + 1),
              IsRoundedMid (Fin.cons (α := fun _ => ℤ) u (Fin.tail xa) i)
                (Fin.cons (α := fun _ => ℤ) w (Fin.tail xb) i)
                (Fin.cons (α := fun _ => ℤ) c c' i) := by
            intro i
            refine Fin.cases hmid0 (fun j => hmid' j) i
          have ⟨hcSD, hsqrt⟩ := hle _ (hmem_cons hu) _ (hmem_cons hw) _ hmid_full
          refine ⟨mem_image.mpr ⟨Fin.cons (α := fun _ => ℤ) c c',
            mem_filter.mpr ⟨hcSD, by funext j; simp⟩, rfl⟩, hsqrt⟩)
      have hKnn : 0 ≤ K c' := hK_nn c' hc'_mem
      rw [← Real.sqrt_sq hKnn]
      exact Real.sqrt_le_sqrt h1d
    rw [hsum_decomp SU f, hsum_decomp SW g, hsum_decomp SD H]
    exact ih hF_nn hG_nn hK_nn hle_tail

end PosetBalance
