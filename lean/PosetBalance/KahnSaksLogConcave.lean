module
public import PosetBalance.SpecGate
public import PosetBalance.PosetBasics
public import PosetBalance.DiffGraphVolume
public import PosetBalance.DiffGraphChambers
public import PosetBalance.HyperbolicSignature
public import PosetBalance.ChamberHyperbolic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic

@[expose] public section

namespace PosetBalance

open scoped BigOperators Matrix
open Finset Filter

section KahnSaksLogConcave

/-! ### Part 1: Combinatorial helpers (extension existence, stars-and-bars, polynomial identity) -/

/-- For incomparable `x, y` in a finite poset `P`, there exists a linear extension with `x` before `y`. -/
private lemma exists_linearExt_lt_of_incomp {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    {x y : P} (hxy : IsIncomp x y) :
    ∃ L : LinearExt P, rankOf L x < rankOf L y := by
  classical
  let I : Finset P := Finset.univ.filter (fun z => z ≤ x)
  have hxI : x ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl⟩
  have hyI : y ∉ I := fun hy => hxy.2 (Finset.mem_filter.mp hy).2
  obtain ⟨L₁⟩ := nonempty_linearExt {z : P // z ∈ I}
  obtain ⟨L₂⟩ := nonempty_linearExt {z : P // z ∉ I}
  let k : P → ℕ := fun z =>
    if hz : z ∈ I then rankOf L₁ ⟨z, hz⟩ else I.card + rankOf L₂ ⟨z, hz⟩
  have hcardI : Fintype.card {z : P // z ∈ I} = I.card := Fintype.card_coe I
  have hk_lt (z : P) (hz : z ∈ I) : rankOf L₁ ⟨z, hz⟩ < I.card := by
    rw [← hcardI]; exact rankOf_lt_card L₁ ⟨z, hz⟩
  have hkinj : Function.Injective k := by
    intro a b hab
    dsimp only [k] at hab
    by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
    · simp only [ha, hb, dite_true] at hab
      exact congrArg Subtype.val (rankOf_injective L₁ hab)
    · simp only [ha, hb, dite_true, dite_false] at hab
      have := hk_lt a ha; omega
    · simp only [ha, hb, dite_true, dite_false] at hab
      have := hk_lt b hb; omega
    · simp only [ha, hb, dite_false] at hab
      have heq : rankOf L₂ ⟨a, ha⟩ = rankOf L₂ ⟨b, hb⟩ := by omega
      exact congrArg Subtype.val (rankOf_injective L₂ heq)
  have hksmono : StrictMono k := by
    intro a b hab
    dsimp only [k]
    by_cases hb : b ∈ I
    · have ha : a ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab.le.trans (Finset.mem_filter.mp hb).2⟩
      simp only [ha, hb, dite_true]
      exact rankOf_strictMono L₁ (show (⟨a, ha⟩ : {z : P // z ∈ I}) < ⟨b, hb⟩ from hab)
    · by_cases ha : a ∈ I
      · simp only [ha, hb, dite_true, dite_false]
        have := hk_lt a ha; omega
      · simp only [ha, hb, dite_false]
        have hlt : rankOf L₂ ⟨a, ha⟩ < rankOf L₂ ⟨b, hb⟩ :=
          rankOf_strictMono L₂ (show (⟨a, ha⟩ : {z : P // z ∉ I}) < ⟨b, hb⟩ from hab)
        omega
  refine ⟨LinearExt.ofKey k hkinj hksmono, ?_⟩
  rw [LinearExt.ofKey_before]
  dsimp only [k]
  simp only [hxI, hyI, dite_true, dite_false]
  have := hk_lt x hxI; omega

/-- Strictly increasing `k`-tuples in `{0, 1, ..., M - 1}`. -/
private abbrev StrictSeq0 (k M : ℕ) :=
  {f : Fin k → ℕ // StrictMono f ∧ ∀ i : Fin k, f i < M}

private noncomputable def strictSeq0EquivSub (k M : ℕ) :
    StrictSeq0 k M ≃ {T : Finset ℕ // T ∈ (Finset.range M).powersetCard k} where
  toFun f :=
    ⟨Finset.image f.1 Finset.univ, Finset.mem_powersetCard.mpr
      ⟨fun a ha => by
        rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
        exact Finset.mem_range.mpr (f.2.2 i),
       by rw [Finset.card_image_of_injective _ f.2.1.injective, Finset.card_univ, Fintype.card_fin]⟩⟩
  invFun T :=
    let hcard : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
    let emb := T.1.orderEmbOfFin hcard
    ⟨emb, emb.strictMono, fun i =>
      Finset.mem_range.mp ((Finset.mem_powersetCard.mp T.2).1 (Finset.orderEmbOfFin_mem T.1 hcard i))⟩
  left_inv f := by
    apply Subtype.ext
    have hcard : (Finset.image f.1 Finset.univ).card = k := by
      rw [Finset.card_image_of_injective _ f.2.1.injective, Finset.card_univ, Fintype.card_fin]
    exact (Finset.orderEmbOfFin_unique hcard
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) f.2.1).symm
  right_inv T := by
    apply Subtype.ext
    have hcard : T.1.card = k := (Finset.mem_powersetCard.mp T.2).2
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem T.1 hcard i
    · intro ha
      have hmem : a ∈ Set.range (T.1.orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]; exact ha
      rcases hmem with ⟨i, rfl⟩
      exact ⟨i, rfl⟩

private noncomputable instance instFintypeStrictSeq0 (k M : ℕ) : Fintype (StrictSeq0 k M) :=
  Fintype.ofEquiv _ (strictSeq0EquivSub k M).symm

private lemma card_strictSeq0 (k M : ℕ) : Fintype.card (StrictSeq0 k M) = Nat.choose M k := by
  rw [Fintype.card_congr (strictSeq0EquivSub k M), Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_range]

/-- Weakly increasing `k`-tuples in `{0, 1, ..., M}`. -/
private abbrev WeakSeq (k M : ℕ) :=
  {f : Fin k → ℕ // Monotone f ∧ ∀ i : Fin k, f i ≤ M}

private lemma strictMono_nat_gap {k : ℕ} {g : Fin k → ℕ} (hg : StrictMono g)
    {i j : Fin k} (hij : i ≤ j) : g i + (j.val - i.val) ≤ g j := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
  induction d generalizing j with
  | zero =>
    have heq : j = i := Fin.ext (by omega)
    subst heq; simp
  | succ d ih =>
    let j' : Fin k := ⟨i.val + d, by have := j.isLt; omega⟩
    have hj'_lt : j' < j := by change i.val + d < j.val; omega
    have h1 : g i + (j'.val - i.val) ≤ g j' := ih (by change i.val ≤ i.val + d; omega) rfl
    have h2 : g j' < g j := hg hj'_lt
    have hj'_val : j'.val = i.val + d := rfl
    rw [hj'_val] at h1
    omega

private lemma strictMono_val_le {k : ℕ} {g : Fin k → ℕ} (hg : StrictMono g) (i : Fin k) :
    i.val ≤ g i := by
  let z0 : Fin k := ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
  have hgap := strictMono_nat_gap hg (show z0 ≤ i by change 0 ≤ i.val; exact Nat.zero_le _)
  have hz0 : z0.val = 0 := rfl
  rw [hz0] at hgap
  omega

private noncomputable def weakSeqEquivStrictSeq0 (k M : ℕ) :
    WeakSeq k M ≃ StrictSeq0 k (M + k) where
  toFun f :=
    ⟨fun i => f.1 i + i.val,
     fun i j hij => by
       have hm : f.1 i ≤ f.1 j := f.2.1 hij.le
       have hlt : i.val < j.val := hij
       change f.1 i + i.val < f.1 j + j.val
       omega,
     fun i => by
       have h1 := f.2.2 i; have h2 := i.isLt
       change f.1 i + i.val < M + k
       omega⟩
  invFun g :=
    ⟨fun i => g.1 i - i.val,
     fun i j hij => by
       have hgap := strictMono_nat_gap g.2.1 hij
       have h0 := strictMono_val_le g.2.1 i
       have h0j := strictMono_val_le g.2.1 j
       change g.1 i - i.val ≤ g.1 j - j.val
       omega,
     fun i => by
       have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.isLt
       let last : Fin k := ⟨k - 1, by omega⟩
       have hgap := strictMono_nat_gap g.2.1 (show i ≤ last by change i.val ≤ k - 1; have := i.isLt; omega)
       have hbd := g.2.2 last
       have hlast : last.val = k - 1 := rfl
       rw [hlast] at hgap
       change g.1 i - i.val ≤ M
       omega⟩
  left_inv f := by apply Subtype.ext; funext i; dsimp only; omega
  right_inv g := by
    apply Subtype.ext; funext i; dsimp only
    have h0 := strictMono_val_le g.2.1 i
    omega

private noncomputable instance instFintypeWeakSeq (k M : ℕ) : Fintype (WeakSeq k M) :=
  Fintype.ofEquiv _ (weakSeqEquivStrictSeq0 k M).symm

private lemma card_weakSeq (k M : ℕ) : Fintype.card (WeakSeq k M) = Nat.choose (M + k) k := by
  rw [Fintype.card_congr (weakSeqEquivStrictSeq0 k M), card_strictSeq0]

/-- Asymptotic limit of `(choose (f N) k) / N^k` when `f N / N → c > 0`. -/
private lemma tendsto_choose_div_pow (f : ℕ → ℕ) (k : ℕ) {c : ℝ} (hc : 0 < c)
    (hf : Tendsto (fun N : ℕ => (f N : ℝ) / (N : ℝ)) atTop (nhds c)) :
    Tendsto (fun N : ℕ => (Nat.choose (f N) k : ℝ) / (N : ℝ) ^ k) atTop
      (nhds (c ^ k / (Nat.factorial k : ℝ))) := by
  have hge_k : ∀ᶠ N : ℕ in atTop, k ≤ f N ∧ 1 ≤ N := by
    have hgt : ∀ᶠ N : ℕ in atTop, c / 2 < (f N : ℝ) / (N : ℝ) :=
      hf.eventually (Ioi_mem_nhds (by linarith))
    have hNbig : ∀ᶠ N : ℕ in atTop, max 1 (Nat.ceil (2 * (k : ℝ) / c) + 1) ≤ N :=
      eventually_ge_atTop _
    filter_upwards [hgt, hNbig] with N h1 h2
    have hN1 : 1 ≤ N := le_trans (le_max_left _ _) h2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hN2 : (Nat.ceil (2 * (k : ℝ) / c) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) h2
    have hceil : 2 * (k : ℝ) / c ≤ (Nat.ceil (2 * (k : ℝ) / c) : ℝ) := Nat.le_ceil _
    have hprod : (k : ℝ) < (c / 2) * (N : ℝ) := by
      have h1' : 2 * (k : ℝ) / c < (N : ℝ) := by linarith
      have h2' : 2 * (k : ℝ) < (N : ℝ) * c := (div_lt_iff₀ hc).mp h1'
      linarith
    have hfn : (c / 2) * (N : ℝ) < (f N : ℝ) := (lt_div_iff₀ hNpos).mp h1
    have hk_lt : (k : ℝ) < (f N : ℝ) := hprod.trans hfn
    exact ⟨Nat.le_of_lt (by exact_mod_cast hk_lt), hN1⟩
  have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hcongr : (fun N : ℕ => (Nat.choose (f N) k : ℝ) / (N : ℝ) ^ k) =ᶠ[atTop]
      (fun N : ℕ => (1 / (Nat.factorial k : ℝ)) *
        ∏ i ∈ Finset.range k, ((f N : ℝ) / (N : ℝ) - (i : ℝ) / (N : ℝ))) := by
    filter_upwards [hge_k] with N ⟨hk, hN1⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hdesc : (Nat.factorial k : ℝ) * (Nat.choose (f N) k : ℝ) =
        ∏ i ∈ Finset.range k, ((f N : ℝ) - (i : ℝ)) := by
      have hnat : Nat.factorial k * Nat.choose (f N) k = ∏ i ∈ Finset.range k, (f N - i) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      have hR : ((Nat.factorial k * Nat.choose (f N) k : ℕ) : ℝ) =
          ((∏ i ∈ Finset.range k, (f N - i) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hR
      rw [hR]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hilt : i < k := Finset.mem_range.mp hi
      exact Nat.cast_sub (by omega)
    have hprod_div : (∏ i ∈ Finset.range k, ((f N : ℝ) - (i : ℝ))) / (N : ℝ) ^ k =
        ∏ i ∈ Finset.range k, ((f N : ℝ) / (N : ℝ) - (i : ℝ) / (N : ℝ)) := by
      have hpow : (N : ℝ) ^ k = ∏ _i ∈ Finset.range k, (N : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hpow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun i _ => by rw [sub_div])
    rw [← hprod_div, ← hdesc]
    field_simp [hfac_ne, (pow_pos hNpos k).ne']
  rw [Filter.tendsto_congr' hcongr]
  have hprod_tend : Tendsto (fun N : ℕ => ∏ i ∈ Finset.range k, ((f N : ℝ) / (N : ℝ) - (i : ℝ) / (N : ℝ)))
      atTop (nhds (∏ _i ∈ Finset.range k, (c - 0))) :=
    tendsto_finsetProd (Finset.range k) (fun i _ =>
      hf.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
  have hval : (1 / (Nat.factorial k : ℝ)) * (∏ _i ∈ Finset.range k, (c - 0)) =
      c ^ k / (Nat.factorial k : ℝ) := by
    simp only [sub_zero, Finset.prod_const, Finset.card_range]; ring
  rw [← hval]
  exact hprod_tend.const_mul _

/-- A real polynomial vanishing on all positive integers has all coefficients equal to zero. -/
private lemma poly_coeffs_zero_of_nat_pos : ∀ (d : ℕ) (c : ℕ → ℝ),
    (∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.range (d + 1), c k * (m : ℝ) ^ k = 0) →
    ∀ k ≤ d, c k = 0
  | 0, c, h => by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have h1 := h 1 le_rfl
    simpa using h1
  | d + 1, c, h => by
    have htop : c (d + 1) = 0 := by
      have hsum_tend : Tendsto (fun m : ℕ =>
          c (d + 1) + ∑ k ∈ Finset.range (d + 1), c k / (m : ℝ) ^ (d + 1 - k))
          atTop (nhds (c (d + 1) + ∑ _k ∈ Finset.range (d + 1), (0 : ℝ))) :=
        tendsto_const_nhds.add (tendsto_finsetSum (Finset.range (d + 1)) (fun k hk => by
          have hklt : k < d + 1 := Finset.mem_range.mp hk
          have hpow : Tendsto (fun m : ℕ => (m : ℝ) ^ (d + 1 - k)) atTop atTop :=
            (tendsto_pow_atTop (by omega : d + 1 - k ≠ 0)).comp tendsto_natCast_atTop_atTop
          exact tendsto_const_nhds.div_atTop hpow))
      have hzero : (fun m : ℕ =>
          c (d + 1) + ∑ k ∈ Finset.range (d + 1), c k / (m : ℝ) ^ (d + 1 - k)) =ᶠ[atTop]
          (fun _ : ℕ => (0 : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have h0 := h m hm
        rw [Finset.sum_range_succ] at h0
        have hdiv : (∑ k ∈ Finset.range (d + 1), c k * (m : ℝ) ^ k + c (d + 1) * (m : ℝ) ^ (d + 1)) /
            (m : ℝ) ^ (d + 1) = 0 := by rw [h0, zero_div]
        rw [add_div, Finset.sum_div, mul_div_cancel_right₀ _ (pow_pos hmpos (d + 1)).ne'] at hdiv
        have hterm : ∑ k ∈ Finset.range (d + 1), c k * (m : ℝ) ^ k / (m : ℝ) ^ (d + 1) =
            ∑ k ∈ Finset.range (d + 1), c k / (m : ℝ) ^ (d + 1 - k) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hklt : k < d + 1 := Finset.mem_range.mp hk
          have hpow : (m : ℝ) ^ (d + 1) = (m : ℝ) ^ k * (m : ℝ) ^ (d + 1 - k) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hpow]
          field_simp [(pow_pos hmpos k).ne', (pow_pos hmpos (d + 1 - k)).ne']
        linarith
      have hlim := tendsto_nhds_unique hsum_tend (tendsto_const_nhds.congr' hzero.symm)
      simp only [Finset.sum_const_zero, add_zero] at hlim
      exact hlim
    have hlow : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.range (d + 1), c k * (m : ℝ) ^ k = 0 := by
      intro m hm
      have h0 := h m hm
      rw [Finset.sum_range_succ, htop, zero_mul, add_zero] at h0
      exact h0
    have hih := poly_coeffs_zero_of_nat_pos d c hlow
    intro k hk
    by_cases hke : k = d + 1
    · exact hke ▸ htop
    · exact hih k (by omega)

/-! ### Part 2: Signed-walk destination uniqueness and `±1` circuit-sum bound -/

private lemma isSignedWalk_map_src_dst {G : DiffGraph} {u w : Option (Fin G.n)}
    {ws : List (Fin G.E × Bool)} (hw : IsSignedWalk G u w ws) :
    ws.map (orientSrc G) ++ [w] = u :: ws.map (orientDst G) := by
  induction hw with
  | nil u => rfl
  | @cons u w s p hs hp ih =>
    simp only [List.map_cons, List.cons_append, hs]
    exact congrArg (u :: ·) ih

private lemma circuit_nodup_orientDst {G : DiffGraph} (c : Circuit G) :
    (c.edges.map (orientDst G)).Nodup := by
  have heq := isSignedWalk_map_src_dst c.closed
  rcases hne : c.edges with _ | ⟨s, p⟩
  · exact (c.nonempty hne).elim
  · rw [hne] at heq
    simp only [List.map_cons, List.cons_append] at heq
    have hhs : orientSrc G s = c.base := (List.cons.inj heq).1
    have htail : p.map (orientSrc G) ++ [c.base] = orientDst G s :: p.map (orientDst G) :=
      (List.cons.inj heq).2
    have hperm2 : (orientDst G s :: p.map (orientDst G)).Perm (c.base :: p.map (orientSrc G)) := by
      rw [← htail]
      exact List.perm_append_singleton c.base (p.map (orientSrc G))
    rw [← hhs] at hperm2
    have hnd_src : (orientSrc G s :: p.map (orientSrc G)).Nodup := by
      simpa [hne] using c.nodupVerts
    simpa [hne] using hperm2.nodup_iff.mpr hnd_src

private lemma count_indicator_le_one {α β : Type*} (l : List α)
    (f : α → β) (v : β) (p : α → Bool)
    (hnd : (l.map f).Nodup) (hp : ∀ x ∈ l, p x = true → f x = v) :
    (l.map (fun x => if p x then (1 : ℤ) else 0)).sum ≤ 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hpa : p a = true
    · simp only [hpa, ite_true]
      have hfa : f a = v := hp a (List.mem_cons_self ..) hpa
      have ht0 : (t.map (fun x => if p x then (1 : ℤ) else 0)).sum = 0 := by
        have hall : ∀ x ∈ t, p x = false := by
          intro x hx
          by_contra hpx
          have hpx' : p x = true := by cases h : p x <;> simp_all
          have hfx : f x = v := hp x (List.mem_cons_of_mem _ hx) hpx'
          exact hnd.1 (List.mem_map.mpr ⟨x, hx, hfx.trans hfa.symm⟩)
        have hmap : t.map (fun x => if p x then (1 : ℤ) else 0) = List.replicate t.length 0 := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_replicate]
            have hmem : t[i]'(by simpa using hi1) ∈ t := List.getElem_mem _
            simp [hall _ hmem]
        rw [hmap, List.sum_replicate, smul_zero]
      linarith
    · have hpa' : p a = false := by cases h : p a <;> simp_all
      simp only [hpa', Bool.false_eq_true, ite_false, zero_add]
      exact ih hnd.2 (fun x hx => hp x (List.mem_cons_of_mem _ hx))

private lemma count_indicator_nonneg {α : Type*} (l : List α) (p : α → Bool) :
    0 ≤ (l.map (fun x => if p x then (1 : ℤ) else 0)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    cases p a <;> simp <;> linarith

private lemma sum_pm_one_of_nodup {α β : Type*} (l : List α)
    (f_src f_dst : α → β) (v : β) (p_pos p_neg : α → Bool)
    (hsrc_nd : (l.map f_src).Nodup) (hdst_nd : (l.map f_dst).Nodup)
    (hpos : ∀ x ∈ l, p_pos x = true → f_src x = v)
    (hneg : ∀ x ∈ l, p_neg x = true → f_dst x = v) :
    let s : ℤ := (l.map (fun x => (if p_pos x then (1 : ℤ) else 0) - (if p_neg x then 1 else 0))).sum
    s = -1 ∨ s = 0 ∨ s = 1 := by
  have hsplit : (l.map (fun x => (if p_pos x then (1 : ℤ) else 0) - (if p_neg x then 1 else 0))).sum =
      (l.map (fun x => if p_pos x then (1 : ℤ) else 0)).sum -
      (l.map (fun x => if p_neg x then (1 : ℤ) else 0)).sum := by
    clear hsrc_nd hdst_nd hpos hneg
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
  have h1 := count_indicator_nonneg l p_pos
  have h2 := count_indicator_le_one l f_src v p_pos hsrc_nd hpos
  have h3 := count_indicator_nonneg l p_neg
  have h4 := count_indicator_le_one l f_dst v p_neg hdst_nd hneg
  dsimp only; rw [hsplit]; omega

/-- Binary-power signed sum of any nonempty list of distinct edge indices is nonzero and `< 2^E`. -/
private lemma walkSum_pow2_ne_zero_and_lt {E : ℕ} (w : List (Fin E × Bool))
    (hne : w ≠ []) (hnd : (w.map Prod.fst).Nodup) :
    walkSum w (fun e : Fin E => (2 : ℝ) ^ e.val) ≠ 0 ∧
      |walkSum w (fun e : Fin E => (2 : ℝ) ^ e.val)| < (2 : ℝ) ^ E := by
  classical
  have hgeom (m : ℕ) : ∑ i ∈ Finset.range m, (2 : ℝ) ^ i = (2 : ℝ) ^ m - 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  let S : Finset (Fin E) := (w.map Prod.fst).toFinset
  have habs_le : ∀ (l : List (Fin E × Bool)), (l.map Prod.fst).Nodup →
      |walkSum l (fun e : Fin E => (2 : ℝ) ^ e.val)| ≤
        ∑ e ∈ (l.map Prod.fst).toFinset, (2 : ℝ) ^ e.val := by
    intro l hl
    induction l with
    | nil => simp [walkSum]
    | cons s t ih =>
      simp only [List.map_cons, List.nodup_cons] at hl
      rw [walkSum_cons]
      have hnotmem : s.1 ∉ (t.map Prod.fst).toFinset := by
        simpa [List.mem_toFinset] using hl.1
      have htoF : ((s :: t).map Prod.fst).toFinset = insert s.1 (t.map Prod.fst).toFinset := by
        simp [List.toFinset_cons]
      rw [htoF, Finset.sum_insert hnotmem]
      have htri := abs_add_le (if s.2 then (2 : ℝ) ^ s.1.val else -((2 : ℝ) ^ s.1.val))
        (walkSum t (fun e : Fin E => (2 : ℝ) ^ e.val))
      have hsabs : |(if s.2 then (2 : ℝ) ^ s.1.val else -((2 : ℝ) ^ s.1.val))| = (2 : ℝ) ^ s.1.val := by
        cases s.2 <;> simp [abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _)]
      linarith [ih hl.2]
  have hlt_powE : |walkSum w (fun e : Fin E => (2 : ℝ) ^ e.val)| < (2 : ℝ) ^ E := by
    have h1 := habs_le w hnd
    have h2 : ∑ e ∈ S, (2 : ℝ) ^ e.val ≤ ∑ e : Fin E, (2 : ℝ) ^ e.val :=
      Finset.sum_le_univ_sum_of_nonneg (fun e => by positivity)
    have h3 : ∑ e : Fin E, (2 : ℝ) ^ e.val = ∑ i ∈ Finset.range E, (2 : ℝ) ^ i := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ i)]
    linarith [h1, h2, h3, hgeom E]
  have hne0 : walkSum w (fun e : Fin E => (2 : ℝ) ^ e.val) ≠ 0 := by
    have hSne : S.Nonempty := by
      rcases List.exists_cons_of_ne_nil hne with ⟨s, t, rfl⟩
      exact ⟨s.1, List.mem_toFinset.mpr (by simp)⟩
    obtain ⟨emax, hemax_mem, hemax_max⟩ := S.exists_max_image Fin.val hSne
    have hemax_in_map : emax ∈ w.map Prod.fst := List.mem_toFinset.mp hemax_mem
    rcases List.mem_map.mp hemax_in_map with ⟨smax, hsmax_mem, hsmax_eq⟩
    rcases List.append_of_mem hsmax_mem with ⟨w₁, w₂, hw_eq⟩
    let w' : List (Fin E × Bool) := w₁ ++ w₂
    have hw_sum : walkSum w (fun e : Fin E => (2 : ℝ) ^ e.val) =
        (if smax.2 then (2 : ℝ) ^ emax.val else -((2 : ℝ) ^ emax.val)) +
        walkSum w' (fun e : Fin E => (2 : ℝ) ^ e.val) := by
      rw [hw_eq, walkSum_append, walkSum_cons, walkSum_append, hsmax_eq]; ring
    have hperm : ((w₁ ++ smax :: w₂).map Prod.fst).Perm (smax.1 :: (w'.map Prod.fst)) := by
      rw [List.map_append, List.map_cons, List.map_append]
      exact List.perm_middle
    have hnd_mid : (smax.1 :: (w'.map Prod.fst)).Nodup :=
      hperm.nodup_iff.mp (hw_eq ▸ hnd)
    have hnd' : (w'.map Prod.fst).Nodup := (List.nodup_cons.mp hnd_mid).2
    have hnot_max : emax ∉ (w'.map Prod.fst).toFinset := by
      simpa [List.mem_toFinset, hsmax_eq] using (List.nodup_cons.mp hnd_mid).1
    have hsub_lt : ∀ e ∈ (w'.map Prod.fst).toFinset, e.val < emax.val := by
      intro e he
      have he_mem : e ∈ S := by
        have h1 : e ∈ w'.map Prod.fst := List.mem_toFinset.mp he
        dsimp only [S]; rw [hw_eq]; refine List.mem_toFinset.mpr ?_
        rcases List.mem_map.mp h1 with ⟨s, hs, rfl⟩
        exact List.mem_map.mpr ⟨s, by
          rcases List.mem_append.mp hs with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h), rfl⟩
      have hle : e.val ≤ emax.val := hemax_max e he_mem
      have hne_e : e ≠ emax := fun h => hnot_max (h ▸ he)
      exact lt_of_le_of_ne hle (fun h => hne_e (Fin.ext h))
    have hrest_le : |walkSum w' (fun e : Fin E => (2 : ℝ) ^ e.val)| ≤ (2 : ℝ) ^ emax.val - 1 := by
      have h1 := habs_le w' hnd'
      have h2 : ∑ e ∈ (w'.map Prod.fst).toFinset, (2 : ℝ) ^ e.val ≤
          ∑ i ∈ Finset.range emax.val, (2 : ℝ) ^ i := by
        have himg : ∑ e ∈ (w'.map Prod.fst).toFinset, (2 : ℝ) ^ e.val =
            ∑ i ∈ (w'.map Prod.fst).toFinset.image Fin.val, (2 : ℝ) ^ i := by
          rw [Finset.sum_image (fun a _ b _ h => Fin.ext h)]
        rw [himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => by
            rcases Finset.mem_image.mp hi with ⟨e, he, rfl⟩
            exact Finset.mem_range.mpr (hsub_lt e he))
          (fun _ _ _ => by positivity)
      linarith [h1, h2, hgeom emax.val]
    rw [hw_sum]
    intro h0
    have habs_eq : |if smax.2 then (2 : ℝ) ^ emax.val else -((2 : ℝ) ^ emax.val)| =
        |walkSum w' (fun e : Fin E => (2 : ℝ) ^ e.val)| := by
      have : (if smax.2 then (2 : ℝ) ^ emax.val else -((2 : ℝ) ^ emax.val)) =
          -(walkSum w' (fun e : Fin E => (2 : ℝ) ^ e.val)) := by linarith
      rw [this, abs_neg]
    have hlhs : |if smax.2 then (2 : ℝ) ^ emax.val else -((2 : ℝ) ^ emax.val)| = (2 : ℝ) ^ emax.val := by
      cases smax.2 <;> simp [abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _)]
    linarith
  exact ⟨hne0, hlt_powE⟩

/-! ### Part 3: Bundled gap difference-constraint graph `GapData` -/

structure GapEdge (P : Type) where
  origSrc : Option P
  origDst : Option P
  isUpper : Bool

structure GapData (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (x y : P) where
  d : ℕ
  hdn : d + 1 = Fintype.card P
  eQ : Fin d ≃ {z : P // z ≠ y}
  ix : Fin d
  hix : (eQ ix).1 = x
  edgeList : List (GapEdge P)
  hlow_mem : ∀ p : P, (⟨some p, none, false⟩ : GapEdge P) ∈ edgeList
  hup_mem : ∀ p : P, (⟨none, some p, true⟩ : GapEdge P) ∈ edgeList
  hord_mem : ∀ p q : P, p < q → (⟨some q, some p, false⟩ : GapEdge P) ∈ edgeList
  hmem_cases : ∀ ge ∈ edgeList,
    (∃ p : P, ge = ⟨some p, none, false⟩) ∨
    (∃ p : P, ge = ⟨none, some p, true⟩) ∨
    (∃ p q : P, p < q ∧ ge = ⟨some q, some p, false⟩)
  G : DiffGraph
  hGn : G.n = d
  hGE : G.E = edgeList.length
  getEdge : Fin G.E → GapEdge P
  hgetEdge_mem : ∀ e, getEdge e ∈ edgeList
  hE_mem : ∀ ge ∈ edgeList, ∃ e : Fin G.E, getEdge e = ge
  hG_src : ∀ e, G.src e = match (getEdge e).origSrc with
    | none => none
    | some p => some (Fin.cast hGn.symm (if hp : p = y then ix else eQ.symm ⟨p, hp⟩))
  hG_dst : ∀ e, G.dst e = match (getEdge e).origDst with
    | none => none
    | some p => some (Fin.cast hGn.symm (if hp : p = y then ix else eQ.symm ⟨p, hp⟩))
  hno_loops : ∀ e : Fin G.E, ¬ G.IsLoop e

namespace GapData

variable {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] {x y : P}

def projP (D : GapData P x y) (p : P) : Fin D.d :=
  if hp : p = y then D.ix else D.eQ.symm ⟨p, hp⟩

lemma projP_y (D : GapData P x y) : D.projP y = D.ix := by simp [projP]

lemma projP_x (D : GapData P x y) (hxy_ne : x ≠ y) : D.projP x = D.ix := by
  dsimp only [projP]
  rw [dite_eq_right_of_eq_false (eq_false hxy_ne)]
  apply D.eQ.injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext D.hix.symm

lemma projP_eQ (D : GapData P x y) (i : Fin D.d) : D.projP (D.eQ i).1 = i := by
  dsimp only [projP]
  rw [dite_eq_right_of_eq_false (eq_false (D.eQ i).2)]
  exact D.eQ.symm_apply_apply i

lemma eQ_projP (D : GapData P x y) {p : P} (hp : p ≠ y) : (D.eQ (D.projP p)).1 = p := by
  dsimp only [projP]
  rw [dite_eq_right_of_eq_false (eq_false hp), Equiv.apply_symm_apply]

def origV (D : GapData P x y) : Option P → Option (Fin D.G.n)
  | none => none
  | some p => some (Fin.cast D.hGn.symm (D.projP p))

def cShift (y : P) (u : Option P) : ℝ := if u = some y then 1 else 0

def A (D : GapData P x y) (e : Fin D.G.E) : ℝ :=
  (if (D.getEdge e).isUpper then (1 : ℝ) else 0) +
    (cShift y (D.getEdge e).origSrc - cShift y (D.getEdge e).origDst)

def B (D : GapData P x y) (e : Fin D.G.E) : ℝ :=
  if (D.getEdge e).isUpper then (1 : ℝ) else 0

def hAB (D : GapData P x y) (a b : ℝ) (e : Fin D.G.E) : ℝ :=
  a * D.A e + b * D.B e

noncomputable def eps0 (D : GapData P x y) : ℝ := (2 : ℝ) ^ (-(D.G.E + 1 : ℤ))

def pow2vec (D : GapData P x y) (e : Fin D.G.E) : ℝ := (2 : ℝ) ^ e.val

noncomputable def g (D : GapData P x y) (e : Fin D.G.E) : ℝ :=
  D.hAB 1 1 e + D.eps0 * D.pow2vec e

noncomputable def Ngap (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (x y : P) (j : ℕ) : ℕ :=
  letI := Classical.decEq (LinearExt P)
  (Finset.univ.filter (fun L : LinearExt P => rankOf L y = rankOf L x + j)).card

end GapData

private noncomputable def mkGapData {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    {x y : P} (hxy : IsIncomp x y) : GapData P x y := by
  classical
  have hxy_ne : x ≠ y := fun h => hxy.1 (h ▸ le_rfl)
  let n : ℕ := Fintype.card P
  have hn2 : 2 ≤ n := by
    have : 1 < Fintype.card P := Fintype.one_lt_card_iff.mpr ⟨x, y, hxy_ne⟩
    omega
  let d : ℕ := n - 1
  have hdn : d + 1 = n := by omega
  let Q := {z : P // z ≠ y}
  have hcardQ : Fintype.card Q = d := by
    have hc : Fintype.card {z : P // ¬ z = y} = Fintype.card P - Fintype.card {z : P // z = y} :=
      Fintype.card_subtype_compl (fun z : P => z = y)
    have h1 : Fintype.card {z : P // z = y} = 1 := Fintype.card_unique
    change Fintype.card {z : P // ¬ z = y} = d
    rw [hc, h1]
  let eQ : Fin d ≃ Q := (Fintype.equivFinOfCardEq hcardQ).symm
  let ix : Fin d := eQ.symm ⟨x, hxy_ne⟩
  have hix : (eQ ix).1 = x := by dsimp only [ix]; simp
  let projP : P → Fin d := fun p => if hp : p = y then ix else eQ.symm ⟨p, hp⟩
  have hprojP_eQ (i : Fin d) : projP (eQ i).1 = i := by
    dsimp only [projP]
    rw [dite_eq_right_of_eq_false (eq_false (eQ i).2)]
    exact eQ.symm_apply_apply i
  let origV : Option P → Option (Fin d)
    | none => none
    | some p => some (projP p)
  let pList : List P := (Finset.univ : Finset P).toList
  have hpList_mem (p : P) : p ∈ pList := Finset.mem_toList.mpr (Finset.mem_univ p)
  let ordPairs : List (P × P) :=
    ((Finset.univ : Finset (P × P)).filter (fun pq => pq.1 < pq.2)).toList
  have hordPairs_iff (p q : P) : (p, q) ∈ ordPairs ↔ p < q := by
    simp [ordPairs, Finset.mem_toList]
  let edgeList : List (GapEdge P) :=
    pList.map (fun p => ⟨some p, none, false⟩) ++
    pList.map (fun p => ⟨none, some p, true⟩) ++
    ordPairs.map (fun pq => ⟨some pq.2, some pq.1, false⟩)
  let E : ℕ := edgeList.length
  let getEdge (e : Fin E) : GapEdge P := edgeList.get e
  have hE_mem (ge : GapEdge P) (hge : ge ∈ edgeList) : ∃ e : Fin E, getEdge e = ge := by
    rcases List.mem_iff_get.mp hge with ⟨e, he⟩; exact ⟨e, he⟩
  have hgetEdge_mem (e : Fin E) : getEdge e ∈ edgeList := List.get_mem edgeList e
  have hmem_cases (ge : GapEdge P) (hge : ge ∈ edgeList) :
      (∃ p : P, ge = ⟨some p, none, false⟩) ∨
      (∃ p : P, ge = ⟨none, some p, true⟩) ∨
      (∃ p q : P, p < q ∧ ge = ⟨some q, some p, false⟩) := by
    simp only [edgeList, List.mem_append, List.mem_map] at hge
    rcases hge with (⟨p, _, hp⟩ | ⟨p, _, hp⟩) | ⟨⟨p, q⟩, hpq, heq⟩
    · exact Or.inl ⟨p, hp.symm⟩
    · exact Or.inr (Or.inl ⟨p, hp.symm⟩)
    · exact Or.inr (Or.inr ⟨p, q, (hordPairs_iff p q).mp hpq, heq.symm⟩)
  have hno_loop (e : Fin E) : origV (getEdge e).origSrc ≠ origV (getEdge e).origDst := by
    rcases hmem_cases _ (hgetEdge_mem e) with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, q, hlt, hpq⟩
    · rw [hp]; simp [origV]
    · rw [hp]; simp [origV]
    · rw [hpq]; simp only [origV]
      intro hpeq
      have hpeq' : projP q = projP p := Option.some.inj hpeq
      by_cases hpy : p = y
      · subst p
        have hqy : q ≠ y := hlt.ne'
        have h1 : eQ.symm ⟨q, hqy⟩ = ix := by simpa [projP, hqy] using hpeq'
        have hqx : q = x := congrArg Subtype.val (eQ.symm.injective h1)
        exact hxy.2 (hqx ▸ hlt.le)
      · by_cases hqy : q = y
        · subst q
          have h1 : ix = eQ.symm ⟨p, hpy⟩ := by simpa [projP, hpy] using hpeq'
          have hpx : x = p := congrArg Subtype.val (eQ.symm.injective h1)
          exact hxy.1 (hpx.symm ▸ hlt.le)
        · have h1 : eQ.symm ⟨q, hqy⟩ = eQ.symm ⟨p, hpy⟩ := by simpa [projP, hpy, hqy] using hpeq'
          have hqp : q = p := congrArg Subtype.val (eQ.symm.injective h1)
          exact hlt.ne hqp.symm
  have hstrongConn : ∀ u v : Option (Fin d),
      ∃ p : List (Fin E), IsDirPath (fun e => origV (getEdge e).origSrc)
        (fun e => origV (getEdge e).origDst) u v p := by
    have hto_none (u : Option (Fin d)) :
        ∃ p : List (Fin E), IsDirPath (fun e => origV (getEdge e).origSrc)
          (fun e => origV (getEdge e).origDst) u none p := by
      cases u with
      | none => exact ⟨[], IsDirPath.nil none⟩
      | some i =>
        let p := (eQ i).1
        have hmem : (⟨some p, none, false⟩ : GapEdge P) ∈ edgeList :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hpList_mem p, rfl⟩))
        obtain ⟨e, he⟩ := hE_mem _ hmem
        refine ⟨[e], IsDirPath.cons ?_ ?_⟩
        · simp only [he, origV, p, hprojP_eQ]
        · simp only [he, origV]; exact IsDirPath.nil none
    have hfrom_none (v : Option (Fin d)) :
        ∃ p : List (Fin E), IsDirPath (fun e => origV (getEdge e).origSrc)
          (fun e => origV (getEdge e).origDst) none v p := by
      cases v with
      | none => exact ⟨[], IsDirPath.nil none⟩
      | some i =>
        let p := (eQ i).1
        have hmem : (⟨none, some p, true⟩ : GapEdge P) ∈ edgeList :=
          List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hpList_mem p, rfl⟩))
        obtain ⟨e, he⟩ := hE_mem _ hmem
        refine ⟨[e], IsDirPath.cons ?_ ?_⟩
        · simp only [he, origV]
        · simp only [he, origV, p, hprojP_eQ]; exact IsDirPath.nil (some i)
    intro u v
    obtain ⟨p₁, hp₁⟩ := hto_none u
    obtain ⟨p₂, hp₂⟩ := hfrom_none v
    have happ : ∀ {a b c : Option (Fin d)} {r s : List (Fin E)},
        IsDirPath (fun e => origV (getEdge e).origSrc) (fun e => origV (getEdge e).origDst) a b r →
        IsDirPath (fun e => origV (getEdge e).origSrc) (fun e => origV (getEdge e).origDst) b c s →
        IsDirPath (fun e => origV (getEdge e).origSrc) (fun e => origV (getEdge e).origDst) a c (r ++ s) := by
      intro a b c r s hr hs
      induction hr with
      | nil _ => exact hs
      | cons hsrc _ ih => exact IsDirPath.cons hsrc (ih hs)
    exact ⟨p₁ ++ p₂, happ hp₁ hp₂⟩
  let G : DiffGraph :=
    { n := d
      E := E
      src := fun e => origV (getEdge e).origSrc
      dst := fun e => origV (getEdge e).origDst
      strongConn := hstrongConn }
  exact
    { d := d
      hdn := hdn
      eQ := eQ
      ix := ix
      hix := hix
      edgeList := edgeList
      hlow_mem := fun p => List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hpList_mem p, rfl⟩))
      hup_mem := fun p => List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hpList_mem p, rfl⟩))
      hord_mem := fun p q hpq => List.mem_append_right _ (List.mem_map.mpr ⟨(p, q), (hordPairs_iff p q).mpr hpq, rfl⟩)
      hmem_cases := hmem_cases
      G := G
      hGn := rfl
      hGE := rfl
      getEdge := getEdge
      hgetEdge_mem := hgetEdge_mem
      hE_mem := hE_mem
      hG_src := fun e => rfl
      hG_dst := fun e => rfl
      hno_loops := hno_loop }

/-! ### Part 4: Circuit form, generic feasible chamber, and continuity -/

private lemma gap_circuit_form {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    {x y : P} (D : GapData P x y) (c : Circuit D.G) :
    ∃ k l : ℤ, (k = -1 ∨ k = 0 ∨ k = 1) ∧ (l = -1 ∨ l = 0 ∨ l = 1) ∧
      ∀ a b : ℝ, circuitSum D.G c (D.hAB a b) = (k : ℝ) * (a + b) + (l : ℝ) * a := by
  classical
  have hnd_dst := circuit_nodup_orientDst c
  have hsrc_none (e : Fin D.G.E) (hu : (D.getEdge e).isUpper = true) : D.G.src e = none := by
    rcases D.hmem_cases _ (D.hgetEdge_mem e) with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, q, _, hpq⟩
    · rw [hp] at hu; cases hu
    · rw [D.hG_src, hp]
    · rw [hpq] at hu; cases hu
  let kPos (s : Fin D.G.E × Bool) : Bool := (D.getEdge s.1).isUpper && s.2
  let kNeg (s : Fin D.G.E × Bool) : Bool := (D.getEdge s.1).isUpper && !s.2
  let k : ℤ := (c.edges.map (fun s => (if kPos s then (1 : ℤ) else 0) - (if kNeg s then 1 else 0))).sum
  have hk_pm : k = -1 ∨ k = 0 ∨ k = 1 :=
    sum_pm_one_of_nodup c.edges (orientSrc D.G) (orientDst D.G) none kPos kNeg
      c.nodupVerts hnd_dst
      (fun s _ hs => by
        have h1 : (D.getEdge s.1).isUpper = true ∧ s.2 = true := by simpa [kPos] using hs
        simp [orientSrc, h1.2, hsrc_none s.1 h1.1])
      (fun s _ hs => by
        have h1 : (D.getEdge s.1).isUpper = true ∧ s.2 = false := by simpa [kNeg] using hs
        simp [orientDst, h1.2, hsrc_none s.1 h1.1])
  let isSrcY (e : Fin D.G.E) : Bool := decide ((D.getEdge e).origSrc = some y)
  let isDstY (e : Fin D.G.E) : Bool := decide ((D.getEdge e).origDst = some y)
  let lPos (s : Fin D.G.E × Bool) : Bool := if s.2 then isSrcY s.1 else isDstY s.1
  let lNeg (s : Fin D.G.E × Bool) : Bool := if s.2 then isDstY s.1 else isSrcY s.1
  let l : ℤ := (c.edges.map (fun s => (if lPos s then (1 : ℤ) else 0) - (if lNeg s then 1 else 0))).sum
  let vix : Option (Fin D.G.n) := some (Fin.cast D.hGn.symm D.ix)
  have hsrc_of_y (e : Fin D.G.E) (hy : (D.getEdge e).origSrc = some y) : D.G.src e = vix := by
    rw [D.hG_src e, hy]; simp [vix]
  have hdst_of_y (e : Fin D.G.E) (hy : (D.getEdge e).origDst = some y) : D.G.dst e = vix := by
    rw [D.hG_dst e, hy]; simp [vix]
  have hl_pm : l = -1 ∨ l = 0 ∨ l = 1 :=
    sum_pm_one_of_nodup c.edges (orientSrc D.G) (orientDst D.G) vix lPos lNeg
      c.nodupVerts hnd_dst
      (fun s _ hs => by
        rcases s with ⟨e, b⟩
        cases b with
        | true =>
          have hy : (D.getEdge e).origSrc = some y := by simpa [lPos, isSrcY] using hs
          simp [orientSrc, hsrc_of_y e hy]
        | false =>
          have hy : (D.getEdge e).origDst = some y := by simpa [lPos, isDstY] using hs
          simp [orientSrc, hdst_of_y e hy])
      (fun s _ hs => by
        rcases s with ⟨e, b⟩
        cases b with
        | true =>
          have hy : (D.getEdge e).origDst = some y := by simpa [lNeg, isDstY] using hs
          simp [orientDst, hdst_of_y e hy]
        | false =>
          have hy : (D.getEdge e).origSrc = some y := by simpa [lNeg, isSrcY] using hs
          simp [orientDst, hsrc_of_y e hy])
  refine ⟨k, l, hk_pm, hl_pm, fun a b => ?_⟩
  have hwalk : ∀ w : List (Fin D.G.E × Bool),
      walkSum w (D.hAB a b) =
      (((w.map (fun s => (if kPos s then (1 : ℤ) else 0) - (if kNeg s then 1 else 0))).sum : ℤ) : ℝ) * (a + b) +
      (((w.map (fun s => (if lPos s then (1 : ℤ) else 0) - (if lNeg s then 1 else 0))).sum : ℤ) : ℝ) * a := by
    intro w
    induction w with
    | nil => simp [walkSum]
    | cons s t ih =>
      rw [walkSum_cons, ih]
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      rcases s with ⟨e, dir⟩
      have hstep : (if dir then D.hAB a b e else -D.hAB a b e) =
          ((((if kPos (e, dir) then (1 : ℤ) else 0) - (if kNeg (e, dir) then 1 else 0) : ℤ) : ℝ)) * (a + b) +
          ((((if lPos (e, dir) then (1 : ℤ) else 0) - (if lNeg (e, dir) then 1 else 0) : ℤ) : ℝ)) * a := by
        dsimp only [GapData.hAB, GapData.A, GapData.B, GapData.cShift, kPos, kNeg, lPos, lNeg, isSrcY, isDstY]
        have hup_c := Bool.eq_false_or_eq_true (D.getEdge e).isUpper
        rcases hup_c with hup | hup <;>
          cases dir <;>
          by_cases hs : (D.getEdge e).origSrc = some y <;>
          by_cases hd : (D.getEdge e).origDst = some y <;>
          simp [hup, hs, hd] <;> ring
      rw [hstep]; ring
  exact hwalk c.edges

private lemma gap_generic_chamber_feasible {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    {x y : P} (hxy : IsIncomp x y) (D : GapData P x y) :
    IsGeneric D.G D.g ∧ IsFeasibleChamber D.G D.g ∧
      ∀ a b ε : ℝ, 0 ≤ a → 0 ≤ b → 0 < ε → InChamber D.G D.g (fun e => D.hAB a b e + ε * D.g e) := by
  classical
  have heps0_pos : 0 < D.eps0 := zpow_pos (by norm_num : (0 : ℝ) < 2) _
  have hpert_lt_half (c : Circuit D.G) : |D.eps0 * circuitSum D.G c D.pow2vec| < 1 / 2 := by
    have hlt := (walkSum_pow2_ne_zero_and_lt c.edges c.nonempty c.nodupEdges).2
    rw [abs_mul, abs_of_pos heps0_pos]
    have hprod : D.eps0 * (2 : ℝ) ^ D.G.E = 1 / 2 := by
      dsimp only [GapData.eps0]
      rw [← zpow_natCast (2 : ℝ) D.G.E, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : -(D.G.E + 1 : ℤ) + (D.G.E : ℤ) = -1 := by omega
      rw [hexp]; norm_num
    calc
      D.eps0 * |circuitSum D.G c D.pow2vec| < D.eps0 * (2 : ℝ) ^ D.G.E := mul_lt_mul_of_pos_left hlt heps0_pos
      _ = 1 / 2 := hprod
  have hg_gen : IsGeneric D.G D.g := by
    intro c
    obtain ⟨k, l, hk, hl, hform⟩ := gap_circuit_form D c
    have hg_sum : circuitSum D.G c D.g = ((2 * k + l : ℤ) : ℝ) + D.eps0 * circuitSum D.G c D.pow2vec := by
      change circuitSum D.G c (fun e => D.hAB 1 1 e + D.eps0 * D.pow2vec e) = _
      have h1 := circuitSum_add D.G c (D.hAB 1 1) (fun e => D.eps0 * D.pow2vec e)
      have h2 := circuitSum_smul D.G c D.eps0 D.pow2vec
      rw [h1, h2, hform 1 1]; push_cast; ring
    have hne_p := (walkSum_pow2_ne_zero_and_lt c.edges c.nonempty c.nodupEdges).1
    have hlt_h := hpert_lt_half c
    rw [hg_sum]
    by_cases h0 : 2 * k + l = 0
    · rw [h0, Int.cast_zero, zero_add]
      exact mul_ne_zero heps0_pos.ne' hne_p
    · have habs1 : (1 : ℝ) ≤ |((2 * k + l : ℤ) : ℝ)| := by
        have : (1 : ℤ) ≤ |2 * k + l| := Int.one_le_abs h0
        exact_mod_cast this
      intro hzero
      have heq : ((2 * k + l : ℤ) : ℝ) = -(D.eps0 * circuitSum D.G c D.pow2vec) := by linarith
      have habs_eq : |((2 * k + l : ℤ) : ℝ)| = |D.eps0 * circuitSum D.G c D.pow2vec| := by
        rw [heq, abs_neg]
      linarith
  have hinChamber : ∀ a b ε : ℝ, 0 ≤ a → 0 ≤ b → 0 < ε →
      InChamber D.G D.g (fun e => D.hAB a b e + ε * D.g e) := by
    intro a b ε ha hb hε c
    obtain ⟨k, l, hk, hl, hform⟩ := gap_circuit_form D c
    have hg_sum : circuitSum D.G c D.g = ((2 * k + l : ℤ) : ℝ) + D.eps0 * circuitSum D.G c D.pow2vec := by
      change circuitSum D.G c (fun e => D.hAB 1 1 e + D.eps0 * D.pow2vec e) = _
      have h1 := circuitSum_add D.G c (D.hAB 1 1) (fun e => D.eps0 * D.pow2vec e)
      have h2 := circuitSum_smul D.G c D.eps0 D.pow2vec
      rw [h1, h2, hform 1 1]; push_cast; ring
    have hh_sum : circuitSum D.G c (fun e => D.hAB a b e + ε * D.g e) =
        ((k + l : ℤ) : ℝ) * a + (k : ℝ) * b + ε * circuitSum D.G c D.g := by
      have h1 := circuitSum_add D.G c (D.hAB a b) (fun e => ε * D.g e)
      have h2 := circuitSum_smul D.G c ε D.g
      rw [h1, h2, hform a b]; push_cast; ring
    have hlt_b := abs_lt.mp (hpert_lt_half c)
    rw [hh_sum]
    by_cases h0 : 2 * k + l = 0
    · have hk0 : k = 0 ∧ l = 0 := by rcases hk with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;> omega
      rw [hk0.1, hk0.2]
      simp only [add_zero, Int.cast_zero, zero_mul]
      have hsq : 0 < (circuitSum D.G c D.g) ^ 2 := sq_pos_of_ne_zero (hg_gen c)
      nlinarith
    · by_cases hpos : 0 < 2 * k + l
      · have hge1 : (1 : ℝ) ≤ ((2 * k + l : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ 2 * k + l by omega)
        have hkl_nn : (0 : ℝ) ≤ ((k + l : ℤ) : ℝ) := by
          rcases hk with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;>
            (try omega) <;> norm_num
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by
          rcases hk with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;>
            (try omega) <;> norm_num
        have hgc_pos : 0 < circuitSum D.G c D.g := by rw [hg_sum]; linarith [hlt_b.1, hge1]
        have hlin_nn : 0 ≤ ((k + l : ℤ) : ℝ) * a + (k : ℝ) * b := by nlinarith
        have htot : 0 < ((k + l : ℤ) : ℝ) * a + (k : ℝ) * b + ε * circuitSum D.G c D.g := by nlinarith
        exact mul_pos hgc_pos htot
      · have hle1 : ((2 * k + l : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show 2 * k + l ≤ -1 by omega)
        have hkl_np : ((k + l : ℤ) : ℝ) ≤ 0 := by
          rcases hk with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;>
            (try omega) <;> norm_num
        have hk_np : (k : ℝ) ≤ 0 := by
          rcases hk with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;>
            (try omega) <;> norm_num
        have hgc_neg : circuitSum D.G c D.g < 0 := by rw [hg_sum]; linarith [hlt_b.2, hle1]
        have hlin_np : ((k + l : ℤ) : ℝ) * a + (k : ℝ) * b ≤ 0 := by nlinarith
        have htot : ((k + l : ℤ) : ℝ) * a + (k : ℝ) * b + ε * circuitSum D.G c D.g < 0 := by nlinarith
        exact mul_pos_of_neg_of_neg hgc_neg htot
  have hg_feas : IsFeasibleChamber D.G D.g := by
    obtain ⟨L, hLxy⟩ := exists_linearExt_lt_of_incomp hxy
    let zFullR (p : P) : ℝ :=
      if rankOf L p ≤ rankOf L x then 0
      else if rankOf L p < rankOf L y then 1 / 2
      else 1
    let z0 : Fin D.G.n → ℝ := fun i => zFullR (D.eQ (Fin.cast D.hGn i)).1
    have hz_eval (u : Option P) :
        evalVert z0 (D.origV u) + GapData.cShift y u = match u with | none => 0 | some p => zFullR p := by
      cases u with
      | none => simp [GapData.origV, evalVert, GapData.cShift]
      | some p =>
        by_cases hpy : p = y
        · subst p
          have hz_x : zFullR x = 0 := by simp [zFullR]
          have hz_y : zFullR y = 1 := by
            have h1 : ¬ rankOf L y ≤ rankOf L x := not_le.mpr hLxy
            simp [zFullR, h1]
          simp only [GapData.origV, GapData.projP_y, evalVert, z0, Fin.cast_cast, Fin.cast_eq_self,
            GapData.cShift, ite_true, D.hix, hz_x, hz_y]
          ring
        · simp only [GapData.origV, evalVert, z0, Fin.cast_cast, Fin.cast_eq_self,
            GapData.cShift, Option.some.injEq, hpy, ite_false, add_zero, D.eQ_projP hpy]
    have hsrc_origV (e : Fin D.G.E) : D.G.src e = D.origV (D.getEdge e).origSrc := by
      rw [D.hG_src e]
      cases (D.getEdge e).origSrc <;> rfl
    have hdst_origV (e : Fin D.G.E) : D.G.dst e = D.origV (D.getEdge e).origDst := by
      rw [D.hG_dst e]
      cases (D.getEdge e).origDst <;> rfl
    have hz_strict (e : Fin D.G.E) : diffOp D.G e z0 < D.g e := by
      have hpert_pos : 0 < D.eps0 * D.pow2vec e := mul_pos heps0_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _)
      have hle_AB : diffOp D.G e z0 ≤ D.hAB 1 1 e := by
        have hdiff : diffOp D.G e z0 - D.hAB 1 1 e =
            (evalVert z0 (D.origV (D.getEdge e).origDst) + GapData.cShift y (D.getEdge e).origDst) -
            (evalVert z0 (D.origV (D.getEdge e).origSrc) + GapData.cShift y (D.getEdge e).origSrc) -
            (if (D.getEdge e).isUpper then (2 : ℝ) else 0) := by
          unfold diffOp
          rw [hdst_origV e, hsrc_origV e]
          dsimp only [GapData.hAB, GapData.A, GapData.B]
          split_ifs <;> ring
        rw [hz_eval, hz_eval] at hdiff
        rcases D.hmem_cases _ (D.hgetEdge_mem e) with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, q, hlt, hpq⟩
        · rw [hp] at hdiff
          have hnn : 0 ≤ zFullR p := by dsimp only [zFullR]; split_ifs <;> norm_num
          simp only [Bool.false_eq_true, ite_false] at hdiff; linarith
        · rw [hp] at hdiff
          have hle2 : zFullR p ≤ 2 := by dsimp only [zFullR]; split_ifs <;> norm_num
          simp only [ite_true] at hdiff; linarith
        · rw [hpq] at hdiff
          have hlt' : rankOf L p < rankOf L q := rankOf_strictMono L hlt
          have hmono : zFullR p ≤ zFullR q := by
            dsimp only [zFullR]
            split_ifs <;> first | (norm_num; done) | (exfalso; omega)
          simp only [Bool.false_eq_true, ite_false] at hdiff; linarith
      dsimp only [GapData.g]; linarith
    intro c hdir
    have hstep : ∀ w : List (Fin D.G.E × Bool), w ≠ [] → (∀ s ∈ w, s.2 = true) →
        walkSum w (fun e => diffOp D.G e z0) < walkSum w D.g := by
      intro w hne hw
      induction w with
      | nil => exact (hne rfl).elim
      | cons s t ih =>
        have hs := hw s (List.mem_cons_self ..)
        simp only [walkSum_cons, hs, ite_true]
        cases t with
        | nil => simp only [walkSum_nil, add_zero]; exact hz_strict s.1
        | cons s' t' =>
          have ht : ∀ r ∈ s' :: t', r.2 = true := fun r hr => hw r (List.mem_cons_of_mem _ hr)
          linarith [hz_strict s.1, ih (List.cons_ne_nil _ _) ht]
    have hlt := hstep c.edges c.nonempty hdir
    have h0 : walkSum c.edges (fun e => diffOp D.G e z0) = 0 := circuitSum_diffOp D.G c z0
    change 0 < walkSum c.edges D.g
    linarith
  exact ⟨hg_gen, hg_feas, hinChamber⟩

private lemma gap_W_eq_poly {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    {x y : P} (hxy : IsIncomp x y) (D : GapData P x y) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    W_G D.G (D.hAB a b) = (1 / (Nat.factorial D.d : ℝ)) * chamberForm D.d D.G D.hGn D.g (fun _ => D.hAB a b) := by
  have hcf := gap_generic_chamber_feasible hxy D
  have hEq_eps (ε : ℝ) (hε : 0 < ε) :
      W_G D.G (fun e => D.hAB a b e + ε * D.g e) =
      (1 / (Nat.factorial D.d : ℝ)) * chamberForm D.d D.G D.hGn D.g (fun _ => D.hAB a b + ε • D.g) :=
    W_G_eq_chamberPoly D.G D.hGn (hcf.2.2 a b ε ha hb hε)
  have hL_tend : Tendsto (fun ε : ℝ => W_G D.G (fun e => D.hAB a b e + ε * D.g e))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (W_G D.G (D.hAB a b))) := by
    let Gmax : ℝ := 1 + ∑ e : Fin D.G.E, |D.g e|
    have hGmax_nn : 0 ≤ Gmax := by
      have : 0 ≤ ∑ e : Fin D.G.E, |D.g e| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith
    let B : ℝ := 1 + ∑ e : Fin D.G.E, (|D.hAB a b e| + |D.g e|)
    have hB1 : 1 ≤ B := by
      have : 0 ≤ ∑ e : Fin D.G.E, (|D.hAB a b e| + |D.g e|) := Finset.sum_nonneg (fun _ _ => by positivity)
      linarith
    let K : ℝ := (D.G.E : ℝ) * (2 * (D.G.n : ℝ) * B + 5) ^ (D.G.n - 1) * (2 * Gmax)
    have hK_nn : 0 ≤ K := by positivity
    rw [Metric.tendsto_nhds]
    intro η hη
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min 1 (η / (K + 1)), lt_min zero_lt_one (div_pos hη (by linarith)), fun ε hε hεpos => ?_⟩
    have hε_pos : 0 < ε := hεpos
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε
    have hε1 : ε < 1 := lt_of_lt_of_le hε (min_le_left _ _)
    have hεη : ε < η / (K + 1) := lt_of_lt_of_le hε (min_le_right _ _)
    have hbd1 (e : Fin D.G.E) : |D.hAB a b e| ≤ B := by
      have h1 := Finset.single_le_sum (f := fun j => |D.hAB a b j| + |D.g j|)
        (fun _ _ => by positivity) (Finset.mem_univ e)
      linarith [abs_nonneg (D.g e)]
    have hbd2 (e : Fin D.G.E) : |D.hAB a b e + ε * D.g e| ≤ B := by
      have h1 := Finset.single_le_sum (f := fun j => |D.hAB a b j| + |D.g j|)
        (fun _ _ => by positivity) (Finset.mem_univ e)
      have htri := abs_add_le (D.hAB a b e) (ε * D.g e)
      rw [abs_mul, abs_of_pos hε_pos] at htri
      nlinarith [abs_nonneg (D.g e)]
    have hdiff (e : Fin D.G.E) : |(D.hAB a b e + ε * D.g e) - D.hAB a b e| ≤ ε * Gmax := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hε_pos]
      have hge : |D.g e| ≤ Gmax := by
        have := Finset.single_le_sum (f := fun j => |D.g j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e)
        linarith
      exact mul_le_mul_of_nonneg_left hge hε_pos.le
    have hlip := abs_W_sub_W_le D.G hB1 (mul_nonneg hε_pos.le hGmax_nn)
      hbd1 hbd2 hdiff (fun e hloop => (D.hno_loops e hloop).elim)
    rw [Real.dist_eq]
    have hK_eq : (D.G.E : ℝ) * (2 * (D.G.n : ℝ) * B + 5) ^ (D.G.n - 1) * (2 * (ε * Gmax)) = K * ε := by
      dsimp only [K]; ring
    rw [hK_eq] at hlip
    calc
      |W_G D.G (fun e => D.hAB a b e + ε * D.g e) - W_G D.G (D.hAB a b)| ≤ K * ε := hlip
      _ < (K + 1) * (η / (K + 1)) := by nlinarith
      _ = η := by field_simp [(by linarith : K + 1 ≠ 0)]
  have hR_cont : Continuous (fun ε : ℝ =>
      (1 / (Nat.factorial D.d : ℝ)) * chamberForm D.d D.G D.hGn D.g (fun _ => D.hAB a b + ε • D.g)) := by
    have hexp (ε : ℝ) : chamberForm D.d D.G D.hGn D.g (fun _ => D.hAB a b + ε • D.g) =
        ∑ S ∈ (Finset.univ : Finset (Fin D.d)).powerset,
          ε ^ S.card * chamberForm D.d D.G D.hGn D.g (fun i => if i ∈ S then D.g else D.hAB a b) := by
      simpa using multilinear_expand_t (chamberForm D.d D.G D.hGn D.g)
        (chamberForm_add_at D.G D.hGn D.g) (chamberForm_smul_at D.G D.hGn D.g)
        Finset.univ (fun _ => D.hAB a b) (fun _ => D.g) ε
    have hfun : (fun ε : ℝ =>
        (1 / (Nat.factorial D.d : ℝ)) * chamberForm D.d D.G D.hGn D.g (fun _ => D.hAB a b + ε • D.g)) =
        (fun ε : ℝ => (1 / (Nat.factorial D.d : ℝ)) *
          ∑ S ∈ (Finset.univ : Finset (Fin D.d)).powerset,
            ε ^ S.card * chamberForm D.d D.G D.hGn D.g (fun i => if i ∈ S then D.g else D.hAB a b)) :=
      funext (fun ε => by rw [hexp ε])
    rw [hfun]
    exact continuous_const.mul (continuous_finsetSum _ (fun S _ => (continuous_pow S.card).mul continuous_const))
  have hR_tend : Tendsto (fun ε : ℝ =>
      (1 / (Nat.factorial D.d : ℝ)) * chamberForm D.d D.G D.hGn D.g (fun _ => D.hAB a b + ε • D.g))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / (Nat.factorial D.d : ℝ)) * chamberForm D.d D.G D.hGn D.g (fun _ => D.hAB a b))) := by
    have h0 : Tendsto (fun ε : ℝ =>
        (1 / (Nat.factorial D.d : ℝ)) * chamberForm D.d D.G D.hGn D.g (fun _ => D.hAB a b + ε • D.g))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((1 / (Nat.factorial D.d : ℝ)) * chamberForm D.d D.G D.hGn D.g (fun _ => D.hAB a b + (0 : ℝ) • D.g))) :=
      hR_cont.continuousWithinAt
    simpa only [zero_smul, add_zero] using h0
  have hEv : (fun ε : ℝ => W_G D.G (fun e => D.hAB a b e + ε * D.g e)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ => (1 / (Nat.factorial D.d : ℝ)) * chamberForm D.d D.G D.hGn D.g (fun _ => D.hAB a b + ε • D.g)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hEq_eps ε hε
  exact tendsto_nhds_unique (hL_tend.congr' hEv) hR_tend

/-! ### Part 5: Grid-count squeeze for positive integers `(a, b)` -/

private def zFull {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    {x y : P} (D : GapData P x y) (N a : ℕ) (z : Fin D.G.n → ℤ) (p : P) : ℤ :=
  if p = y then z (Fin.cast D.hGn.symm D.ix) + ((N * a : ℕ) : ℤ)
  else z (Fin.cast D.hGn.symm (D.projP p))

private lemma mem_gap_gridSet_iff {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    {x y : P} (D : GapData P x y) (N a b : ℕ) (z : Fin D.G.n → ℤ) :
    z ∈ gridSet D.G N (D.hAB (a : ℝ) (b : ℝ)) ↔
      (∀ p : P, 0 ≤ zFull D N a z p ∧ zFull D N a z p ≤ ((N * (a + b) : ℕ) : ℤ)) ∧
      (∀ p q : P, p < q → zFull D N a z p ≤ zFull D N a z q) := by
  rw [mem_gridSet]
  have hsrc_origV (e : Fin D.G.E) : D.G.src e = D.origV (D.getEdge e).origSrc := by
    rw [D.hG_src e]
    cases (D.getEdge e).origSrc <;> rfl
  have hdst_origV (e : Fin D.G.E) : D.G.dst e = D.origV (D.getEdge e).origDst := by
    rw [D.hG_dst e]
    cases (D.getEdge e).origDst <;> rfl
  have heval_z (u : Option P) :
      ((evalVert z (D.origV u) : ℤ) : ℝ) + (N : ℝ) * (a : ℝ) * GapData.cShift y u =
      match u with | none => 0 | some p => (zFull D N a z p : ℝ) := by
    cases u with
    | none => simp [GapData.origV, evalVert, GapData.cShift]
    | some p =>
      by_cases hpy : p = y
      · subst p; simp [GapData.origV, GapData.projP_y, evalVert, GapData.cShift, zFull]
      · simp [GapData.origV, evalVert, GapData.cShift, hpy, zFull]
  have hedge_iff (e : Fin D.G.E) :
      (diffOpZ D.G e z : ℝ) ≤ (N : ℝ) * D.hAB (a : ℝ) (b : ℝ) e ↔
      (match (D.getEdge e).origDst with | none => (0 : ℝ) | some p => (zFull D N a z p : ℝ)) -
      (match (D.getEdge e).origSrc with | none => (0 : ℝ) | some p => (zFull D N a z p : ℝ)) ≤
        if (D.getEdge e).isUpper then ((N * (a + b) : ℕ) : ℝ) else 0 := by
    have hdiff : (diffOpZ D.G e z : ℝ) - (N : ℝ) * D.hAB (a : ℝ) (b : ℝ) e =
        (((evalVert z (D.origV (D.getEdge e).origDst) : ℤ) : ℝ) + (N : ℝ) * (a : ℝ) * GapData.cShift y (D.getEdge e).origDst) -
        (((evalVert z (D.origV (D.getEdge e).origSrc) : ℤ) : ℝ) + (N : ℝ) * (a : ℝ) * GapData.cShift y (D.getEdge e).origSrc) -
        (if (D.getEdge e).isUpper then ((N * (a + b) : ℕ) : ℝ) else 0) := by
      unfold diffOpZ
      rw [hdst_origV e, hsrc_origV e]
      dsimp only [GapData.hAB, GapData.A, GapData.B]
      push_cast
      split_ifs <;> ring
    rw [heval_z, heval_z] at hdiff
    constructor <;> intro h <;> linarith
  constructor
  · intro hz
    refine ⟨fun p => ⟨?_, ?_⟩, fun p q hpq => ?_⟩
    · obtain ⟨e, he⟩ := D.hE_mem _ (D.hlow_mem p)
      have h1 := (hedge_iff e).mp (hz e)
      rw [he] at h1; simp only [Bool.false_eq_true, ite_false] at h1
      exact_mod_cast (show (0 : ℝ) ≤ (zFull D N a z p : ℝ) by linarith)
    · obtain ⟨e, he⟩ := D.hE_mem _ (D.hup_mem p)
      have h1 := (hedge_iff e).mp (hz e)
      rw [he] at h1; simp only [ite_true] at h1
      exact_mod_cast (show (zFull D N a z p : ℝ) ≤ ((N * (a + b) : ℕ) : ℝ) by linarith)
    · obtain ⟨e, he⟩ := D.hE_mem _ (D.hord_mem p q hpq)
      have h1 := (hedge_iff e).mp (hz e)
      rw [he] at h1; simp only [Bool.false_eq_true, ite_false] at h1
      exact_mod_cast (show (zFull D N a z p : ℝ) ≤ (zFull D N a z q : ℝ) by linarith)
  · rintro ⟨hbox, hord⟩ e
    rw [hedge_iff e]
    rcases D.hmem_cases _ (D.hgetEdge_mem e) with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, q, hlt, hpq⟩
    · rw [hp]; simp only [Bool.false_eq_true, ite_false]
      have h0 : (0 : ℝ) ≤ (zFull D N a z p : ℝ) := by exact_mod_cast (hbox p).1
      linarith
    · rw [hp]; simp only [ite_true]
      have h1 : (zFull D N a z p : ℝ) ≤ ((N * (a + b) : ℕ) : ℝ) := by exact_mod_cast (hbox p).2
      linarith
    · rw [hpq]; simp only [Bool.false_eq_true, ite_false]
      have h1 : (zFull D N a z p : ℝ) ≤ (zFull D N a z q : ℝ) := by exact_mod_cast hord p q hlt
      linarith

private lemma sum_LPos_eq {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    {x y : P} (D : GapData P x y) (f : ℕ → ℕ) :
    ∑ L : {L : LinearExt P // rankOf L x < rankOf L y}, f (rankOf L.1 y - rankOf L.1 x) =
      ∑ j ∈ Finset.Icc 1 D.d, GapData.Ngap P x y j * f j := by
  classical
  let LPos := {L : LinearExt P // rankOf L x < rankOf L y}
  have hdn := D.hdn
  have hcard_fiber (j : ℕ) (hj : j ∈ Finset.Icc 1 D.d) :
      (Finset.univ.filter (fun L : LPos => rankOf L.1 y - rankOf L.1 x = j)).card = GapData.Ngap P x y j := by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    dsimp only [GapData.Ngap]
    apply Finset.card_bij (fun L _ => L.1)
    · intro L hL
      have h1 := (Finset.mem_filter.mp hL).2
      have h2 := L.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ L.1, by omega⟩
    · intro L₁ _ L₂ _ h; exact Subtype.ext h
    · intro L hL
      have h1 := (Finset.mem_filter.mp hL).2
      exact ⟨⟨L, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun L : LPos => rankOf L.1 y - rankOf L.1 x)
    (t := Finset.Icc 1 D.d) (fun L _ => by
      have hlt := L.2; have hy := rankOf_lt_card L.1 y
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hcongr : ∑ L ∈ Finset.univ.filter (fun L : LPos => rankOf L.1 y - rankOf L.1 x = j),
      f (rankOf L.1 y - rankOf L.1 x) =
      ∑ _L ∈ Finset.univ.filter (fun L : LPos => rankOf L.1 y - rankOf L.1 x = j), f j :=
    Finset.sum_congr rfl (fun L hL => by rw [(Finset.mem_filter.mp hL).2])
  rw [hcongr, Finset.sum_const, smul_eq_mul, hcard_fiber j hj]

private lemma gap_card_lb {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    {x y : P} (D : GapData P x y) (N a b : ℕ) (hN : 1 ≤ N) (ha : 1 ≤ a) :
    ∑ j ∈ Finset.Icc 1 D.d,
      GapData.Ngap P x y j * (Nat.choose (N * a - 1) (j - 1) * Nat.choose (N * b + 1) (Fintype.card P - j)) ≤
      (gridSet D.G N (D.hAB (a : ℝ) (b : ℝ))).card := by
  classical
  let n := Fintype.card P
  let LPos := {L : LinearExt P // rankOf L x < rankOf L y}
  let Dom := Σ L : LPos,
    StrictSeq0 (rankOf L.1 y - rankOf L.1 x - 1) (N * a - 1) ×
    StrictSeq0 (n - (rankOf L.1 y - rankOf L.1 x)) (N * b + 1)
  have hNa : 1 ≤ N * a := Nat.mul_pos hN ha
  have hmul_ab : N * (a + b) = N * a + N * b := Nat.mul_add N a b
  have hcard_Dom : Fintype.card Dom =
      ∑ j ∈ Finset.Icc 1 D.d,
        GapData.Ngap P x y j * (Nat.choose (N * a - 1) (j - 1) * Nat.choose (N * b + 1) (n - j)) := by
    rw [Fintype.card_sigma]
    have hterm (L : LPos) :
        Fintype.card (StrictSeq0 (rankOf L.1 y - rankOf L.1 x - 1) (N * a - 1) ×
          StrictSeq0 (n - (rankOf L.1 y - rankOf L.1 x)) (N * b + 1)) =
        Nat.choose (N * a - 1) (rankOf L.1 y - rankOf L.1 x - 1) *
        Nat.choose (N * b + 1) (n - (rankOf L.1 y - rankOf L.1 x)) := by
      rw [Fintype.card_prod, card_strictSeq0, card_strictSeq0]
    simp only [hterm]
    exact sum_LPos_eq D (fun j => Nat.choose (N * a - 1) (j - 1) * Nat.choose (N * b + 1) (n - j))
  let evalVal (L : LPos)
      (u : StrictSeq0 (rankOf L.1 y - rankOf L.1 x - 1) (N * a - 1))
      (w : StrictSeq0 (n - (rankOf L.1 y - rankOf L.1 x)) (N * b + 1)) (r : ℕ) (hr : r < n) : ℕ :=
    let rx := rankOf L.1 x
    let ry := rankOf L.1 y
    let j := ry - rx
    if h1 : r ≤ rx then w.1 ⟨r, by have := L.2; have := rankOf_lt_card L.1 y; omega⟩
    else if h2 : r < ry then
      w.1 ⟨rx, by have := L.2; have := rankOf_lt_card L.1 y; omega⟩ + (u.1 ⟨r - rx - 1, by omega⟩ + 1)
    else if h3 : r = ry then
      w.1 ⟨rx, by have := L.2; have := rankOf_lt_card L.1 y; omega⟩ + N * a
    else
      w.1 ⟨r - j, by have := L.2; have := rankOf_lt_card L.1 y; omega⟩ + N * a
  have heval_smono (L : LPos)
      (u : StrictSeq0 (rankOf L.1 y - rankOf L.1 x - 1) (N * a - 1))
      (w : StrictSeq0 (n - (rankOf L.1 y - rankOf L.1 x)) (N * b + 1))
      {r₁ r₂ : ℕ} (h1 : r₁ < r₂) (h2 : r₂ < n) :
      evalVal L u w r₁ (h1.trans h2) < evalVal L u w r₂ h2 := by
    have hxyL := L.2; have hry : rankOf L.1 y < n := rankOf_lt_card L.1 y
    dsimp only [evalVal]
    split_ifs
    · exact w.2.1 (by change r₁ < r₂; omega)
    · have := w.2.1.monotone (show (⟨r₁, by omega⟩ : Fin (n - (rankOf L.1 y - rankOf L.1 x))) ≤
        ⟨rankOf L.1 x, by omega⟩ by change r₁ ≤ rankOf L.1 x; omega); omega
    · have := w.2.1.monotone (show (⟨r₁, by omega⟩ : Fin (n - (rankOf L.1 y - rankOf L.1 x))) ≤
        ⟨rankOf L.1 x, by omega⟩ by change r₁ ≤ rankOf L.1 x; omega); omega
    · have := w.2.1 (show (⟨r₁, by omega⟩ : Fin (n - (rankOf L.1 y - rankOf L.1 x))) <
        ⟨r₂ - (rankOf L.1 y - rankOf L.1 x), by omega⟩ by change r₁ < r₂ - (rankOf L.1 y - rankOf L.1 x); omega); omega
    · omega
    · have := u.2.1 (show (⟨r₁ - rankOf L.1 x - 1, by omega⟩ : Fin (rankOf L.1 y - rankOf L.1 x - 1)) <
        ⟨r₂ - rankOf L.1 x - 1, by omega⟩ by change r₁ - rankOf L.1 x - 1 < r₂ - rankOf L.1 x - 1; omega); omega
    · have := u.2.2 ⟨r₁ - rankOf L.1 x - 1, by omega⟩; omega
    · have := u.2.2 ⟨r₁ - rankOf L.1 x - 1, by omega⟩
      have := w.2.1 (show (⟨rankOf L.1 x, by omega⟩ : Fin (n - (rankOf L.1 y - rankOf L.1 x))) <
        ⟨r₂ - (rankOf L.1 y - rankOf L.1 x), by omega⟩ by change rankOf L.1 x < r₂ - (rankOf L.1 y - rankOf L.1 x); omega); omega
    · omega
    · omega
    · omega
    · have := w.2.1 (show (⟨rankOf L.1 x, by omega⟩ : Fin (n - (rankOf L.1 y - rankOf L.1 x))) <
        ⟨r₂ - (rankOf L.1 y - rankOf L.1 x), by omega⟩ by change rankOf L.1 x < r₂ - (rankOf L.1 y - rankOf L.1 x); omega); omega
    · omega
    · omega
    · omega
    · have := w.2.1 (show (⟨r₁ - (rankOf L.1 y - rankOf L.1 x), by omega⟩ : Fin (n - (rankOf L.1 y - rankOf L.1 x))) <
        ⟨r₂ - (rankOf L.1 y - rankOf L.1 x), by omega⟩ by
          change r₁ - (rankOf L.1 y - rankOf L.1 x) < r₂ - (rankOf L.1 y - rankOf L.1 x); omega); omega
  have heval_bd (L : LPos)
      (u : StrictSeq0 (rankOf L.1 y - rankOf L.1 x - 1) (N * a - 1))
      (w : StrictSeq0 (n - (rankOf L.1 y - rankOf L.1 x)) (N * b + 1)) (r : ℕ) (hr : r < n) :
      evalVal L u w r hr ≤ N * (a + b) := by
    have hxyL := L.2; have hry : rankOf L.1 y < n := rankOf_lt_card L.1 y
    dsimp only [evalVal]
    split_ifs
    · have := w.2.2 ⟨r, by omega⟩; omega
    · have h1 := w.2.2 ⟨rankOf L.1 x, by omega⟩
      have h2 := u.2.2 ⟨r - rankOf L.1 x - 1, by omega⟩
      omega
    · have := w.2.2 ⟨rankOf L.1 x, by omega⟩; omega
    · have := w.2.2 ⟨r - (rankOf L.1 y - rankOf L.1 x), by omega⟩; omega
  let toZ (item : Dom) : Fin D.G.n → ℤ := fun i =>
    (evalVal item.1 item.2.1 item.2.2 (rankOf item.1.1 (D.eQ (Fin.cast D.hGn i)).1)
      (rankOf_lt_card item.1.1 _) : ℤ)
  have htoZ_full (item : Dom) (p : P) :
      zFull D N a (toZ item) p =
        (evalVal item.1 item.2.1 item.2.2 (rankOf item.1.1 p) (rankOf_lt_card item.1.1 p) : ℤ) := by
    rcases item with ⟨L, u, w⟩
    have hxyL := L.2; have hry : rankOf L.1 y < n := rankOf_lt_card L.1 y
    dsimp only [zFull, toZ]
    by_cases hpy : p = y
    · subst p
      simp only [ite_true, Fin.cast_cast, Fin.cast_eq_self, D.hix]
      dsimp only [evalVal]
      have hnot1 : ¬ rankOf L.1 y ≤ rankOf L.1 x := not_le.mpr hxyL
      have hnot2 : ¬ rankOf L.1 y < rankOf L.1 y := lt_irrefl _
      simp only [le_refl, dite_true, hnot1, hnot2, dite_false]
      push_cast; ring
    · simp only [hpy, ite_false, Fin.cast_cast, Fin.cast_eq_self, D.eQ_projP hpy]
  have htoZ_mem (item : Dom) : toZ item ∈ gridSet D.G N (D.hAB (a : ℝ) (b : ℝ)) := by
    rw [mem_gap_gridSet_iff]
    refine ⟨fun p => ?_, fun p q hpq => ?_⟩
    · rw [htoZ_full]
      exact ⟨Int.natCast_nonneg _,
        by exact_mod_cast heval_bd item.1 item.2.1 item.2.2 (rankOf item.1.1 p) (rankOf_lt_card item.1.1 p)⟩
    · rw [htoZ_full, htoZ_full]
      exact_mod_cast (heval_smono item.1 item.2.1 item.2.2
        (rankOf_strictMono item.1.1 hpq) (rankOf_lt_card item.1.1 q)).le
  have htoZ_inj : Function.Injective toZ := by
    intro item₁ item₂ heq
    have hfull_eq (p : P) :
        evalVal item₁.1 item₁.2.1 item₁.2.2 (rankOf item₁.1.1 p) (rankOf_lt_card item₁.1.1 p) =
        evalVal item₂.1 item₂.2.1 item₂.2.2 (rankOf item₂.1.1 p) (rankOf_lt_card item₂.1.1 p) := by
      have h1 := congrArg (fun z => zFull D N a z p) heq
      rw [htoZ_full, htoZ_full] at h1
      exact_mod_cast h1
    have hL_eq : item₁.1 = item₂.1 := by
      apply Subtype.ext
      apply LinearExt.ext_before
      intro p q
      have hiff (it : Dom) : rankOf it.1.1 p < rankOf it.1.1 q ↔
          evalVal it.1 it.2.1 it.2.2 (rankOf it.1.1 p) (rankOf_lt_card it.1.1 p) <
          evalVal it.1 it.2.1 it.2.2 (rankOf it.1.1 q) (rankOf_lt_card it.1.1 q) := by
        constructor
        · intro hlt; exact heval_smono it.1 it.2.1 it.2.2 hlt (rankOf_lt_card it.1.1 q)
        · intro hlt
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with he | hgt
          · have hqp : q = p := rankOf_injective it.1.1 he
            subst hqp; exact lt_irrefl _ hlt
          · exact lt_asymm hlt (heval_smono it.1 it.2.1 it.2.2 hgt (rankOf_lt_card it.1.1 p))
      rw [hiff item₁, hiff item₂, hfull_eq p, hfull_eq q]
    rcases item₁ with ⟨L₁, u₁, w₁⟩
    rcases item₂ with ⟨L₂, u₂, w₂⟩
    dsimp only at hL_eq
    subst hL_eq
    have hval_r (r : ℕ) (hr : r < n) : evalVal L₁ u₁ w₁ r hr = evalVal L₁ u₂ w₂ r hr := by
      have hrk : rankOf L₁.1 (L₁.1.toEquiv ⟨r, hr⟩) = r := by simp [rankOf]
      simpa [hrk] using hfull_eq (L₁.1.toEquiv ⟨r, hr⟩)
    have hw_eq : w₁ = w₂ := by
      apply Subtype.ext; funext t
      have hxyL := L₁.2; have hry := rankOf_lt_card L₁.1 y
      by_cases ht : t.val ≤ rankOf L₁.1 x
      · have h1 := hval_r t.val (by omega)
        dsimp only [evalVal] at h1; simp only [ht, dite_true] at h1; exact h1
      · have h1 := hval_r (t.val + (rankOf L₁.1 y - rankOf L₁.1 x)) (by have := t.isLt; omega)
        dsimp only [evalVal] at h1
        have hnot1 : ¬ t.val + (rankOf L₁.1 y - rankOf L₁.1 x) ≤ rankOf L₁.1 x := by omega
        have hnot2 : ¬ t.val + (rankOf L₁.1 y - rankOf L₁.1 x) < rankOf L₁.1 y := by omega
        have hnot3 : ¬ t.val + (rankOf L₁.1 y - rankOf L₁.1 x) = rankOf L₁.1 y := by omega
        simp only [hnot1, hnot2, hnot3, dite_false] at h1
        have hidx : (⟨t.val + (rankOf L₁.1 y - rankOf L₁.1 x) - (rankOf L₁.1 y - rankOf L₁.1 x), by
            have := t.isLt; omega⟩ : Fin (n - (rankOf L₁.1 y - rankOf L₁.1 x))) = t :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at h1; omega
    subst hw_eq
    have hu_eq : u₁ = u₂ := by
      apply Subtype.ext; funext t
      have hxyL := L₁.2; have hry := rankOf_lt_card L₁.1 y; have htlt := t.isLt
      have h1 := hval_r (rankOf L₁.1 x + 1 + t.val) (by omega)
      dsimp only [evalVal] at h1
      have hnot1 : ¬ rankOf L₁.1 x + 1 + t.val ≤ rankOf L₁.1 x := by omega
      have hlt2 : rankOf L₁.1 x + 1 + t.val < rankOf L₁.1 y := by omega
      simp only [hnot1, dite_false, hlt2, dite_true] at h1
      have hidx : (⟨rankOf L₁.1 x + 1 + t.val - rankOf L₁.1 x - 1, by omega⟩ :
          Fin (rankOf L₁.1 y - rankOf L₁.1 x - 1)) = t := Fin.ext (by dsimp only; omega)
      rw [hidx] at h1; omega
    subst hu_eq; rfl
  rw [← hcard_Dom]
  calc
    Fintype.card Dom = (Finset.univ.image toZ).card := by
      rw [Finset.card_image_of_injective _ htoZ_inj, Finset.card_univ]
    _ ≤ (gridSet D.G N (D.hAB (a : ℝ) (b : ℝ))).card :=
      Finset.card_le_card (fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨item, _, rfl⟩
        exact htoZ_mem item)

private lemma gap_card_ub {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    {x y : P} (hxy_ne : x ≠ y) (D : GapData P x y) (N a b : ℕ) (hN : 1 ≤ N) (ha : 1 ≤ a) :
    (gridSet D.G N (D.hAB (a : ℝ) (b : ℝ))).card ≤
      ∑ j ∈ Finset.Icc 1 D.d,
        GapData.Ngap P x y j * (Nat.choose (N * a + (j - 1)) (j - 1) * Nat.choose (N * b + (Fintype.card P - j)) (Fintype.card P - j)) := by
  classical
  let n := Fintype.card P
  let LPos := {L : LinearExt P // rankOf L x < rankOf L y}
  let Cod := Σ L : LPos,
    WeakSeq (rankOf L.1 y - rankOf L.1 x - 1) (N * a) ×
    WeakSeq (n - (rankOf L.1 y - rankOf L.1 x)) (N * b)
  have hNa : 1 ≤ N * a := Nat.mul_pos hN ha
  have hmul_ab : ((N * (a + b) : ℕ) : ℤ) = ((N * a : ℕ) : ℤ) + ((N * b : ℕ) : ℤ) := by
    push_cast; ring
  have hcard_Cod : Fintype.card Cod =
      ∑ j ∈ Finset.Icc 1 D.d,
        GapData.Ngap P x y j * (Nat.choose (N * a + (j - 1)) (j - 1) * Nat.choose (N * b + (n - j)) (n - j)) := by
    rw [Fintype.card_sigma]
    have hterm (L : LPos) :
        Fintype.card (WeakSeq (rankOf L.1 y - rankOf L.1 x - 1) (N * a) ×
          WeakSeq (n - (rankOf L.1 y - rankOf L.1 x)) (N * b)) =
        Nat.choose (N * a + (rankOf L.1 y - rankOf L.1 x - 1)) (rankOf L.1 y - rankOf L.1 x - 1) *
        Nat.choose (N * b + (n - (rankOf L.1 y - rankOf L.1 x))) (n - (rankOf L.1 y - rankOf L.1 x)) := by
      rw [Fintype.card_prod, card_weakSeq, card_weakSeq]
    simp only [hterm]
    exact sum_LPos_eq D (fun j => Nat.choose (N * a + (j - 1)) (j - 1) * Nat.choose (N * b + (n - j)) (n - j))
  obtain ⟨L₀⟩ := nonempty_linearExt P
  let fromCod (c : Cod) (p : P) : ℤ :=
    if h1 : rankOf c.1.1 p ≤ rankOf c.1.1 x then
      (c.2.2.1 ⟨rankOf c.1.1 p, by have := c.1.2; have := rankOf_lt_card c.1.1 y; omega⟩ : ℤ)
    else if h2 : rankOf c.1.1 p < rankOf c.1.1 y then
      (c.2.2.1 ⟨rankOf c.1.1 x, by have := c.1.2; have := rankOf_lt_card c.1.1 y; omega⟩ : ℤ) +
      (c.2.1.1 ⟨rankOf c.1.1 p - rankOf c.1.1 x - 1, by have := c.1.2; omega⟩ : ℤ)
    else if h3 : rankOf c.1.1 p = rankOf c.1.1 y then
      (c.2.2.1 ⟨rankOf c.1.1 x, by have := c.1.2; have := rankOf_lt_card c.1.1 y; omega⟩ : ℤ) +
        ((N * a : ℕ) : ℤ)
    else
      (c.2.2.1 ⟨rankOf c.1.1 p - (rankOf c.1.1 y - rankOf c.1.1 x),
        by have := c.1.2; have := rankOf_lt_card c.1.1 p; omega⟩ : ℤ) + ((N * a : ℕ) : ℤ)
  let toCodWithRec : (s : {z : Fin D.G.n → ℤ // z ∈ gridSet D.G N (D.hAB (a : ℝ) (b : ℝ))}) →
      {c : Cod // ∀ p : P, fromCod c p = zFull D N a s.1 p} := fun ⟨z, hz⟩ =>
    have hgrid := (mem_gap_gridSet_iff D N a b z).mp hz
    let key : P → ℤ ×ₗ ℕ := fun p => toLex (zFull D N a z p, rankOf L₀ p)
    have hkinj : Function.Injective key := fun p q hpq =>
      rankOf_injective L₀ (congrArg (fun t => (ofLex t).2) hpq)
    have hksmono : StrictMono key := fun p q hpq => by
      rcases lt_or_eq_of_le (hgrid.2 p q hpq) with hltz | heqz
      · exact Prod.Lex.lt_iff.mpr (Or.inl hltz)
      · exact Prod.Lex.lt_iff.mpr (Or.inr ⟨heqz, rankOf_strictMono L₀ hpq⟩)
    let L : LinearExt P := LinearExt.ofKey key hkinj hksmono
    have hzy_eq : zFull D N a z y = zFull D N a z x + ((N * a : ℕ) : ℤ) := by
      simp [zFull, hxy_ne, D.projP_x hxy_ne]
    have hLxy : rankOf L x < rankOf L y := by
      rw [LinearExt.ofKey_before]
      have hNaZ : (1 : ℤ) ≤ ((N * a : ℕ) : ℤ) := by exact_mod_cast hNa
      exact Prod.Lex.lt_iff.mpr (Or.inl (by simp only [key, ofLex_toLex]; omega))
    have hmono_L {r₁ r₂ : Fin n} (hr : r₁ ≤ r₂) :
        zFull D N a z (L.toEquiv r₁) ≤ zFull D N a z (L.toEquiv r₂) := by
      rcases eq_or_lt_of_le hr with rfl | hlt
      · exact le_rfl
      · have hrb : rankOf L (L.toEquiv r₁) < rankOf L (L.toEquiv r₂) := by
          change (L.toEquiv.symm (L.toEquiv r₁)).val < (L.toEquiv.symm (L.toEquiv r₂)).val
          simpa using hlt
        rcases Prod.Lex.lt_iff.mp ((LinearExt.ofKey_before key hkinj hksmono _ _).mp hrb) with h | ⟨heq, _⟩
        · exact h.le
        · exact heq.le
    have hLx_eq : L.toEquiv ⟨rankOf L x, rankOf_lt_card L x⟩ = x := by
      have h1 : (⟨rankOf L x, rankOf_lt_card L x⟩ : Fin n) = L.toEquiv.symm x := Fin.ext rfl
      rw [h1, Equiv.apply_symm_apply]
    have hLy_eq : L.toEquiv ⟨rankOf L y, rankOf_lt_card L y⟩ = y := by
      have h1 : (⟨rankOf L y, rankOf_lt_card L y⟩ : Fin n) = L.toEquiv.symm y := Fin.ext rfl
      rw [h1, Equiv.apply_symm_apply]
    let ufn : Fin (rankOf L y - rankOf L x - 1) → ℕ := fun t =>
      (zFull D N a z (L.toEquiv ⟨rankOf L x + 1 + t.val, by have := t.isLt; have := rankOf_lt_card L y; omega⟩) -
        zFull D N a z x).toNat
    have hu_mono : Monotone ufn := fun t₁ t₂ ht => by
      have hm := hmono_L (r₁ := ⟨rankOf L x + 1 + t₁.val, by have := t₁.isLt; have := rankOf_lt_card L y; omega⟩)
        (r₂ := ⟨rankOf L x + 1 + t₂.val, by have := t₂.isLt; have := rankOf_lt_card L y; omega⟩)
        (by change rankOf L x + 1 + t₁.val ≤ rankOf L x + 1 + t₂.val; exact Nat.add_le_add_left ht _)
      dsimp only [ufn]; omega
    have hu_bd : ∀ t, ufn t ≤ N * a := fun t => by
      have hm := hmono_L (r₁ := ⟨rankOf L x + 1 + t.val, by have := t.isLt; have := rankOf_lt_card L y; omega⟩)
        (r₂ := ⟨rankOf L y, rankOf_lt_card L y⟩)
        (by change rankOf L x + 1 + t.val ≤ rankOf L y; have := t.isLt; omega)
      rw [hLy_eq, hzy_eq] at hm; dsimp only [ufn]; omega
    let wfn : Fin (n - (rankOf L y - rankOf L x)) → ℕ := fun t =>
      if ht : t.val ≤ rankOf L x then
        (zFull D N a z (L.toEquiv ⟨t.val, by have := rankOf_lt_card L x; omega⟩)).toNat
      else
        (zFull D N a z (L.toEquiv ⟨t.val + (rankOf L y - rankOf L x), by have := t.isLt; omega⟩) -
          ((N * a : ℕ) : ℤ)).toNat
    have hw_mono : Monotone wfn := fun t₁ t₂ ht => by
      dsimp only [wfn]
      split_ifs with h1 h2 h3
      · have hm := hmono_L (r₁ := ⟨t₁.val, by have := rankOf_lt_card L x; omega⟩)
          (r₂ := ⟨t₂.val, by have := rankOf_lt_card L x; omega⟩) ht
        exact Int.toNat_le_toNat hm
      · have hle1 := hmono_L (r₁ := ⟨t₁.val, by have := rankOf_lt_card L x; omega⟩)
          (r₂ := ⟨rankOf L x, rankOf_lt_card L x⟩) h1
        have hle2 := hmono_L (r₁ := ⟨rankOf L y, rankOf_lt_card L y⟩)
          (r₂ := ⟨t₂.val + (rankOf L y - rankOf L x), by have := t₂.isLt; omega⟩)
          (by change rankOf L y ≤ t₂.val + (rankOf L y - rankOf L x); omega)
        rw [hLx_eq] at hle1; rw [hLy_eq, hzy_eq] at hle2
        have h0 := (hgrid.1 (L.toEquiv ⟨t₁.val, by have := rankOf_lt_card L x; omega⟩)).1; omega
      · omega
      · have hm := hmono_L (r₁ := ⟨t₁.val + (rankOf L y - rankOf L x), by have := t₁.isLt; omega⟩)
          (r₂ := ⟨t₂.val + (rankOf L y - rankOf L x), by have := t₂.isLt; omega⟩)
          (by change t₁.val + _ ≤ t₂.val + _; exact Nat.add_le_add_right ht _)
        omega
    have hw_bd : ∀ t, wfn t ≤ N * b := fun t => by
      dsimp only [wfn]
      split_ifs with h1
      · have hle1 := hmono_L (r₁ := ⟨t.val, by have := rankOf_lt_card L x; omega⟩)
          (r₂ := ⟨rankOf L x, rankOf_lt_card L x⟩) h1
        rw [hLx_eq] at hle1
        have hub := (hgrid.1 y).2
        rw [hzy_eq] at hub; omega
      · have hub := (hgrid.1 (L.toEquiv ⟨t.val + (rankOf L y - rankOf L x), by have := t.isLt; omega⟩)).2
        omega
    have hrec : ∀ p : P, fromCod ⟨⟨L, hLxy⟩, ⟨ufn, hu_mono, hu_bd⟩, ⟨wfn, hw_mono, hw_bd⟩⟩ p =
        zFull D N a z p := fun p => by
      have hp_eq : L.toEquiv ⟨rankOf L p, rankOf_lt_card L p⟩ = p := by
        have h1 : (⟨rankOf L p, rankOf_lt_card L p⟩ : Fin n) = L.toEquiv.symm p := Fin.ext rfl
        rw [h1, Equiv.apply_symm_apply]
      have hwx : (wfn ⟨rankOf L x, by have := rankOf_lt_card L y; omega⟩ : ℤ) = zFull D N a z x := by
        dsimp only [wfn]
        rw [dite_eq_left_of_eq_true (eq_true le_rfl), hLx_eq, Int.toNat_of_nonneg (hgrid.1 x).1]
      dsimp only [fromCod]
      split_ifs with h1 h2 h3
      · dsimp only [wfn]
        rw [dite_eq_left_of_eq_true (eq_true h1), hp_eq, Int.toNat_of_nonneg (hgrid.1 p).1]
      · rw [hwx]
        dsimp only [ufn]
        have hidx : (⟨rankOf L x + 1 + (rankOf L p - rankOf L x - 1), by
            have := rankOf_lt_card L p; omega⟩ : Fin n) = ⟨rankOf L p, rankOf_lt_card L p⟩ :=
          Fin.ext (by dsimp only; omega)
        have hge : zFull D N a z x ≤ zFull D N a z p := by
          have := hmono_L (r₁ := ⟨rankOf L x, rankOf_lt_card L x⟩) (r₂ := ⟨rankOf L p, rankOf_lt_card L p⟩)
            (by change rankOf L x ≤ rankOf L p; omega)
          rwa [hLx_eq, hp_eq] at this
        rw [hidx, hp_eq, Int.toNat_of_nonneg (by omega)]; ring
      · rw [hwx]
        have hpy : p = y := rankOf_injective L h3
        subst p; exact hzy_eq.symm
      · have hnot : ¬ rankOf L p - (rankOf L y - rankOf L x) ≤ rankOf L x := by omega
        dsimp only [wfn]
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
        have hidx : (⟨rankOf L p - (rankOf L y - rankOf L x) + (rankOf L y - rankOf L x), by
            have := rankOf_lt_card L p; omega⟩ : Fin n) = ⟨rankOf L p, rankOf_lt_card L p⟩ :=
          Fin.ext (by dsimp only; omega)
        have hge : zFull D N a z y ≤ zFull D N a z p := by
          have := hmono_L (r₁ := ⟨rankOf L y, rankOf_lt_card L y⟩) (r₂ := ⟨rankOf L p, rankOf_lt_card L p⟩)
            (by change rankOf L y ≤ rankOf L p; omega)
          rwa [hLy_eq, hp_eq] at this
        have h0 := (hgrid.1 x).1
        rw [hidx, hp_eq, Int.toNat_of_nonneg (by omega)]; ring
    ⟨⟨⟨L, hLxy⟩, ⟨ufn, hu_mono, hu_bd⟩, ⟨wfn, hw_mono, hw_bd⟩⟩, hrec⟩
  have htoCod_inj : Function.Injective (fun s => (toCodWithRec s).1) := by
    intro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
    dsimp only at heq
    apply Subtype.ext
    funext i
    let p := (D.eQ (Fin.cast D.hGn i)).1
    have h1 : fromCod (toCodWithRec ⟨z₁, hz₁⟩).1 p = zFull D N a z₁ p := (toCodWithRec ⟨z₁, hz₁⟩).2 p
    have h2 : fromCod (toCodWithRec ⟨z₂, hz₂⟩).1 p = zFull D N a z₂ p := (toCodWithRec ⟨z₂, hz₂⟩).2 p
    rw [heq] at h1
    have hne_i : p ≠ y := (D.eQ (Fin.cast D.hGn i)).2
    have hzi (z : Fin D.G.n → ℤ) : zFull D N a z p = z i := by
      simp [zFull, hne_i, p, D.projP_eQ]
    change z₁ i = z₂ i
    rw [← hzi z₁, ← hzi z₂, ← h1, ← h2]
  rw [← hcard_Cod]
  have hcard_sub : (gridSet D.G N (D.hAB (a : ℝ) (b : ℝ))).card =
      Fintype.card {z : Fin D.G.n → ℤ // z ∈ gridSet D.G N (D.hAB (a : ℝ) (b : ℝ))} := (Fintype.card_coe _).symm
  rw [hcard_sub]
  exact Fintype.card_le_of_injective (fun s => (toCodWithRec s).1) htoCod_inj

private lemma gap_W_grid_formula {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    {x y : P} (hxy_ne : x ≠ y) (D : GapData P x y) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    W_G D.G (D.hAB (a : ℝ) (b : ℝ)) =
      ∑ j ∈ Finset.Icc 1 D.d,
        (GapData.Ngap P x y j : ℝ) * ((a : ℝ) ^ (j - 1) * (b : ℝ) ^ (Fintype.card P - j)) /
          ((Nat.factorial (j - 1) : ℝ) * (Nat.factorial (Fintype.card P - j) : ℝ)) := by
  let n := Fintype.card P
  have hdn := D.hdn
  let LimVal : ℝ := ∑ j ∈ Finset.Icc 1 D.d,
    (GapData.Ngap P x y j : ℝ) * ((a : ℝ) ^ (j - 1) * (b : ℝ) ^ (n - j)) /
      ((Nat.factorial (j - 1) : ℝ) * (Nat.factorial (n - j) : ℝ))
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hpow_split (N j : ℕ) (hj : j ∈ Finset.Icc 1 D.d) :
      (N : ℝ) ^ D.G.n = (N : ℝ) ^ (j - 1) * (N : ℝ) ^ (n - j) := by
    have h1 := (Finset.mem_Icc.mp hj).1; have h2 := (Finset.mem_Icc.mp hj).2
    rw [D.hGn, ← pow_add]; congr 1; omega
  have hterm_tend (j : ℕ) (hj : j ∈ Finset.Icc 1 D.d) (fa fb : ℕ → ℕ)
      (hfa : Tendsto (fun N : ℕ => (fa N : ℝ) / (N : ℝ)) atTop (nhds (a : ℝ)))
      (hfb : Tendsto (fun N : ℕ => (fb N : ℝ) / (N : ℝ)) atTop (nhds (b : ℝ))) :
      Tendsto (fun N : ℕ =>
        ((GapData.Ngap P x y j * (Nat.choose (fa N) (j - 1) * Nat.choose (fb N) (n - j)) : ℕ) : ℝ) /
          (N : ℝ) ^ D.G.n)
        atTop (nhds ((GapData.Ngap P x y j : ℝ) * ((a : ℝ) ^ (j - 1) * (b : ℝ) ^ (n - j)) /
          ((Nat.factorial (j - 1) : ℝ) * (Nat.factorial (n - j) : ℝ)))) := by
    have hcongr : (fun N : ℕ =>
        ((GapData.Ngap P x y j * (Nat.choose (fa N) (j - 1) * Nat.choose (fb N) (n - j)) : ℕ) : ℝ) /
          (N : ℝ) ^ D.G.n) =
        (fun N : ℕ => (GapData.Ngap P x y j : ℝ) *
          (((Nat.choose (fa N) (j - 1) : ℝ) / (N : ℝ) ^ (j - 1)) *
           ((Nat.choose (fb N) (n - j) : ℝ) / (N : ℝ) ^ (n - j)))) := by
      funext N; rw [hpow_split N j hj]; push_cast; ring
    rw [hcongr]
    have ht1 := tendsto_choose_div_pow fa (j - 1) ha_pos hfa
    have ht2 := tendsto_choose_div_pow fb (n - j) hb_pos hfb
    have hval : (GapData.Ngap P x y j : ℝ) * (((a : ℝ) ^ (j - 1) / (Nat.factorial (j - 1) : ℝ)) *
        ((b : ℝ) ^ (n - j) / (Nat.factorial (n - j) : ℝ))) =
        (GapData.Ngap P x y j : ℝ) * ((a : ℝ) ^ (j - 1) * (b : ℝ) ^ (n - j)) /
          ((Nat.factorial (j - 1) : ℝ) * (Nat.factorial (n - j) : ℝ)) := by ring
    rw [← hval]
    exact (ht1.mul ht2).const_mul _
  have hlin_tend (c : ℕ) (off : ℕ) :
      Tendsto (fun N : ℕ => ((N * c + off : ℕ) : ℝ) / (N : ℝ)) atTop (nhds (c : ℝ)) := by
    have hcongr : (fun N : ℕ => ((N * c + off : ℕ) : ℝ) / (N : ℝ)) =ᶠ[atTop]
        (fun N : ℕ => (c : ℝ) + (off : ℝ) / (N : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      push_cast; field_simp [hNpos.ne']
    rw [Filter.tendsto_congr' hcongr]
    simpa only [add_zero] using (tendsto_const_nhds (x := (c : ℝ))).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hsub1_tend (c : ℕ) (hc : 1 ≤ c) :
      Tendsto (fun N : ℕ => ((N * c - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (nhds (c : ℝ)) := by
    have hcongr : (fun N : ℕ => ((N * c - 1 : ℕ) : ℝ) / (N : ℝ)) =ᶠ[atTop]
        (fun N : ℕ => (c : ℝ) - (1 : ℝ) / (N : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have h1 : 1 ≤ N * c := Nat.mul_pos hN hc
      rw [Nat.cast_sub h1]; push_cast; field_simp [hNpos.ne']
    rw [Filter.tendsto_congr' hcongr]
    simpa only [sub_zero] using (tendsto_const_nhds (x := (c : ℝ))).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hlb_tend : Tendsto (fun N : ℕ =>
      ∑ j ∈ Finset.Icc 1 D.d,
        ((GapData.Ngap P x y j * (Nat.choose (N * a - 1) (j - 1) * Nat.choose (N * b + 1) (n - j)) : ℕ) : ℝ) /
          (N : ℝ) ^ D.G.n) atTop (nhds LimVal) :=
    tendsto_finsetSum (Finset.Icc 1 D.d) (fun j hj =>
      hterm_tend j hj (fun N => N * a - 1) (fun N => N * b + 1) (hsub1_tend a ha) (hlin_tend b 1))
  have hub_tend : Tendsto (fun N : ℕ =>
      ∑ j ∈ Finset.Icc 1 D.d,
        ((GapData.Ngap P x y j * (Nat.choose (N * a + (j - 1)) (j - 1) * Nat.choose (N * b + (n - j)) (n - j)) : ℕ) : ℝ) /
          (N : ℝ) ^ D.G.n) atTop (nhds LimVal) :=
    tendsto_finsetSum (Finset.Icc 1 D.d) (fun j hj =>
      hterm_tend j hj (fun N => N * a + (j - 1)) (fun N => N * b + (n - j))
        (hlin_tend a (j - 1)) (hlin_tend b (n - j)))
  have hQ_lb : ∀ᶠ N : ℕ in atTop,
      (∑ j ∈ Finset.Icc 1 D.d,
        ((GapData.Ngap P x y j * (Nat.choose (N * a - 1) (j - 1) * Nat.choose (N * b + 1) (n - j)) : ℕ) : ℝ) /
          (N : ℝ) ^ D.G.n) ≤ Q_N D.G N (D.hAB (a : ℝ) (b : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [← Finset.sum_div]; unfold Q_N
    have hle : ((∑ j ∈ Finset.Icc 1 D.d,
        GapData.Ngap P x y j * (Nat.choose (N * a - 1) (j - 1) * Nat.choose (N * b + 1) (n - j)) : ℕ) : ℝ) ≤
        ((gridSet D.G N (D.hAB (a : ℝ) (b : ℝ))).card : ℝ) := by exact_mod_cast gap_card_lb D N a b hN ha
    rw [Nat.cast_sum] at hle
    exact div_le_div_of_nonneg_right hle (pow_nonneg hNpos.le _)
  have hQ_ub : ∀ᶠ N : ℕ in atTop,
      Q_N D.G N (D.hAB (a : ℝ) (b : ℝ)) ≤
      (∑ j ∈ Finset.Icc 1 D.d,
        ((GapData.Ngap P x y j * (Nat.choose (N * a + (j - 1)) (j - 1) * Nat.choose (N * b + (n - j)) (n - j)) : ℕ) : ℝ) /
          (N : ℝ) ^ D.G.n) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [← Finset.sum_div]; unfold Q_N
    have hle : ((gridSet D.G N (D.hAB (a : ℝ) (b : ℝ))).card : ℝ) ≤
        ((∑ j ∈ Finset.Icc 1 D.d,
          GapData.Ngap P x y j * (Nat.choose (N * a + (j - 1)) (j - 1) * Nat.choose (N * b + (n - j)) (n - j)) : ℕ) : ℝ) := by
      exact_mod_cast gap_card_ub hxy_ne D N a b hN ha
    rw [Nat.cast_sum] at hle
    exact div_le_div_of_nonneg_right hle (pow_nonneg hNpos.le _)
  have h1 := le_of_tendsto_of_tendsto hlb_tend (tendsto_Q_N_W_G D.G _) hQ_lb
  have h2 := le_of_tendsto_of_tendsto (tendsto_Q_N_W_G D.G _) hub_tend hQ_ub
  exact le_antisymm h2 h1

/-! ### Part 6: Coefficient extraction `T_C(A^[k], B^[d-k]) = N_{k+1}` and Kahn–Saks proof -/

private lemma gap_T_AB_eq {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    {x y : P} (hxy : IsIncomp x y) (D : GapData P x y) (k : ℕ) (hk : k ≤ D.d) :
    chamberForm D.d D.G D.hGn D.g (fun i : Fin D.d => if i.val < k then D.A else D.B) =
      (GapData.Ngap P x y (k + 1) : ℝ) := by
  classical
  have hxy_ne : x ≠ y := fun h => hxy.1 (h ▸ le_rfl)
  have hg_gen := (gap_generic_chamber_feasible hxy D).1
  let T_AB (r : ℕ) : ℝ := chamberForm D.d D.G D.hGn D.g (fun i : Fin D.d => if i.val < r then D.A else D.B)
  have hexp_a (a : ℝ) :
      (1 / (Nat.factorial D.d : ℝ)) * chamberForm D.d D.G D.hGn D.g (fun _ => D.hAB a 1) =
      ∑ r ∈ Finset.range (D.d + 1),
        (T_AB r / ((Nat.factorial r : ℝ) * (Nat.factorial (D.d - r) : ℝ))) * a ^ r := by
    have hfun_ab : D.hAB a 1 = D.B + a • D.A := by
      funext e; simp [GapData.hAB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfun_ab]
    have hexp := multilinear_expand_t (chamberForm D.d D.G D.hGn D.g)
      (chamberForm_add_at D.G D.hGn D.g) (chamberForm_smul_at D.G D.hGn D.g)
      Finset.univ (fun _ => D.B) (fun _ => D.A) a
    simp only [Finset.mem_univ, ite_true, Finset.powerset_univ] at hexp
    rw [hexp, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (D.d + 1))
      (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hrle : r ≤ D.d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hterm_S (S : Finset (Fin D.d)) (hS : S.card = r) :
        chamberForm D.d D.G D.hGn D.g (fun i => if i ∈ S then D.A else D.B) = T_AB r := by
      let Tset : Finset (Fin D.d) := Finset.univ.filter (fun i : Fin D.d => i.val < r)
      have hTcard : Tset.card = r := by rw [Fin.card_filter_val_lt, min_eq_right hrle]
      have hSc_card : Sᶜ.card = Tsetᶜ.card := by
        rw [Finset.card_compl, Finset.card_compl, hS, hTcard]
      let e1 : {i : Fin D.d // i ∈ Tset} ≃ {i : Fin D.d // i ∈ S} :=
        Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hTcard, hS])
      let e2 : {i : Fin D.d // i ∈ Tsetᶜ} ≃ {i : Fin D.d // i ∈ Sᶜ} :=
        Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hSc_card])
      let σ : Equiv.Perm (Fin D.d) :=
        { toFun := fun i => if hi : i ∈ Tset then (e1 ⟨i, hi⟩).1 else (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1
          invFun := fun j => if hj : j ∈ S then (e1.symm ⟨j, hj⟩).1 else (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
          left_inv := fun i => by
            by_cases hi : i ∈ Tset
            · simp only [hi, dite_true, (e1 ⟨i, hi⟩).2, Subtype.eta, Equiv.symm_apply_apply]
            · have hnot : (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ S :=
                Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr hi⟩).2
              simp only [hi, hnot, dite_false, Subtype.eta, Equiv.symm_apply_apply]
          right_inv := fun j => by
            by_cases hj : j ∈ S
            · simp only [hj, dite_true, (e1.symm ⟨j, hj⟩).2, Subtype.eta, Equiv.apply_symm_apply]
            · have hnot : (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ Tset :=
                Finset.mem_compl.mp (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
              simp only [hj, hnot, dite_false, Subtype.eta, Equiv.apply_symm_apply] }
      have hcomp : (fun i : Fin D.d => if i.val < r then D.A else D.B) =
          (fun i : Fin D.d => if i ∈ S then D.A else D.B) ∘ σ := by
        funext i
        simp only [Function.comp_apply]
        by_cases hi : i.val < r
        · have hiT : i ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          have hσ : σ i ∈ S := by simp only [σ, Equiv.coe_fn_mk, hiT, dite_true]; exact (e1 ⟨i, hiT⟩).2
          simp [hi, hσ]
        · have hiT : i ∉ Tset := fun h => hi (Finset.mem_filter.mp h).2
          have hσ : σ i ∉ S := by
            simp only [σ, Equiv.coe_fn_mk, hiT, dite_false]
            exact Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr hiT⟩).2
          simp [hi, hσ]
      dsimp only [T_AB]
      rw [hcomp, chamberForm_symm D.G D.hGn hg_gen]
    have hcongr : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin D.d) => S.card = r),
        (1 / (Nat.factorial D.d : ℝ)) * (a ^ S.card * chamberForm D.d D.G D.hGn D.g (fun i => if i ∈ S then D.A else D.B)) =
        ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin D.d) => S.card = r),
          (1 / (Nat.factorial D.d : ℝ)) * (a ^ r * T_AB r) :=
      Finset.sum_congr rfl (fun S hS => by
        have hc := (Finset.mem_filter.mp hS).2
        rw [hc, hterm_S S hc])
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard_r : (Finset.univ.filter (fun S : Finset (Fin D.d) => S.card = r)).card = Nat.choose D.d r := by
      have hrew : Finset.univ.filter (fun S : Finset (Fin D.d) => S.card = r) =
          (Finset.univ : Finset (Fin D.d)).powersetCard r := by
        ext S; simp [Finset.mem_powersetCard]
      rw [hrew, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard_r]
    have hch : (Nat.choose D.d r : ℝ) * ((Nat.factorial r : ℝ) * (Nat.factorial (D.d - r) : ℝ)) =
        (Nat.factorial D.d : ℝ) := by
      rw [← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrle
    have hfr : (Nat.factorial r : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
    have hfdr : (Nat.factorial (D.d - r) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (D.d - r)).ne'
    have hch_div : (Nat.choose D.d r : ℝ) / (Nat.factorial D.d : ℝ) =
        1 / ((Nat.factorial r : ℝ) * (Nat.factorial (D.d - r) : ℝ)) := by
      rw [← hch]; field_simp [hfr, hfdr, (by exact_mod_cast (Nat.choose_pos hrle).ne' : (Nat.choose D.d r : ℝ) ≠ 0)]
    calc
      (Nat.choose D.d r : ℝ) * ((1 / (Nat.factorial D.d : ℝ)) * (a ^ r * T_AB r))
          = ((Nat.choose D.d r : ℝ) / (Nat.factorial D.d : ℝ)) * (a ^ r * T_AB r) := by ring
      _ = (1 / ((Nat.factorial r : ℝ) * (Nat.factorial (D.d - r) : ℝ))) * (a ^ r * T_AB r) := by rw [hch_div]
      _ = _ := by ring
  let diffCoeff (r : ℕ) : ℝ :=
    (T_AB r - (GapData.Ngap P x y (r + 1) : ℝ)) / ((Nat.factorial r : ℝ) * (Nat.factorial (D.d - r) : ℝ))
  have hvanish : ∀ a : ℕ, 1 ≤ a → ∑ r ∈ Finset.range (D.d + 1), diffCoeff r * (a : ℝ) ^ r = 0 := by
    intro a ha
    have h1 := gap_W_eq_poly hxy D (a : ℝ) 1 (Nat.cast_nonneg a) zero_le_one
    have h2 := gap_W_grid_formula hxy_ne D a 1 ha le_rfl
    rw [hexp_a (a : ℝ)] at h1
    have hNgap_n : GapData.Ngap P x y (D.d + 1) = 0 := by
      dsimp only [GapData.Ngap]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro L _; have hy := rankOf_lt_card L y; have := D.hdn; omega
    have hrhs_rew : ∑ j ∈ Finset.Icc 1 D.d,
        (GapData.Ngap P x y j : ℝ) * ((a : ℝ) ^ (j - 1) * (1 : ℝ) ^ (Fintype.card P - j)) /
          ((Nat.factorial (j - 1) : ℝ) * (Nat.factorial (Fintype.card P - j) : ℝ)) =
        ∑ r ∈ Finset.range (D.d + 1),
          ((GapData.Ngap P x y (r + 1) : ℝ) / ((Nat.factorial r : ℝ) * (Nat.factorial (D.d - r) : ℝ))) * (a : ℝ) ^ r := by
      rw [Finset.sum_range_succ, hNgap_n, Nat.cast_zero, zero_div, zero_mul, add_zero]
      apply Finset.sum_bij (fun j _ => j - 1)
      · intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).1; have := (Finset.mem_Icc.mp hj).2; omega)
      · intro j₁ hj₁ j₂ hj₂ h
        have h1 := (Finset.mem_Icc.mp hj₁).1; have h2 := (Finset.mem_Icc.mp hj₂).1; omega
      · intro r hr
        exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩, by omega⟩
      · intro j hj
        have h1 := (Finset.mem_Icc.mp hj).1; have h2 := (Finset.mem_Icc.mp hj).2; have := D.hdn
        have hj1 : j - 1 + 1 = j := by omega
        have hsub : D.d - (j - 1) = Fintype.card P - j := by omega
        rw [hj1, hsub, one_pow, mul_one]; ring
    rw [Nat.cast_one, hrhs_rew] at h2
    have hsub_sum : ∑ r ∈ Finset.range (D.d + 1), diffCoeff r * (a : ℝ) ^ r =
        (∑ r ∈ Finset.range (D.d + 1),
          (T_AB r / ((Nat.factorial r : ℝ) * (Nat.factorial (D.d - r) : ℝ))) * (a : ℝ) ^ r) -
        (∑ r ∈ Finset.range (D.d + 1),
          ((GapData.Ngap P x y (r + 1) : ℝ) / ((Nat.factorial r : ℝ) * (Nat.factorial (D.d - r) : ℝ))) * (a : ℝ) ^ r) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun r _ => by dsimp only [diffCoeff]; ring)
    linarith
  have h0 := poly_coeffs_zero_of_nat_pos D.d diffCoeff hvanish k hk
  dsimp only [diffCoeff] at h0
  have hdenom : (Nat.factorial k : ℝ) * (Nat.factorial (D.d - k) : ℝ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (Nat.factorial_pos k).ne') (by exact_mod_cast (Nat.factorial_pos (D.d - k)).ne')
  have hsub0 : T_AB k - (GapData.Ngap P x y (k + 1) : ℝ) = 0 := (div_eq_zero_iff.mp h0).resolve_right hdenom
  linarith

/-- **Kahn–Saks Log-Concavity Theorem (Prop 3)**:
For any finite poset `P`, incomparable elements `x, y : P`, and integer `m ≥ 2`,
`probGap P x y (m - 1) * probGap P x y (m + 1) ≤ (probGap P x y m)^2`. -/
theorem kahn_saks_log_concave_proved :
    ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (x y : P),
      IsIncomp x y → ∀ m : ℕ, 2 ≤ m →
        probGap P x y ((m - 1 : ℕ) : ℤ) * probGap P x y ((m + 1 : ℕ) : ℤ) ≤
          (probGap P x y (m : ℤ)) ^ 2 := by
  classical
  intro P _ _ _ x y hxy m hm2
  by_cases hm_big : Fintype.card P ≤ m + 1
  · have hzero : probGap P x y ((m + 1 : ℕ) : ℤ) = 0 := by
      rw [← probEvent_false P]
      apply probEvent_congr P
      intro L
      have hx := rankOf_lt_card L x; have hy := rankOf_lt_card L y
      constructor
      · intro heq; omega
      · intro h; exact h.elim
    rw [hzero, mul_zero]
    exact sq_nonneg _
  let D : GapData P x y := mkGapData hxy
  have hcf := gap_generic_chamber_feasible hxy D
  have hg_gen : IsGeneric D.G D.g := hcf.1
  have hg_feas : IsFeasibleChamber D.G D.g := hcf.2.1
  have hinC := hcf.2.2
  have hdn := D.hdn
  let k : ℕ := m - 1
  let d2 : ℕ := D.d - 2
  have hd2_eq : d2 + 2 = D.d := by dsimp only [d2]; omega
  have hdim2 : D.G.n = d2 + 2 := by rw [D.hGn, hd2_eq]
  let sVec (ε : ℝ) : Fin D.G.E → ℝ := D.A + ε • D.g
  let tVec (ε : ℝ) : Fin D.G.E → ℝ := D.B + ε • D.g
  let vFix (ε : ℝ) : Fin d2 → Fin D.G.E → ℝ := fun i => if i.val < k - 1 then sVec ε else tVec ε
  have hsVec_C (ε : ℝ) (hε : 0 < ε) : InChamber D.G D.g (sVec ε) := by
    have heq : sVec ε = fun e => D.hAB 1 0 e + ε * D.g e := by funext e; simp [sVec, GapData.hAB]
    rw [heq]; exact hinC 1 0 ε zero_le_one le_rfl hε
  have htVec_C (ε : ℝ) (hε : 0 < ε) : InChamber D.G D.g (tVec ε) := by
    have heq : tVec ε = fun e => D.hAB 0 1 e + ε * D.g e := by funext e; simp [tVec, GapData.hAB]
    rw [heq]; exact hinC 0 1 ε le_rfl zero_le_one hε
  have hineq_eps (ε : ℝ) (hε : 0 < ε) :
      chamberForm (d2 + 2) D.G hdim2 D.g (Fin.cons (sVec ε) (Fin.cons (sVec ε) (vFix ε))) *
      chamberForm (d2 + 2) D.G hdim2 D.g (Fin.cons (tVec ε) (Fin.cons (tVec ε) (vFix ε))) ≤
      (chamberForm (d2 + 2) D.G hdim2 D.g (Fin.cons (sVec ε) (Fin.cons (tVec ε) (vFix ε)))) ^ 2 := by
    have hvFix_C (i : Fin d2) : InChamber D.G D.g (vFix ε i) := by
      dsimp only [vFix]; split_ifs
      · exact hsVec_C ε hε
      · exact htVec_C ε hε
    let M := chamberMatrix d2 D.G hdim2 D.g (vFix ε)
    have hSym : M.IsSymm := chamberMatrix_isSymm D.G hdim2 hg_gen (vFix ε)
    have hHyp : IsHyperbolic M := chamberMatrix_hyperbolic D.G hdim2 hg_gen hg_feas (vFix ε) hvFix_C
    have ht_pos : 0 < dotProduct (tVec ε) (M.mulVec (tVec ε)) := by
      rw [chamberMatrix_quad]
      apply chamberForm_pos D.G hdim2 hg_gen hg_feas
      intro i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
      · exact htVec_C ε hε
      · exact htVec_C ε hε
      · exact hvFix_C
    have hrcs := hyperbolic_reverse_cs hSym hHyp (sVec ε) (tVec ε) ht_pos
    rwa [chamberMatrix_quad, chamberMatrix_quad, chamberMatrix_quad] at hrcs
  have hcont_slot (u₀ u₁ : Fin D.G.E → ℝ) :
      Tendsto (fun ε : ℝ =>
        chamberForm (d2 + 2) D.G hdim2 D.g (Fin.cons (u₀ + ε • D.g) (Fin.cons (u₁ + ε • D.g) (vFix ε))))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (chamberForm (d2 + 2) D.G hdim2 D.g
          (Fin.cons u₀ (Fin.cons u₁ (fun i : Fin d2 => if i.val < k - 1 then D.A else D.B))))) := by
    let base : Fin (d2 + 2) → Fin D.G.E → ℝ :=
      Fin.cons u₀ (Fin.cons u₁ (fun i : Fin d2 => if i.val < k - 1 then D.A else D.B))
    have harg (ε : ℝ) : Fin.cons (u₀ + ε • D.g) (Fin.cons (u₁ + ε • D.g) (vFix ε)) =
        (fun i : Fin (d2 + 2) => if i ∈ (Finset.univ : Finset (Fin (d2 + 2))) then base i + ε • D.g else base i) := by
      funext i; simp only [Finset.mem_univ, ite_true]
      refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
      · simp [base]
      · simp [base]
      · intro r; dsimp only [base, vFix, sVec, tVec]; simp only [Fin.cons_succ]; split_ifs <;> rfl
    have hpoly (ε : ℝ) : chamberForm (d2 + 2) D.G hdim2 D.g (Fin.cons (u₀ + ε • D.g) (Fin.cons (u₁ + ε • D.g) (vFix ε))) =
        ∑ S ∈ (Finset.univ : Finset (Fin (d2 + 2))).powerset,
          ε ^ S.card * chamberForm (d2 + 2) D.G hdim2 D.g (fun i => if i ∈ S then D.g else base i) := by
      rw [harg ε]
      exact multilinear_expand_t (chamberForm (d2 + 2) D.G hdim2 D.g)
        (chamberForm_add_at D.G hdim2 D.g) (chamberForm_smul_at D.G hdim2 D.g) Finset.univ base (fun _ => D.g) ε
    have hcont : Continuous (fun ε : ℝ =>
        chamberForm (d2 + 2) D.G hdim2 D.g (Fin.cons (u₀ + ε • D.g) (Fin.cons (u₁ + ε • D.g) (vFix ε)))) := by
      have hfun : (fun ε : ℝ =>
          chamberForm (d2 + 2) D.G hdim2 D.g (Fin.cons (u₀ + ε • D.g) (Fin.cons (u₁ + ε • D.g) (vFix ε)))) =
          (fun ε : ℝ => ∑ S ∈ (Finset.univ : Finset (Fin (d2 + 2))).powerset,
            ε ^ S.card * chamberForm (d2 + 2) D.G hdim2 D.g (fun i => if i ∈ S then D.g else base i)) :=
        funext hpoly
      rw [hfun]
      exact continuous_finsetSum _ (fun S _ => (continuous_pow S.card).mul continuous_const)
    have h0 : Tendsto (fun ε : ℝ =>
        chamberForm (d2 + 2) D.G hdim2 D.g (Fin.cons (u₀ + ε • D.g) (Fin.cons (u₁ + ε • D.g) (vFix ε))))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (chamberForm (d2 + 2) D.G hdim2 D.g
          (Fin.cons (u₀ + (0 : ℝ) • D.g) (Fin.cons (u₁ + (0 : ℝ) • D.g) (vFix 0))))) :=
      hcont.continuousWithinAt
    have h0_eq : Fin.cons (u₀ + (0 : ℝ) • D.g) (Fin.cons (u₁ + (0 : ℝ) • D.g) (vFix 0)) = base := by
      funext i
      refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
      · simp [base]
      · simp [base]
      · intro r; dsimp only [base, vFix, sVec, tVec]; simp only [Fin.cons_succ, zero_smul, add_zero]
    rwa [h0_eq] at h0
  have hlim_ineq :
      chamberForm (d2 + 2) D.G hdim2 D.g (Fin.cons D.A (Fin.cons D.A (fun i : Fin d2 => if i.val < k - 1 then D.A else D.B))) *
      chamberForm (d2 + 2) D.G hdim2 D.g (Fin.cons D.B (Fin.cons D.B (fun i : Fin d2 => if i.val < k - 1 then D.A else D.B))) ≤
      (chamberForm (d2 + 2) D.G hdim2 D.g (Fin.cons D.A (Fin.cons D.B (fun i : Fin d2 => if i.val < k - 1 then D.A else D.B)))) ^ 2 := by
    exact le_of_tendsto_of_tendsto ((hcont_slot D.A D.A).mul (hcont_slot D.B D.B))
      ((hcont_slot D.A D.B).pow 2)
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hineq_eps ε hε)
  have hident_AB (u₀ u₁ : Fin D.G.E → ℝ) (b0 b1 : Bool)
      (hu0 : u₀ = if b0 then D.A else D.B) (hu1 : u₁ = if b1 then D.A else D.B) :
      chamberForm (d2 + 2) D.G hdim2 D.g
        (Fin.cons u₀ (Fin.cons u₁ (fun i : Fin d2 => if i.val < k - 1 then D.A else D.B))) =
      chamberForm D.d D.G D.hGn D.g
        (fun i : Fin D.d => if i.val < (if b0 then 1 else 0) + (if b1 then 1 else 0) + (k - 1) then D.A else D.B) := by
    let r : ℕ := (if b0 then 1 else 0) + (if b1 then 1 else 0) + (k - 1)
    have hrle : r ≤ D.d := by dsimp only [r, k]; cases b0 <;> cases b1 <;> simp <;> omega
    let S : Finset (Fin (d2 + 2)) :=
      Finset.univ.filter (fun i : Fin (d2 + 2) =>
        Fin.cases (motive := fun _ => Bool) b0
          (fun j => Fin.cases (motive := fun _ => Bool) b1 (fun q => decide (q.val < k - 1)) j) i = true)
    have hScard : S.card = r := by
      let S_rest : Finset (Fin d2) := Finset.univ.filter (fun q : Fin d2 => q.val < k - 1)
      have hSr : S_rest.card = k - 1 := by
        rw [Fin.card_filter_val_lt, min_eq_right (by dsimp only [d2, k]; omega)]
      have hsum_ind : S.card = ∑ i : Fin (d2 + 2),
          if Fin.cases (motive := fun _ => Bool) b0
            (fun j => Fin.cases (motive := fun _ => Bool) b1 (fun q => decide (q.val < k - 1)) j) i = true
          then 1 else 0 := by simp [S, Finset.sum_boole]
      rw [hsum_ind, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, decide_eq_true_eq]
      have htail : (∑ q : Fin d2, if q.val < k - 1 then 1 else 0) = S_rest.card := by
        simp [S_rest, Finset.sum_boole]
      rw [htail, hSr]; dsimp only [r]; cases b0 <;> cases b1 <;> (simp; try omega)
    let Tset : Finset (Fin D.d) := Finset.univ.filter (fun i : Fin D.d => i.val < r)
    have hTcard : Tset.card = r := by rw [Fin.card_filter_val_lt, min_eq_right hrle]
    have hSc_card : Tsetᶜ.card = Sᶜ.card := by
      rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, Fintype.card_fin, hTcard, hScard, hd2_eq]
    let e1 : {i : Fin D.d // i ∈ Tset} ≃ {i : Fin (d2 + 2) // i ∈ S} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hTcard, hScard])
    let e2 : {i : Fin D.d // i ∈ Tsetᶜ} ≃ {i : Fin (d2 + 2) // i ∈ Sᶜ} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hSc_card])
    let σEquiv : Fin D.d ≃ Fin (d2 + 2) :=
      { toFun := fun i => if hi : i ∈ Tset then (e1 ⟨i, hi⟩).1 else (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1
        invFun := fun j => if hj : j ∈ S then (e1.symm ⟨j, hj⟩).1 else (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
        left_inv := fun i => by
          by_cases hi : i ∈ Tset
          · simp only [hi, dite_true, (e1 ⟨i, hi⟩).2, Subtype.eta, Equiv.symm_apply_apply]
          · have hnot : (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1 ∉ S :=
              Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr hi⟩).2
            simp only [hi, hnot, dite_false, Subtype.eta, Equiv.symm_apply_apply]
        right_inv := fun j => by
          by_cases hj : j ∈ S
          · simp only [hj, dite_true, (e1.symm ⟨j, hj⟩).2, Subtype.eta, Equiv.apply_symm_apply]
          · have hnot : (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ Tset :=
              Finset.mem_compl.mp (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).2
            simp only [hj, hnot, dite_false, Subtype.eta, Equiv.apply_symm_apply] }
    let castFin : Fin (d2 + 2) ≃ Fin D.d := finCongr hd2_eq
    let σ : Equiv.Perm (Fin (d2 + 2)) := castFin.trans σEquiv
    have hcast_form : ∀ (vs : Fin (d2 + 2) → Fin D.G.E → ℝ),
        chamberForm (d2 + 2) D.G hdim2 D.g vs = chamberForm D.d D.G D.hGn D.g (vs ∘ castFin.symm) := by
      intro vs
      have hcast_eq : ∀ {a b : ℕ} (hab : a = b) (ha : D.G.n = a) (hb : D.G.n = b) (f : Fin a → Fin D.G.E → ℝ),
          chamberForm a D.G ha D.g f = chamberForm b D.G hb D.g (f ∘ (finCongr hab).symm) := by
        rintro a _ rfl ha hb f; rfl
      exact hcast_eq hd2_eq hdim2 D.hGn vs
    have hvec_eq : (Fin.cons (α := fun _ => Fin D.G.E → ℝ) u₀
        (Fin.cons u₁ (fun i : Fin d2 => if i.val < k - 1 then D.A else D.B))) ∘ σ =
        (fun i : Fin D.d => if i.val < r then D.A else D.B) ∘ castFin := by
      funext i
      simp only [Function.comp_apply, σ, Equiv.trans_apply]
      let j : Fin D.d := castFin i
      have hval_S (idx : Fin (d2 + 2)) :
          Fin.cons (α := fun _ => Fin D.G.E → ℝ) u₀
            (Fin.cons u₁ (fun q : Fin d2 => if q.val < k - 1 then D.A else D.B)) idx =
          if idx ∈ S then D.A else D.B := by
        refine Fin.cases ?_ (fun j' => Fin.cases ?_ ?_ j') idx
        · simp [S, hu0]
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.cons_succ, Fin.cons_zero, Fin.cases_succ, Fin.cases_zero, hu1]
        · intro q; simp [S]
      rw [hval_S]
      by_cases hj : j.val < r
      · have hjT : j ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hmem : σEquiv j ∈ S := by
          simp only [σEquiv, Equiv.coe_fn_mk, hjT, dite_true]; exact (e1 ⟨j, hjT⟩).2
        simp [j, hj, hmem]
      · have hjT : j ∉ Tset := fun h => hj (Finset.mem_filter.mp h).2
        have hmem : σEquiv j ∉ S := by
          simp only [σEquiv, Equiv.coe_fn_mk, hjT, dite_false]
          exact Finset.mem_compl.mp (e2 ⟨j, Finset.mem_compl.mpr hjT⟩).2
        simp [j, hj, hmem]
    rw [← chamberForm_symm D.G hdim2 hg_gen _ σ, hvec_eq, hcast_form]
    have hcomp : ((fun i : Fin D.d => if i.val < r then D.A else D.B) ∘ castFin) ∘ castFin.symm =
        (fun i : Fin D.d => if i.val < r then D.A else D.B) := by
      funext i; simp
    rw [hcomp]
  have hAA : chamberForm (d2 + 2) D.G hdim2 D.g
      (Fin.cons D.A (Fin.cons D.A (fun i : Fin d2 => if i.val < k - 1 then D.A else D.B))) =
      (GapData.Ngap P x y (m + 1) : ℝ) := by
    rw [hident_AB D.A D.A true true (by simp) (by simp)]
    have hidx : (if true then 1 else 0) + (if true then 1 else 0) + (k - 1) = m := by simp [k]; omega
    rw [hidx, gap_T_AB_eq hxy D m (by omega)]
  have hBB : chamberForm (d2 + 2) D.G hdim2 D.g
      (Fin.cons D.B (Fin.cons D.B (fun i : Fin d2 => if i.val < k - 1 then D.A else D.B))) =
      (GapData.Ngap P x y (m - 1) : ℝ) := by
    rw [hident_AB D.B D.B false false (by simp) (by simp)]
    have hidx : (if false then 1 else 0) + (if false then 1 else 0) + (k - 1) = m - 2 := by simp [k]; omega
    rw [hidx, gap_T_AB_eq hxy D (m - 2) (by omega)]
    have hm1 : m - 2 + 1 = m - 1 := by omega
    rw [hm1]
  have hAB_mid : chamberForm (d2 + 2) D.G hdim2 D.g
      (Fin.cons D.A (Fin.cons D.B (fun i : Fin d2 => if i.val < k - 1 then D.A else D.B))) =
      (GapData.Ngap P x y m : ℝ) := by
    rw [hident_AB D.A D.B true false (by simp) (by simp)]
    have hidx : (if true then 1 else 0) + (if false then 1 else 0) + (k - 1) = m - 1 := by simp [k]; omega
    rw [hidx, gap_T_AB_eq hxy D (m - 1) (by omega)]
    have hm0 : m - 1 + 1 = m := by omega
    rw [hm0]
  rw [hAA, hBB, hAB_mid] at hlim_ineq
  have hprob_eq (j : ℕ) : probGap P x y (j : ℤ) = (GapData.Ngap P x y j : ℝ) / (extCount P : ℝ) := by
    unfold probGap probEvent GapData.Ngap
    congr 1; congr 1; congr 1
    ext L
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hprob_eq (m - 1), hprob_eq (m + 1), hprob_eq m]
  rw [div_mul_div_comm, div_pow, ← sq]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

end KahnSaksLogConcave

end PosetBalance
