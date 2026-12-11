module
public import PosetBalance.SpecGate
public import PosetBalance.PosetBasics
public import PosetBalance.FKG

@[expose] public section

namespace PosetBalance

open scoped BigOperators
open Finset

section IdealLastMono

/-! ### Part 1: Monotone grid maps `A → Fin (N + 1)` and Birkhoff FKG -/

private lemma sigma_subtype_ext {α β : Type} {P : α → β → Prop}
    {x y : Σ a : α, {b : β // P a b}} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨a, b, hb⟩
  rcases y with ⟨a', b', hb'⟩
  dsimp at h1 h2
  subst h1
  subst h2
  rfl

private lemma sigma_prod_subtype_ext {α β γ : Type} {P : α → β → Prop} {Q : α → γ → Prop}
    {x y : Σ a : α, {b : β // P a b} × {c : γ // Q a c}}
    (h1 : x.1 = y.1) (h2 : x.2.1.1 = y.2.1.1) (h3 : x.2.2.1 = y.2.2.1) : x = y := by
  rcases x with ⟨a, ⟨b, hb⟩, ⟨c, hc⟩⟩
  rcases y with ⟨a', ⟨b', hb'⟩, ⟨c', hc'⟩⟩
  dsimp at h1 h2 h3
  subst h1
  subst h2
  subst h3
  rfl

private abbrev MonMaps (A : Type) [PartialOrder A] (N : ℕ) :=
  {f : A → Fin (N + 1) // Monotone f}

private noncomputable def monCount (A : Type) [PartialOrder A] [Fintype A] [DecidableEq A]
    (N : ℕ) : ℕ := by
  classical
  exact Fintype.card (MonMaps A N)

private def IsValidGrid {J : Type} [PartialOrder J] {N : ℕ}
    (S : Finset (J × Fin N)) : Prop :=
  (∀ z : J, ∀ k k' : Fin N, k' ≤ k → (z, k) ∈ S → (z, k') ∈ S) ∧
  (∀ z z' : J, ∀ k : Fin N, z ≤ z' → (z, k) ∈ S → (z', k) ∈ S)

private theorem isValidGrid_union_inter {J : Type} [PartialOrder J] [DecidableEq J] {N : ℕ}
    {S₁ S₂ : Finset (J × Fin N)} (h₁ : IsValidGrid S₁) (h₂ : IsValidGrid S₂) :
    IsValidGrid (S₁ ∪ S₂) ∧ IsValidGrid (S₁ ∩ S₂) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro z k k' hkk hmem
    rcases mem_union.mp hmem with h | h
    · exact mem_union_left _ (h₁.1 z k k' hkk h)
    · exact mem_union_right _ (h₂.1 z k k' hkk h)
  · intro z z' k hzz hmem
    rcases mem_union.mp hmem with h | h
    · exact mem_union_left _ (h₁.2 z z' k hzz h)
    · exact mem_union_right _ (h₂.2 z z' k hzz h)
  · intro z k k' hkk hmem
    rcases mem_inter.mp hmem with ⟨ha, hb⟩
    exact mem_inter.mpr ⟨h₁.1 z k k' hkk ha, h₂.1 z k k' hkk hb⟩
  · intro z z' k hzz hmem
    rcases mem_inter.mp hmem with ⟨ha, hb⟩
    exact mem_inter.mpr ⟨h₁.2 z z' k hzz ha, h₂.2 z z' k hzz hb⟩

private lemma card_filter_lt_of_downward {N : ℕ} (T : Finset (Fin N))
    (hdown : ∀ k k' : Fin N, k' ≤ k → k ∈ T → k' ∈ T) (k : Fin N) :
    k ∈ T ↔ k.val < T.card := by
  constructor
  · intro hk
    have hsub : univ.filter (fun j : Fin N => j.val ≤ k.val) ⊆ T := by
      intro j hj
      exact hdown k j (mem_filter.mp hj).2 hk
    have hle := Finset.card_le_card hsub
    have hcard : (univ.filter (fun j : Fin N => j.val ≤ k.val)).card = k.val + 1 := by
      have h1 : univ.filter (fun j : Fin N => j.val ≤ k.val) =
          univ.filter (fun j : Fin N => j.val < k.val + 1) := by
        ext j; simp
      rw [h1, Fin.card_filter_val_lt, min_eq_right (Nat.succ_le_of_lt k.isLt)]
    omega
  · intro hlt
    by_contra hnotin
    have hsub : T ⊆ univ.filter (fun j : Fin N => j.val < k.val) := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and]
      by_contra hge
      exact hnotin (hdown j k (Nat.le_of_not_lt hge) hj)
    have hle := Finset.card_le_card hsub
    have hcard : (univ.filter (fun j : Fin N => j.val < k.val)).card = k.val := by
      rw [Fin.card_filter_val_lt, min_eq_right k.isLt.le]
    omega

private noncomputable def birkhoffEquiv (J : Type) [PartialOrder J] [Fintype J] [DecidableEq J]
    (N : ℕ) : MonMaps J N ≃ {S : Finset (J × Fin N) // IsValidGrid S} := by
  classical
  refine
    { toFun := fun f =>
        ⟨univ.filter (fun p : J × Fin N => p.2.val < (f.1 p.1).val), ?_, ?_⟩
      invFun := fun S =>
        ⟨fun z => ⟨(univ.filter (fun k : Fin N => (z, k) ∈ S.1)).card, by
          have h := Finset.card_le_univ (univ.filter (fun k : Fin N => (z, k) ∈ S.1))
          rw [Fintype.card_fin] at h
          omega⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro z k k' hkk hmem
    simp only [mem_filter, mem_univ, true_and] at hmem ⊢
    exact lt_of_le_of_lt hkk hmem
  · intro z z' k hzz hmem
    simp only [mem_filter, mem_univ, true_and] at hmem ⊢
    exact lt_of_lt_of_le hmem (f.2 hzz)
  · intro z z' hzz
    change (univ.filter (fun k : Fin N => (z, k) ∈ S.1)).card ≤
      (univ.filter (fun k : Fin N => (z', k) ∈ S.1)).card
    exact Finset.card_le_card (fun k hk => by
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact S.2.2 z z' k hzz hk)
  · intro f
    apply Subtype.ext
    funext z
    apply Fin.ext
    dsimp only
    have hfilt : (univ.filter (fun k : Fin N =>
        (z, k) ∈ univ.filter (fun p : J × Fin N => p.2.val < (f.1 p.1).val))) =
        univ.filter (fun k : Fin N => k.val < (f.1 z).val) := by
      ext k; simp
    rw [hfilt, Fin.card_filter_val_lt]
    have hlt := (f.1 z).isLt
    omega
  · intro S
    apply Subtype.ext
    ext ⟨z, k⟩
    simp only [mem_filter, mem_univ, true_and]
    let Tz := univ.filter (fun j : Fin N => (z, j) ∈ S.1)
    have hdown : ∀ j j' : Fin N, j' ≤ j → j ∈ Tz → j' ∈ Tz := by
      intro j j' hjj hj
      simp only [Tz, mem_filter, mem_univ, true_and] at hj ⊢
      exact S.2.1 z j j' hjj hj
    have hiff := card_filter_lt_of_downward Tz hdown k
    simpa only [Tz, mem_filter, mem_univ, true_and] using hiff.symm

/-! ### Part 2: One-step maximal-element FKG inequality on `MonMaps` -/

private theorem monCount_one_step_fkg {Q : Type} [PartialOrder Q] [Fintype Q] [DecidableEq Q]
    (t u : Q) (htu : t ≠ u)
    (htmax : ∀ z : Q, ¬ t < z) (humax : ∀ z : Q, ¬ u < z) (N : ℕ) :
    (monCount {z : Q // z ≠ u} N : ℝ) * (monCount {z : Q // z ≠ t} N : ℝ) ≤
      (monCount {z : Q // z ≠ t ∧ z ≠ u} N : ℝ) * (monCount Q N : ℝ) := by
  classical
  let J := {z : Q // z ≠ t ∧ z ≠ u}
  let Jt := {z : Q // z ≠ u}
  let Ju := {z : Q // z ≠ t}
  let Valid : Finset (Finset (J × Fin N)) := univ.filter (fun S => IsValidGrid S)
  have hValid_closed : ∀ S₁ ∈ Valid, ∀ S₂ ∈ Valid, S₁ ∪ S₂ ∈ Valid ∧ S₁ ∩ S₂ ∈ Valid := by
    intro S₁ h₁ S₂ h₂
    have h := isValidGrid_union_inter (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
    exact ⟨mem_filter.mpr ⟨mem_univ _, h.1⟩, mem_filter.mpr ⟨mem_univ _, h.2⟩⟩
  let w : Finset (J × Fin N) → ℝ := fun S => if S ∈ Valid then 1 else 0
  have hw_res := finset_fkg_restrict Valid hValid_closed (fun _ => (1 : ℝ))
    (fun _ => zero_le_one) (fun _ _ => by norm_num)
  let gv (v : Q) (S : Finset (J × Fin N)) : ℝ :=
    (N + 1 : ℝ) - ((univ.filter (fun k : Fin N => ∃ z : J, z.1 < v ∧ (z, k) ∈ S)).card : ℝ)
  have hgv_anti (v : Q) : ∀ S₁ S₂, S₁ ⊆ S₂ → gv v S₂ ≤ gv v S₁ := by
    intro S₁ S₂ hsub
    unfold gv
    have hcard : (univ.filter (fun k : Fin N => ∃ z : J, z.1 < v ∧ (z, k) ∈ S₁)).card ≤
        (univ.filter (fun k : Fin N => ∃ z : J, z.1 < v ∧ (z, k) ∈ S₂)).card :=
      Finset.card_le_card (fun k hk => by
        simp only [mem_filter, mem_univ, true_and] at hk ⊢
        rcases hk with ⟨z, hz, hmem⟩
        exact ⟨z, hz, hsub hmem⟩)
    linarith [show ((univ.filter (fun k : Fin N => ∃ z : J, z.1 < v ∧ (z, k) ∈ S₁)).card : ℝ) ≤
      ((univ.filter (fun k : Fin N => ∃ z : J, z.1 < v ∧ (z, k) ∈ S₂)).card : ℝ) by
        exact_mod_cast hcard]
  have hfkg := finset_fkg (J × Fin N) w hw_res.1 hw_res.2
    (fun S => -gv t S) (fun S => -gv u S)
    (fun S₁ S₂ hsub => neg_le_neg (hgv_anti t S₁ S₂ hsub))
    (fun S₁ S₂ hsub => neg_le_neg (hgv_anti u S₁ S₂ hsub))
  have hfkg' :
      (∑ S : Finset (J × Fin N), w S * gv t S) * (∑ S : Finset (J × Fin N), w S * gv u S) ≤
        (∑ S : Finset (J × Fin N), w S) * (∑ S : Finset (J × Fin N), w S * gv t S * gv u S) := by
    have h1 : (∑ S, w S * -gv t S) = -(∑ S, w S * gv t S) := by
      simp [mul_neg, Finset.sum_neg_distrib]
    have h2 : (∑ S, w S * -gv u S) = -(∑ S, w S * gv u S) := by
      simp [mul_neg, Finset.sum_neg_distrib]
    have h3 : (∑ S, w S * -gv t S * -gv u S) = ∑ S, w S * gv t S * gv u S := by
      refine Finset.sum_congr rfl (fun S _ => by ring)
    rw [h1, h2, h3] at hfkg
    linarith
  let Fib (v : Q) (f : MonMaps J N) : Finset (Fin (N + 1)) :=
    univ.filter (fun c : Fin (N + 1) => ∀ z : J, z.1 < v → f.1 z ≤ c)
  have hfiber_card (v : Q) (f : MonMaps J N) :
      ((Fib v f).card : ℝ) = gv v (birkhoffEquiv J N f).1 := by
    let T := univ.filter (fun k : Fin N => ∃ z : J, z.1 < v ∧ (z, k) ∈ (birkhoffEquiv J N f).1)
    have hT_down : ∀ k k' : Fin N, k' ≤ k → k ∈ T → k' ∈ T := by
      intro k k' hkk hk
      simp only [T, mem_filter, mem_univ, true_and] at hk ⊢
      rcases hk with ⟨z, hz, hmem⟩
      exact ⟨z, hz, (birkhoffEquiv J N f).2.1 z k k' hkk hmem⟩
    have hT_mem (k : Fin N) : k ∈ T ↔ ∃ z : J, z.1 < v ∧ k.val < (f.1 z).val := by
      simp only [T, birkhoffEquiv, Equiv.coe_fn_mk, mem_filter, mem_univ, true_and]
    have hT_le_N : T.card ≤ N := by
      have h := Finset.card_le_univ T
      simpa using h
    have hfilter_eq : Fib v f = univ.filter (fun c : Fin (N + 1) => T.card ≤ c.val) := by
      ext c
      simp only [Fib, mem_filter, mem_univ, true_and]
      constructor
      · intro hc
        by_contra hlt
        have hlt' : c.val < T.card := Nat.lt_of_not_le hlt
        let k : Fin N := ⟨c.val, lt_of_lt_of_le hlt' hT_le_N⟩
        have hk : k ∈ T := (card_filter_lt_of_downward T hT_down k).mpr hlt'
        rcases (hT_mem k).mp hk with ⟨z, hzv, hkz⟩
        have hle : (f.1 z).val ≤ c.val := hc z hzv
        exact Nat.not_lt_of_ge hle hkz
      · intro hle z hzv
        by_contra hnot
        have hlt : c.val < (f.1 z).val := Nat.lt_of_not_le hnot
        let k : Fin N := ⟨c.val, by have := (f.1 z).isLt; omega⟩
        have hk : k ∈ T := (hT_mem k).mpr ⟨z, hzv, hlt⟩
        have hltT := (card_filter_lt_of_downward T hT_down k).mp hk
        exact Nat.not_lt_of_ge hle hltT
    rw [hfilter_eq]
    have hcard_ge :
        (univ.filter (fun c : Fin (N + 1) => T.card ≤ c.val)).card +
        (univ.filter (fun c : Fin (N + 1) => c.val < T.card)).card = N + 1 := by
      have hdisj : Disjoint
          (univ.filter (fun c : Fin (N + 1) => T.card ≤ c.val))
          (univ.filter (fun c : Fin (N + 1) => c.val < T.card)) := by
        rw [Finset.disjoint_left]
        intro c h1 h2
        have a := (mem_filter.mp h1).2
        have b := (mem_filter.mp h2).2
        omega
      have hunion :
          univ.filter (fun c : Fin (N + 1) => T.card ≤ c.val) ∪
          univ.filter (fun c : Fin (N + 1) => c.val < T.card) = univ := by
        ext c
        simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
        omega
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hcard_lt : (univ.filter (fun c : Fin (N + 1) => c.val < T.card)).card = T.card := by
      rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
    have hnat : (univ.filter (fun c : Fin (N + 1) => T.card ≤ c.val)).card + T.card = N + 1 := by
      omega
    have hreal : ((univ.filter (fun c : Fin (N + 1) => T.card ≤ c.val)).card : ℝ) +
        (T.card : ℝ) = (N + 1 : ℝ) := by exact_mod_cast hnat
    unfold gv
    linarith
  have hsum_convert (F : Finset (J × Fin N) → ℝ) :
      (∑ S : Finset (J × Fin N), w S * F S) = ∑ f : MonMaps J N, F (birkhoffEquiv J N f).1 := by
    have h1 : (∑ S : Finset (J × Fin N), w S * F S) = ∑ S ∈ Valid, F S := by
      calc
        ∑ S : Finset (J × Fin N), w S * F S
            = ∑ S : Finset (J × Fin N), if S ∈ Valid then F S else 0 :=
          Finset.sum_congr rfl (fun S _ => by by_cases hS : S ∈ Valid <;> simp [w, hS])
        _ = ∑ S ∈ univ.filter (· ∈ Valid), F S := (Finset.sum_filter _ _).symm
        _ = ∑ S ∈ Valid, F S := by
          congr 1; ext S; simp
    rw [h1]
    have h2 : (∑ S ∈ Valid, F S) = ∑ S : {S : Finset (J × Fin N) // IsValidGrid S}, F S.1 := by
      rw [← Finset.sum_coe_sort Valid F]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun S => by simp [Valid])) _ _ (fun _ => rfl)
    rw [h2]
    exact (Fintype.sum_equiv (birkhoffEquiv J N) _ _ (fun _ => rfl)).symm
  -- Sum 1: `monCount J N`
  have hsum_J : (∑ S : Finset (J × Fin N), w S) = (monCount J N : ℝ) := by
    have h := hsum_convert (fun _ => (1 : ℝ))
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    simpa [monCount] using h
  -- Sum 2: `monCount Jt N`
  have hsum_Jt : (∑ S : Finset (J × Fin N), w S * gv t S) = (monCount Jt N : ℝ) := by
    rw [hsum_convert]
    have hcard_eq : monCount Jt N = ∑ f : MonMaps J N, (Fib t f).card := by
      unfold monCount
      have heq : MonMaps Jt N ≃ Σ f : MonMaps J N, {c : Fin (N + 1) // c ∈ Fib t f} :=
        { toFun := fun g =>
            ⟨⟨fun z => g.1 ⟨z.1, z.2.2⟩, fun a b hab => g.2 hab⟩,
              ⟨g.1 ⟨t, htu⟩, mem_filter.mpr ⟨mem_univ _, fun z hzt => g.2 hzt.le⟩⟩⟩
          invFun := fun ⟨f, c⟩ =>
            ⟨fun z => if h : z.1 = t then c.1 else f.1 ⟨z.1, h, z.2⟩, by
              intro a b hab
              by_cases ha : a.1 = t
              · by_cases hb : b.1 = t
                · simp [ha, hb]
                · exfalso
                  have hlt : t < b.1 := lt_of_le_of_ne (ha ▸ hab) (Ne.symm hb)
                  exact htmax b.1 hlt
              · by_cases hb : b.1 = t
                · simp only [ha, hb, dite_true, dite_false]
                  have hlt : a.1 < t := lt_of_le_of_ne (hb ▸ hab) ha
                  exact (mem_filter.mp c.2).2 ⟨a.1, ha, a.2⟩ hlt
                · simp only [ha, hb, dite_false]
                  exact f.2 hab⟩
          left_inv := fun g => by
            apply Subtype.ext; funext z
            by_cases hz : z.1 = t
            · have hzeq : z = ⟨t, htu⟩ := Subtype.ext hz
              simp only [hz, dite_true]
              rw [hzeq]
            · simp [hz]
          right_inv := fun ⟨f, c⟩ => by
            apply sigma_subtype_ext
            · apply Subtype.ext; funext z
              simp [z.2.1]
            · simp }
      rw [Fintype.card_congr heq, Fintype.card_sigma]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      exact Fintype.card_coe (Fib t f)
    rw [hcard_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun f _ => (hfiber_card t f).symm)
  -- Sum 3: `monCount Ju N`
  have hsum_Ju : (∑ S : Finset (J × Fin N), w S * gv u S) = (monCount Ju N : ℝ) := by
    rw [hsum_convert]
    have hcard_eq : monCount Ju N = ∑ f : MonMaps J N, (Fib u f).card := by
      unfold monCount
      have heq : MonMaps Ju N ≃ Σ f : MonMaps J N, {c : Fin (N + 1) // c ∈ Fib u f} :=
        { toFun := fun g =>
            ⟨⟨fun z => g.1 ⟨z.1, z.2.1⟩, fun a b hab => g.2 hab⟩,
              ⟨g.1 ⟨u, htu.symm⟩, mem_filter.mpr ⟨mem_univ _, fun z hzu => g.2 hzu.le⟩⟩⟩
          invFun := fun ⟨f, c⟩ =>
            ⟨fun z => if h : z.1 = u then c.1 else f.1 ⟨z.1, z.2, h⟩, by
              intro a b hab
              by_cases ha : a.1 = u
              · by_cases hb : b.1 = u
                · simp [ha, hb]
                · exfalso
                  have hlt : u < b.1 := lt_of_le_of_ne (ha ▸ hab) (Ne.symm hb)
                  exact humax b.1 hlt
              · by_cases hb : b.1 = u
                · simp only [ha, hb, dite_true, dite_false]
                  have hlt : a.1 < u := lt_of_le_of_ne (hb ▸ hab) ha
                  exact (mem_filter.mp c.2).2 ⟨a.1, a.2, ha⟩ hlt
                · simp only [ha, hb, dite_false]
                  exact f.2 hab⟩
          left_inv := fun g => by
            apply Subtype.ext; funext z
            by_cases hz : z.1 = u
            · have hzeq : z = ⟨u, htu.symm⟩ := Subtype.ext hz
              simp only [hz, dite_true]
              rw [hzeq]
            · simp [hz]
          right_inv := fun ⟨f, c⟩ => by
            apply sigma_subtype_ext
            · apply Subtype.ext; funext z
              simp [z.2.2]
            · simp }
      rw [Fintype.card_congr heq, Fintype.card_sigma]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      exact Fintype.card_coe (Fib u f)
    rw [hcard_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun f _ => (hfiber_card u f).symm)
  -- Sum 4: `monCount Q N`
  have hsum_Q : (∑ S : Finset (J × Fin N), w S * gv t S * gv u S) = (monCount Q N : ℝ) := by
    have hmul : (∑ S : Finset (J × Fin N), w S * gv t S * gv u S) =
        ∑ S : Finset (J × Fin N), w S * (gv t S * gv u S) :=
      Finset.sum_congr rfl (fun S _ => by ring)
    rw [hmul, hsum_convert]
    have hcard_eq : monCount Q N = ∑ f : MonMaps J N, (Fib t f).card * (Fib u f).card := by
      unfold monCount
      have heq : MonMaps Q N ≃
          Σ f : MonMaps J N, {c : Fin (N + 1) // c ∈ Fib t f} × {d : Fin (N + 1) // d ∈ Fib u f} :=
        { toFun := fun g =>
            ⟨⟨fun z => g.1 z.1, fun a b hab => g.2 hab⟩,
              (⟨g.1 t, mem_filter.mpr ⟨mem_univ _, fun z hzt => g.2 hzt.le⟩⟩,
               ⟨g.1 u, mem_filter.mpr ⟨mem_univ _, fun z hzu => g.2 hzu.le⟩⟩)⟩
          invFun := fun ⟨f, c, d⟩ =>
            ⟨fun z => if ht : z = t then c.1 else if hu : z = u then d.1 else f.1 ⟨z, ht, hu⟩, by
              intro a b hab
              by_cases hat : a = t
              · subst hat
                rcases eq_or_lt_of_le hab with rfl | hlt
                · simp
                · exact (htmax b hlt).elim
              · by_cases hau : a = u
                · subst hau
                  rcases eq_or_lt_of_le hab with rfl | hlt
                  · simp
                  · exact (humax b hlt).elim
                · by_cases hbt : b = t
                  · subst hbt
                    simp only [hat, hau, dite_true, dite_false]
                    exact (mem_filter.mp c.2).2 ⟨a, hat, hau⟩ (lt_of_le_of_ne hab hat)
                  · by_cases hbu : b = u
                    · subst hbu
                      simp only [hat, hau, hbt, dite_true, dite_false]
                      exact (mem_filter.mp d.2).2 ⟨a, hat, hau⟩ (lt_of_le_of_ne hab hau)
                    · simp only [hat, hau, hbt, hbu, dite_false]
                      exact f.2 hab⟩
          left_inv := fun g => by
            apply Subtype.ext; funext z
            by_cases ht : z = t
            · subst ht; simp
            · by_cases hu : z = u
              · subst hu; simp [ht]
              · simp [ht, hu]
          right_inv := fun ⟨f, c, d⟩ => by
            apply sigma_prod_subtype_ext
            · apply Subtype.ext; funext z
              simp [z.2.1, z.2.2]
            · simp
            · simp [htu.symm] }
      rw [Fintype.card_congr heq, Fintype.card_sigma]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    rw [hcard_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [Nat.cast_mul, hfiber_card t f, hfiber_card u f]
  rw [hsum_Jt, hsum_Ju, hsum_J, hsum_Q] at hfkg'
  exact hfkg'

/-! ### Part 3: Two-sided polynomial sandwich for `monCount A N` -/

private theorem monCount_lower (A : Type) [PartialOrder A] [Fintype A] [DecidableEq A] (N : ℕ) :
    extCount A * Nat.choose (N + 1) (Fintype.card A) ≤ monCount A N := by
  classical
  let q := Fintype.card A
  let Subsets := (univ : Finset (Fin (N + 1))).powersetCard q
  have hSub_card : Fintype.card {T : Finset (Fin (N + 1)) // T ∈ Subsets} =
      Nat.choose (N + 1) q := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let φ : LinearExt A × {T : Finset (Fin (N + 1)) // T ∈ Subsets} → MonMaps A N :=
    fun ⟨L, T⟩ =>
      let hT : T.1.card = q := (Finset.mem_powersetCard.mp T.2).2
      let emb : Fin q ↪o Fin (N + 1) := T.1.orderEmbOfFin hT
      ⟨fun a => emb (L.toEquiv.symm a), fun a b hab => emb.monotone (L.mono a b hab)⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨L₁, T₁⟩ ⟨L₂, T₂⟩ h
    have hfun : ∀ a : A, (φ (L₁, T₁)).1 a = (φ (L₂, T₂)).1 a :=
      fun a => congrFun (congrArg Subtype.val h) a
    have hT₁ : T₁.1.card = q := (Finset.mem_powersetCard.mp T₁.2).2
    have hT₂ : T₂.1.card = q := (Finset.mem_powersetCard.mp T₂.2).2
    have hL : L₁ = L₂ := by
      apply LinearExt.ext_before
      intro a b
      have h1 : rankOf L₁ a < rankOf L₁ b ↔ (φ (L₁, T₁)).1 a < (φ (L₁, T₁)).1 b := by
        change (L₁.toEquiv.symm a) < (L₁.toEquiv.symm b) ↔
          (T₁.1.orderEmbOfFin hT₁) (L₁.toEquiv.symm a) <
          (T₁.1.orderEmbOfFin hT₁) (L₁.toEquiv.symm b)
        exact (T₁.1.orderEmbOfFin hT₁).lt_iff_lt.symm
      have h2 : rankOf L₂ a < rankOf L₂ b ↔ (φ (L₂, T₂)).1 a < (φ (L₂, T₂)).1 b := by
        change (L₂.toEquiv.symm a) < (L₂.toEquiv.symm b) ↔
          (T₂.1.orderEmbOfFin hT₂) (L₂.toEquiv.symm a) <
          (T₂.1.orderEmbOfFin hT₂) (L₂.toEquiv.symm b)
        exact (T₂.1.orderEmbOfFin hT₂).lt_iff_lt.symm
      rw [h1, h2, hfun a, hfun b]
    have hT_eq : T₁.1 = T₂.1 := by
      have himg (L : LinearExt A) (T : {T : Finset (Fin (N + 1)) // T ∈ Subsets}) :
          Finset.image (φ (L, T)).1 univ = T.1 := by
        have hT : T.1.card = q := (Finset.mem_powersetCard.mp T.2).2
        ext c
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩
          exact Finset.orderEmbOfFin_mem T.1 hT (L.toEquiv.symm a)
        · intro hc
          have hmem : c ∈ Set.range (T.1.orderEmbOfFin hT) := by
            rw [Finset.range_orderEmbOfFin]
            exact hc
          rcases hmem with ⟨i, rfl⟩
          exact ⟨L.toEquiv i, by simp [φ]⟩
      rw [← himg L₁ T₁, ← himg L₂ T₂]
      congr 1
      funext a
      exact hfun a
    exact Prod.ext hL (Subtype.ext hT_eq)
  have hcard := Fintype.card_le_of_injective φ hφ_inj
  rw [Fintype.card_prod, hSub_card] at hcard
  exact hcard

private theorem monCount_upper (A : Type) [PartialOrder A] [Fintype A] [DecidableEq A] (N : ℕ) :
    monCount A N ≤ extCount A * Nat.choose (N + Fintype.card A) (Fintype.card A) := by
  classical
  let q := Fintype.card A
  obtain ⟨L₀⟩ := nonempty_linearExt A
  let Subsets := (univ : Finset (Fin (N + q))).powersetCard q
  have hSub_card : Fintype.card {T : Finset (Fin (N + q)) // T ∈ Subsets} =
      Nat.choose (N + q) q := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let tieKey (f : MonMaps A N) (a : A) : ℕ := (f.1 a).val * q + rankOf L₀ a
  have hkey_inj (f : MonMaps A N) : Function.Injective (tieKey f) := by
    intro a b hab
    have ha := rankOf_lt_card L₀ a
    have hb := rankOf_lt_card L₀ b
    have hrem : rankOf L₀ a = rankOf L₀ b := by
      have hmod := congrArg (· % q) hab
      dsimp [tieKey] at hmod
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
      exact hmod
    exact rankOf_injective L₀ hrem
  have hkey_smono (f : MonMaps A N) : StrictMono (tieKey f) := by
    intro a b hab
    have hle : (f.1 a).val ≤ (f.1 b).val := f.2 hab.le
    have hlt : rankOf L₀ a < rankOf L₀ b := rankOf_strictMono L₀ hab
    have hmul : (f.1 a).val * q ≤ (f.1 b).val * q := Nat.mul_le_mul_right q hle
    dsimp [tieKey]
    omega
  let linOf (f : MonMaps A N) : LinearExt A :=
    LinearExt.ofKey (tieKey f) (hkey_inj f) (hkey_smono f)
  have hlin_mono (f : MonMaps A N) {i j : Fin q} (hij : i ≤ j) :
      (f.1 ((linOf f).toEquiv i)).val ≤ (f.1 ((linOf f).toEquiv j)).val := by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hrb : rankOf (linOf f) ((linOf f).toEquiv i) <
          rankOf (linOf f) ((linOf f).toEquiv j) := by
        change ((linOf f).toEquiv.symm ((linOf f).toEquiv i)).val <
          ((linOf f).toEquiv.symm ((linOf f).toEquiv j)).val
        simpa using hlt
      have hk := (LinearExt.ofKey_before (tieKey f) (hkey_inj f) (hkey_smono f)
        ((linOf f).toEquiv i) ((linOf f).toEquiv j)).mp hrb
      have hlt_a := rankOf_lt_card L₀ ((linOf f).toEquiv i)
      have hlt_b := rankOf_lt_card L₀ ((linOf f).toEquiv j)
      by_contra hgt
      have hgt' : (f.1 ((linOf f).toEquiv j)).val + 1 ≤ (f.1 ((linOf f).toEquiv i)).val := by omega
      have hmul : ((f.1 ((linOf f).toEquiv j)).val + 1) * q ≤
          (f.1 ((linOf f).toEquiv i)).val * q := Nat.mul_le_mul_right q hgt'
      dsimp [tieKey] at hk
      rw [Nat.add_mul, one_mul] at hmul
      omega
  let shiftFn (f : MonMaps A N) (i : Fin q) : Fin (N + q) :=
    ⟨(f.1 ((linOf f).toEquiv i)).val + i.val, by
      have h1 := (f.1 ((linOf f).toEquiv i)).isLt
      have h2 := i.isLt
      omega⟩
  have hshift_smono (f : MonMaps A N) : StrictMono (shiftFn f) := by
    intro i j hij
    change (f.1 ((linOf f).toEquiv i)).val + i.val < (f.1 ((linOf f).toEquiv j)).val + j.val
    have hm := hlin_mono f hij.le
    have hval : i.val < j.val := hij
    omega
  let ψ : MonMaps A N → LinearExt A × {T : Finset (Fin (N + q)) // T ∈ Subsets} :=
    fun f =>
      let T : Finset (Fin (N + q)) := Finset.image (shiftFn f) univ
      have hT : T ∈ Subsets := by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_image_of_injective _ (hshift_smono f).injective, Finset.card_univ,
          Fintype.card_fin]
      (linOf f, ⟨T, hT⟩)
  have hψ_inj : Function.Injective ψ := by
    intro f₁ f₂ h
    have hL : linOf f₁ = linOf f₂ := congrArg Prod.fst h
    have hT : Finset.image (shiftFn f₁) univ = Finset.image (shiftFn f₂) univ :=
      congrArg (fun p => p.2.1) h
    have hcard₁ : (Finset.image (shiftFn f₁) univ).card = q := by
      rw [Finset.card_image_of_injective _ (hshift_smono f₁).injective, Finset.card_univ,
        Fintype.card_fin]
    have h1 : shiftFn f₁ = ⇑((Finset.image (shiftFn f₁) univ).orderEmbOfFin hcard₁) :=
      Finset.orderEmbOfFin_unique hcard₁
        (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
        (hshift_smono f₁)
    have h2 : shiftFn f₂ = ⇑((Finset.image (shiftFn f₁) univ).orderEmbOfFin hcard₁) :=
      Finset.orderEmbOfFin_unique hcard₁
        (fun i => by rw [hT]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
        (hshift_smono f₂)
    have hstrict_eq : ∀ i : Fin q, shiftFn f₁ i = shiftFn f₂ i :=
      fun i => congrFun (h1.trans h2.symm) i
    apply Subtype.ext
    funext a
    let i : Fin q := (linOf f₁).toEquiv.symm a
    have ha₁ : (linOf f₁).toEquiv i = a := Equiv.apply_symm_apply _ a
    have ha₂ : (linOf f₂).toEquiv i = a := by rw [← hL]; exact ha₁
    have hi := congrArg Fin.val (hstrict_eq i)
    dsimp [shiftFn] at hi
    rw [ha₁, ha₂] at hi
    exact Fin.ext (by omega)
  have hcard := Fintype.card_le_of_injective ψ hψ_inj
  rw [Fintype.card_prod, hSub_card] at hcard
  exact hcard

/-! ### Part 4: Leading-coefficient asymptotic comparison & one-step theorem -/

private lemma choose_mul_factorial_ge (N k : ℕ) (hN : k ≤ N + 1) :
    (N + 1 - k) ^ k ≤ Nat.choose (N + 1) k * Nat.factorial k := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    have h1 : (N + 1 - (k + 1)) ^ k ≤ (N + 1 - k) ^ k :=
      Nat.pow_le_pow_left (by omega) k
    have h2 : N + 1 - (k + 1) ≤ N + 1 - k := by omega
    have h3 : (N + 1 - (k + 1)) ^ k ≤ (N + 1).descFactorial k :=
      h1.trans (ih (by omega))
    exact Nat.mul_le_mul h2 h3

private lemma choose_mul_factorial_le (N k : ℕ) :
    Nat.choose (N + k) k * Nat.factorial k ≤ (N + k) ^ k := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (N + (k + 1)).descFactorial (k + 1) =
        (N + (k + 1)) * (N + k).descFactorial k := by
      rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
        Finset.prod_range_succ', mul_comm]
      simp only [Nat.sub_zero]
      congr 1
      refine Finset.prod_congr rfl (fun j _ => by omega)
    rw [hstep, pow_succ']
    have h1 : (N + k).descFactorial k ≤ (N + (k + 1)) ^ k :=
      ih.trans (Nat.pow_le_pow_left (by omega) k)
    exact Nat.mul_le_mul_left (N + (k + 1)) h1

private theorem nat_le_of_pow_ratio {A B d c : ℕ}
    (h : ∀ N : ℕ, c < N → A * (N - c) ^ d ≤ B * (N + c) ^ d) : A ≤ B := by
  by_contra hgt
  by_cases hd : d = 0
  · subst hd
    have h0 := h (c + 1) (by omega)
    simp at h0
    omega
  have hR : ∀ N : ℕ, c < N → (A : ℝ) ≤ (B : ℝ) * (((N + c : ℕ) : ℝ) / ((N - c : ℕ) : ℝ)) ^ d := by
    intro N hN
    have hpos : (0 : ℝ) < ((N - c : ℕ) : ℝ) ^ d := by
      apply pow_pos
      exact_mod_cast (show 0 < N - c by omega)
    have hle : (A : ℝ) * ((N - c : ℕ) : ℝ) ^ d ≤ (B : ℝ) * ((N + c : ℕ) : ℝ) ^ d := by
      exact_mod_cast h N hN
    rw [div_pow, mul_div_assoc', le_div_iff₀ hpos]
    exact hle
  have hdiv_zero : Filter.Tendsto (fun N : ℕ => (c : ℝ) / (N : ℝ)) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htend : Filter.Tendsto
      (fun N : ℕ => (B : ℝ) * (((N + c : ℕ) : ℝ) / ((N - c : ℕ) : ℝ)) ^ d)
      Filter.atTop (nhds ((B : ℝ) * (1 : ℝ) ^ d)) := by
    apply Filter.Tendsto.const_mul
    apply Filter.Tendsto.pow
    have h1 : Filter.Tendsto (fun N : ℕ => ((N + c : ℕ) : ℝ) / (N : ℝ))
        Filter.atTop (nhds (1 : ℝ)) := by
      have heq : (fun N : ℕ => ((N + c : ℕ) : ℝ) / (N : ℝ)) =ᶠ[Filter.atTop]
          (fun N : ℕ => (1 : ℝ) + (c : ℝ) / (N : ℝ)) := by
        filter_upwards [Filter.eventually_gt_atTop 0] with N hN
        have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp [hN0]
      rw [Filter.tendsto_congr' heq]
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv_zero
    have h2 : Filter.Tendsto (fun N : ℕ => ((N - c : ℕ) : ℝ) / (N : ℝ))
        Filter.atTop (nhds (1 : ℝ)) := by
      have heq : (fun N : ℕ => ((N - c : ℕ) : ℝ) / (N : ℝ)) =ᶠ[Filter.atTop]
          (fun N : ℕ => (1 : ℝ) - (c : ℝ) / (N : ℝ)) := by
        filter_upwards [Filter.eventually_gt_atTop c] with N hN
        have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show 0 < N by omega).ne'
        rw [Nat.cast_sub (by omega)]
        field_simp [hN0]
      rw [Filter.tendsto_congr' heq]
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv_zero
    have hdiv : Filter.Tendsto
        (fun N : ℕ => (((N + c : ℕ) : ℝ) / (N : ℝ)) / (((N - c : ℕ) : ℝ) / (N : ℝ)))
        Filter.atTop (nhds ((1 : ℝ) / 1)) := h1.div h2 one_ne_zero
    have hcongr : (fun N : ℕ => (((N + c : ℕ) : ℝ) / (N : ℝ)) / (((N - c : ℕ) : ℝ) / (N : ℝ)))
        =ᶠ[Filter.atTop] (fun N : ℕ => ((N + c : ℕ) : ℝ) / ((N - c : ℕ) : ℝ)) := by
      filter_upwards [Filter.eventually_gt_atTop 0] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      exact div_div_div_cancel_right₀ hN0 _ _
    rw [Filter.tendsto_congr' hcongr, div_one] at hdiv
    exact hdiv
  have hle_lim : (A : ℝ) ≤ (B : ℝ) * (1 : ℝ) ^ d :=
    ge_of_tendsto htend (by
      filter_upwards [Filter.eventually_gt_atTop c] with N hN
      exact hR N hN)
  simp only [one_pow, mul_one] at hle_lim
  have hnat : A ≤ B := by exact_mod_cast hle_lim
  omega

private theorem extCount_one_step {Q : Type} [PartialOrder Q] [Fintype Q] [DecidableEq Q]
    (t u : Q) (htu : t ≠ u)
    (htmax : ∀ z : Q, ¬ t < z) (humax : ∀ z : Q, ¬ u < z) :
    (Fintype.card {z : Q // z ≠ t ∧ z ≠ u} + 2) *
      extCount {z : Q // z ≠ u} * extCount {z : Q // z ≠ t} ≤
    (Fintype.card {z : Q // z ≠ t ∧ z ≠ u} + 1) *
      extCount {z : Q // z ≠ t ∧ z ≠ u} * extCount Q := by
  classical
  let J := {z : Q // z ≠ t ∧ z ≠ u}
  let Jt := {z : Q // z ≠ u}
  let Ju := {z : Q // z ≠ t}
  let j := Fintype.card J
  have hcard_Jt : Fintype.card Jt = j + 1 := by
    have heq : Jt ≃ Option J :=
      { toFun := fun z => if h : z.1 = t then none else some ⟨z.1, h, z.2⟩
        invFun := fun o => o.elim ⟨t, htu⟩ (fun z => ⟨z.1, z.2.2⟩)
        left_inv := fun z => by
          by_cases h : z.1 = t
          · simp only [h, dite_true, Option.elim_none]
            exact Subtype.ext h.symm
          · simp [h]
        right_inv := fun o => by
          cases o with
          | none => simp
          | some z => simp [z.2.1] }
    rw [Fintype.card_congr heq, Fintype.card_option]
  have hcard_Ju : Fintype.card Ju = j + 1 := by
    have heq : Ju ≃ Option J :=
      { toFun := fun z => if h : z.1 = u then none else some ⟨z.1, z.2, h⟩
        invFun := fun o => o.elim ⟨u, htu.symm⟩ (fun z => ⟨z.1, z.2.1⟩)
        left_inv := fun z => by
          by_cases h : z.1 = u
          · simp only [h, dite_true, Option.elim_none]
            exact Subtype.ext h.symm
          · simp [h]
        right_inv := fun o => by
          cases o with
          | none => simp
          | some z => simp [z.2.2] }
    rw [Fintype.card_congr heq, Fintype.card_option]
  have hcard_Q : Fintype.card Q = j + 2 := by
    have heq : Q ≃ Option Jt :=
      { toFun := fun z => if h : z = u then none else some ⟨z, h⟩
        invFun := fun o => o.elim u Subtype.val
        left_inv := fun z => by
          by_cases h : z = u
          · simp [h]
          · simp [h]
        right_inv := fun o => by
          cases o with
          | none => simp
          | some z => simp [z.2] }
    rw [Fintype.card_congr heq, Fintype.card_option, hcard_Jt]
  apply nat_le_of_pow_ratio (d := 2 * j + 2) (c := j + 2)
  intro N hN
  have hfkg_nat : monCount Jt N * monCount Ju N ≤ monCount J N * monCount Q N := by
    have h := monCount_one_step_fkg t u htu htmax humax N
    exact_mod_cast h
  have hlo_t := monCount_lower Jt N
  have hlo_u := monCount_lower Ju N
  have hhi_J := monCount_upper J N
  have hhi_Q := monCount_upper Q N
  rw [hcard_Jt] at hlo_t
  rw [hcard_Ju] at hlo_u
  rw [hcard_Q] at hhi_Q
  have hstep1 :
      (extCount Jt * Nat.choose (N + 1) (j + 1)) * (extCount Ju * Nat.choose (N + 1) (j + 1)) ≤
      (extCount J * Nat.choose (N + j) j) * (extCount Q * Nat.choose (N + (j + 2)) (j + 2)) :=
    (Nat.mul_le_mul hlo_t hlo_u).trans (hfkg_nat.trans (Nat.mul_le_mul hhi_J hhi_Q))
  have hfac_eq : (j + 2) * Nat.factorial (j + 1) * Nat.factorial (j + 1) =
      (j + 1) * Nat.factorial j * Nat.factorial (j + 2) := by
    rw [Nat.factorial_succ (j + 1), Nat.factorial_succ j]
    ring
  have hstep2 :
      ((j + 2) * extCount Jt * extCount Ju) *
        ((Nat.choose (N + 1) (j + 1) * Nat.factorial (j + 1)) *
         (Nat.choose (N + 1) (j + 1) * Nat.factorial (j + 1))) ≤
      ((j + 1) * extCount J * extCount Q) *
        ((Nat.choose (N + j) j * Nat.factorial j) *
         (Nat.choose (N + (j + 2)) (j + 2) * Nat.factorial (j + 2))) := by
    have hmul := Nat.mul_le_mul_left ((j + 2) * Nat.factorial (j + 1) * Nat.factorial (j + 1)) hstep1
    have hL : (j + 2) * Nat.factorial (j + 1) * Nat.factorial (j + 1) *
        ((extCount Jt * Nat.choose (N + 1) (j + 1)) *
         (extCount Ju * Nat.choose (N + 1) (j + 1))) =
        ((j + 2) * extCount Jt * extCount Ju) *
          ((Nat.choose (N + 1) (j + 1) * Nat.factorial (j + 1)) *
           (Nat.choose (N + 1) (j + 1) * Nat.factorial (j + 1))) := by ring
    have hR : (j + 2) * Nat.factorial (j + 1) * Nat.factorial (j + 1) *
        ((extCount J * Nat.choose (N + j) j) *
         (extCount Q * Nat.choose (N + (j + 2)) (j + 2))) =
        ((j + 1) * extCount J * extCount Q) *
          ((Nat.choose (N + j) j * Nat.factorial j) *
           (Nat.choose (N + (j + 2)) (j + 2) * Nat.factorial (j + 2))) := by
      calc
        _ = ((j + 2) * Nat.factorial (j + 1) * Nat.factorial (j + 1)) *
            (extCount J * Nat.choose (N + j) j * (extCount Q * Nat.choose (N + (j + 2)) (j + 2))) := rfl
        _ = ((j + 1) * Nat.factorial j * Nat.factorial (j + 2)) *
            (extCount J * Nat.choose (N + j) j * (extCount Q * Nat.choose (N + (j + 2)) (j + 2))) := by
              rw [hfac_eq]
        _ = _ := by ring
    rw [hL, hR] at hmul
    exact hmul
  have hpow_lo : (N - (j + 2)) ^ (2 * j + 2) ≤
      (Nat.choose (N + 1) (j + 1) * Nat.factorial (j + 1)) *
      (Nat.choose (N + 1) (j + 1) * Nat.factorial (j + 1)) := by
    have hc := choose_mul_factorial_ge N (j + 1) (by omega)
    have hbase : N - (j + 2) ≤ N + 1 - (j + 1) := by omega
    have hp : (N - (j + 2)) ^ (j + 1) ≤ Nat.choose (N + 1) (j + 1) * Nat.factorial (j + 1) :=
      (Nat.pow_le_pow_left hbase (j + 1)).trans hc
    calc
      (N - (j + 2)) ^ (2 * j + 2) = (N - (j + 2)) ^ (j + 1) * (N - (j + 2)) ^ (j + 1) := by
        rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul hp hp
  have hpow_hi :
      (Nat.choose (N + j) j * Nat.factorial j) *
      (Nat.choose (N + (j + 2)) (j + 2) * Nat.factorial (j + 2)) ≤
      (N + (j + 2)) ^ (2 * j + 2) := by
    have hc1 := choose_mul_factorial_le N j
    have hc2 := choose_mul_factorial_le N (j + 2)
    have hp1 : Nat.choose (N + j) j * Nat.factorial j ≤ (N + (j + 2)) ^ j :=
      hc1.trans (Nat.pow_le_pow_left (by omega) j)
    calc
      _ ≤ (N + (j + 2)) ^ j * (N + (j + 2)) ^ (j + 2) := Nat.mul_le_mul hp1 hc2
      _ = (N + (j + 2)) ^ (2 * j + 2) := by rw [← pow_add]; congr 1; omega
  exact (Nat.mul_le_mul_left _ hpow_lo).trans (hstep2.trans (Nat.mul_le_mul_left _ hpow_hi))

/-! ### Part 5: Relating `lastProb` to `extCount` and induction on `|I' \ I|` -/

private theorem lastProb_eq_zero_of_not_max {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    (K : Finset P) (t : P) (ht : t ∈ K) (hnotmax : ∃ z ∈ K, t < z) :
    lastProb P K t ht = 0 := by
  classical
  rcases hnotmax with ⟨z, hz, htz⟩
  unfold lastProb
  rw [← probEvent_false {x : P // x ∈ K}]
  apply probEvent_congr
  intro L
  refine iff_false_intro (fun h => ?_)
  have hlt : rankOf L ⟨t, ht⟩ < rankOf L ⟨z, hz⟩ := rankOf_strictMono L htz
  have hlt2 : rankOf L ⟨z, hz⟩ < Fintype.card {x : P // x ∈ K} := rankOf_lt_card L ⟨z, hz⟩
  rw [Fintype.card_coe] at hlt2
  omega

private theorem lastProb_eq_div_of_max {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    (K : Finset P) (t : P) (ht : t ∈ K) (hmax : ∀ z ∈ K, ¬ t < z) :
    lastProb P K t ht = (extCount {x : P // x ∈ K.erase t} : ℝ) / (extCount {x : P // x ∈ K} : ℝ) := by
  classical
  unfold lastProb probEvent
  congr 1
  norm_cast
  let Kt := {x : P // x ∈ K}
  let Ke := {x : P // x ∈ K.erase t}
  have hcardK : Fintype.card Kt = K.card := Fintype.card_coe K
  have hcardKe : Fintype.card Ke = K.card - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem ht]
  let inc : Ke → Kt := fun z => ⟨z.1, Finset.mem_of_mem_erase z.2⟩
  have hinc_inj : Function.Injective inc :=
    fun a b h => Subtype.ext (congrArg (Subtype.val : Kt → P) h)
  have hinc_smono : StrictMono inc := fun _ _ h => h
  let toKe (L : LinearExt Kt) : LinearExt Ke := L.restrict inc hinc_inj hinc_smono
  let ofKe (M : LinearExt Ke) : {L : LinearExt Kt // rankOf L ⟨t, ht⟩ = K.card - 1} :=
    let k : Kt → ℕ := fun z =>
      if h : z.1 = t then K.card - 1 else rankOf M ⟨z.1, Finset.mem_erase.mpr ⟨h, z.2⟩⟩
    have hkinj : Function.Injective k := by
      intro a b hab
      by_cases ha : a.1 = t <;> by_cases hb : b.1 = t
      · exact Subtype.ext (ha.trans hb.symm)
      · have hlt := rankOf_lt_card M ⟨b.1, Finset.mem_erase.mpr ⟨hb, b.2⟩⟩
        rw [hcardKe] at hlt
        simp only [k, ha, hb, dite_true, dite_false] at hab
        omega
      · have hlt := rankOf_lt_card M ⟨a.1, Finset.mem_erase.mpr ⟨ha, a.2⟩⟩
        rw [hcardKe] at hlt
        simp only [k, ha, hb, dite_true, dite_false] at hab
        omega
      · simp only [k, ha, hb, dite_false] at hab
        have heq := rankOf_injective M hab
        exact Subtype.ext (congrArg (Subtype.val : Ke → P) heq)
    have hksmono : StrictMono k := by
      intro a b hab
      by_cases ha : a.1 = t
      · exfalso
        have hlt : t < b.1 := ha ▸ hab
        exact hmax b.1 b.2 hlt
      · by_cases hb : b.1 = t
        · simp only [k, ha, hb, dite_true, dite_false]
          have hlt := rankOf_lt_card M ⟨a.1, Finset.mem_erase.mpr ⟨ha, a.2⟩⟩
          rwa [hcardKe] at hlt
        · simp only [k, ha, hb, dite_false]
          exact rankOf_strictMono M (show (⟨a.1, Finset.mem_erase.mpr ⟨ha, a.2⟩⟩ : Ke) <
            ⟨b.1, Finset.mem_erase.mpr ⟨hb, b.2⟩⟩ from hab)
    have hklt : ∀ z : Kt, k z < Fintype.card Kt := by
      intro z
      rw [hcardK]
      by_cases hz : z.1 = t
      · simp only [k, hz, dite_true]
        have hpos : 0 < K.card := Finset.card_pos.mpr ⟨t, ht⟩
        omega
      · simp only [k, hz, dite_false]
        have hlt := rankOf_lt_card M ⟨z.1, Finset.mem_erase.mpr ⟨hz, z.2⟩⟩
        rw [hcardKe] at hlt
        omega
    ⟨LinearExt.ofRanks k hklt hkinj hksmono, by
      rw [LinearExt.rankOf_ofRanks]
      simp [k]⟩
  have hrank_ofKe (M : LinearExt Ke) (z : Kt) :
      rankOf (ofKe M).1 z =
        if h : z.1 = t then K.card - 1 else rankOf M ⟨z.1, Finset.mem_erase.mpr ⟨h, z.2⟩⟩ := rfl
  have heq : {L : LinearExt Kt // rankOf L ⟨t, ht⟩ = K.card - 1} ≃ LinearExt Ke :=
    { toFun := fun L => toKe L.1
      invFun := ofKe
      left_inv := fun L => by
        apply Subtype.ext
        apply LinearExt.ext_before
        intro a b
        have hlt_all : ∀ z : Kt, z.1 ≠ t → rankOf L.1 z < rankOf L.1 ⟨t, ht⟩ := by
          intro z hz
          have hne : rankOf L.1 z ≠ rankOf L.1 ⟨t, ht⟩ :=
            fun e => hz (congrArg Subtype.val (rankOf_injective L.1 e))
          have hlt := rankOf_lt_card L.1 z
          rw [hcardK] at hlt
          have hL2 := L.2
          omega
        change rankOf (ofKe (toKe L.1)).1 a < rankOf (ofKe (toKe L.1)).1 b ↔
          rankOf L.1 a < rankOf L.1 b
        rw [hrank_ofKe, hrank_ofKe]
        by_cases ha : a.1 = t <;> by_cases hb : b.1 = t
        · have heq_ab : a = b := Subtype.ext (ha.trans hb.symm)
          subst heq_ab
          simp
        · simp only [ha, hb, dite_true, dite_false]
          have h1 := hlt_all b hb
          have hae : a = ⟨t, ht⟩ := Subtype.ext ha
          subst hae
          have hltM := rankOf_lt_card (toKe L.1) ⟨b.1, Finset.mem_erase.mpr ⟨hb, b.2⟩⟩
          rw [hcardKe] at hltM
          exact iff_of_false (by omega) (by omega)
        · simp only [ha, hb, dite_true, dite_false]
          have h1 := hlt_all a ha
          have hbe : b = ⟨t, ht⟩ := Subtype.ext hb
          subst hbe
          have hltM := rankOf_lt_card (toKe L.1) ⟨a.1, Finset.mem_erase.mpr ⟨ha, a.2⟩⟩
          rw [hcardKe] at hltM
          exact iff_of_true hltM h1
        · simp only [ha, hb, dite_false]
          exact LinearExt.restrict_before L.1 inc hinc_inj hinc_smono
            ⟨a.1, Finset.mem_erase.mpr ⟨ha, a.2⟩⟩ ⟨b.1, Finset.mem_erase.mpr ⟨hb, b.2⟩⟩
      right_inv := fun M => by
        apply LinearExt.ext_before
        intro a b
        change rankOf (toKe (ofKe M).1) a < rankOf (toKe (ofKe M).1) b ↔
          rankOf M a < rankOf M b
        rw [LinearExt.restrict_before, hrank_ofKe, hrank_ofKe]
        have ha : (inc a).1 ≠ t := (Finset.mem_erase.mp a.2).1
        have hb : (inc b).1 ≠ t := (Finset.mem_erase.mp b.2).1
        simp only [ha, hb, dite_false]
        rfl }
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr heq

/-- Proof of `ClassicalOrderPolytopeFacts.ideal_last_mono` via Birkhoff-lattice FKG and
asymptotic polynomial leading coefficients. -/
theorem ideal_last_mono_proved :
    ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (I I' : Finset P),
      IsIdeal I → IsIdeal I' → ∀ (hsub : I ⊆ I') (t : P) (ht : t ∈ I),
        (I'.card : ℝ) * lastProb P I' t (hsub ht) ≤ (I.card : ℝ) * lastProb P I t ht := by
  classical
  intro P _ _ _ I I' hI hI' hsub t ht
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (I' \ I).card = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing I' with
  | h d ih =>
    by_cases hzero : d = 0
    · have hempty : I' \ I = ∅ := Finset.card_eq_zero.mp (hd.trans hzero)
      have heq : I' = I := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hempty) hsub
      subst heq
      exact le_rfl
    · have hnonempty : (I' \ I).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, hu_max⟩ := Finset.exists_maximal (s := I' \ I) hnonempty
      have hu_mem : u ∈ I' \ I := hu_max.1
      have hu_in : u ∈ I' := (Finset.mem_sdiff.mp hu_mem).1
      have hu_notin : u ∉ I := (Finset.mem_sdiff.mp hu_mem).2
      have htu : t ≠ u := fun e => hu_notin (e ▸ ht)
      have humax : ∀ z ∈ I', ¬ u < z := by
        intro z hz huz
        have hz_notin : z ∉ I := fun hzi => hu_notin (hI hzi huz.le)
        exact huz.not_ge (hu_max.2 (Finset.mem_sdiff.mpr ⟨hz, hz_notin⟩) huz.le)
      let I'' : Finset P := I'.erase u
      have hI''_ideal : IsIdeal I'' := by
        intro a b hb hab
        have hb' := Finset.mem_erase.mp hb
        refine Finset.mem_erase.mpr ⟨?_, hI' hb'.2 hab⟩
        intro hau
        subst hau
        exact humax b hb'.2 (lt_of_le_of_ne hab (Ne.symm hb'.1))
      have hsub'' : I ⊆ I'' := by
        intro z hz
        refine Finset.mem_erase.mpr ⟨fun e => hu_notin (e ▸ hz), hsub hz⟩
      have hd'' : (I'' \ I).card < d := by
        rw [← hd]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => ?_, fun heq => ?_⟩
        · have hz' := Finset.mem_sdiff.mp hz
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hz'.1, hz'.2⟩
        · have hu_in'' : u ∈ I'' \ I := heq ▸ hu_mem
          exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu_in'').1).1 rfl
      have hIH := ih (I'' \ I).card hd'' I'' hI''_ideal hsub'' rfl
      suffices hstep : (I'.card : ℝ) * lastProb P I' t (hsub ht) ≤
          (I''.card : ℝ) * lastProb P I'' t (hsub'' ht) from hstep.trans hIH
      by_cases htmax : ∀ z ∈ I', ¬ t < z
      · have htmax'' : ∀ z ∈ I'', ¬ t < z := fun z hz => htmax z (Finset.mem_of_mem_erase hz)
        rw [lastProb_eq_div_of_max I' t (hsub ht) htmax,
            lastProb_eq_div_of_max I'' t (hsub'' ht) htmax'']
        let Q := {x : P // x ∈ I'}
        let tQ : Q := ⟨t, hsub ht⟩
        let uQ : Q := ⟨u, hu_in⟩
        have htuQ : tQ ≠ uQ := fun e => htu (congrArg Subtype.val e)
        have htmaxQ : ∀ z : Q, ¬ tQ < z := fun z => htmax z.1 z.2
        have humaxQ : ∀ z : Q, ¬ uQ < z := fun z => humax z.1 z.2
        have hone := extCount_one_step tQ uQ htuQ htmaxQ humaxQ
        have iso_Jt : {z : Q // z ≠ uQ} ≃o {x : P // x ∈ I''} :=
          { toFun := fun z => ⟨z.1.1, Finset.mem_erase.mpr ⟨fun e => z.2 (Subtype.ext e), z.1.2⟩⟩
            invFun := fun x => ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩,
              fun e => (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val e)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        have iso_Ju : {z : Q // z ≠ tQ} ≃o {x : P // x ∈ I'.erase t} :=
          { toFun := fun z => ⟨z.1.1, Finset.mem_erase.mpr ⟨fun e => z.2 (Subtype.ext e), z.1.2⟩⟩
            invFun := fun x => ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩,
              fun e => (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val e)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        have iso_J : {z : Q // z ≠ tQ ∧ z ≠ uQ} ≃o {x : P // x ∈ I''.erase t} :=
          { toFun := fun z => ⟨z.1.1, Finset.mem_erase.mpr ⟨fun e => z.2.1 (Subtype.ext e),
              Finset.mem_erase.mpr ⟨fun e => z.2.2 (Subtype.ext e), z.1.2⟩⟩⟩
            invFun := fun x => ⟨⟨x.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase x.2)⟩,
              ⟨fun e => (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val e),
               fun e => (Finset.mem_erase.mp (Finset.mem_of_mem_erase x.2)).1
                 (congrArg Subtype.val e)⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        have heJt := extCount_iso iso_Jt
        have heJu := extCount_iso iso_Ju
        have heJ := extCount_iso iso_J
        have hcardJ : Fintype.card {z : Q // z ≠ tQ ∧ z ≠ uQ} = (I''.erase t).card := by
          rw [Fintype.card_congr iso_J.toEquiv, Fintype.card_coe]
        have hcardI'' : I''.card = (I''.erase t).card + 1 := by
          have h := Finset.card_erase_add_one (hsub'' ht)
          omega
        have hcardI' : I'.card = (I''.erase t).card + 2 := by
          have h := Finset.card_erase_add_one hu_in
          change I''.card + 1 = I'.card at h
          omega
        rw [heJt, heJu, heJ, hcardJ] at hone
        have hone' : I'.card * extCount {x : P // x ∈ I''} * extCount {x : P // x ∈ I'.erase t} ≤
            I''.card * extCount {x : P // x ∈ I''.erase t} * extCount {x : P // x ∈ I'} := by
          rwa [← hcardI', ← hcardI''] at hone
        have hposI' : (0 : ℝ) < (extCount {x : P // x ∈ I'} : ℝ) := by
          exact_mod_cast extCount_pos {x : P // x ∈ I'}
        have hposI'' : (0 : ℝ) < (extCount {x : P // x ∈ I''} : ℝ) := by
          exact_mod_cast extCount_pos {x : P // x ∈ I''}
        rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hposI' hposI'']
        have honeR :
            (I'.card : ℝ) * (extCount {x : P // x ∈ I''} : ℝ) *
              (extCount {x : P // x ∈ I'.erase t} : ℝ) ≤
            (I''.card : ℝ) * (extCount {x : P // x ∈ I''.erase t} : ℝ) *
              (extCount {x : P // x ∈ I'} : ℝ) := by exact_mod_cast hone'
        linarith
      · push Not at htmax
        rw [lastProb_eq_zero_of_not_max I' t (hsub ht) htmax, mul_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (probEvent_nonneg _ _)

end IdealLastMono

end PosetBalance
