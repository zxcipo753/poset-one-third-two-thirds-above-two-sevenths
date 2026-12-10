module
public import PosetBalance.SpecGate
public import PosetBalance.NumericCert
public import PosetBalance.PosetBasics
public import PosetBalance.PivotIdeal
public import PosetBalance.PairTails
public import PosetBalance.FiberSorting
public import PosetBalance.Windows
public import PosetBalance.Crossing

@[expose] public section

namespace PosetBalance

open scoped BigOperators
open Finset

namespace Propagation

variable {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]

omit [Fintype P] [DecidableEq P] in
theorem not_incomp_padTop (x : PadPoset P) (t : Fin 10) : ¬ IsIncomp x (padTop P t) := by
  intro h
  rcases x with ⟨a | b⟩
  · exact h.1 (Sum.Lex.sep a t)
  · rcases le_total b t with hle | hle
    · exact h.1 (Sum.Lex.inr hle)
    · exact h.2 (Sum.Lex.inr hle)

theorem padPoset_card (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] :
    Fintype.card (PadPoset P) = 5 + Fintype.card P + 10 := by
  unfold PadPoset
  rw [Fintype.card_congr (OrdSum.equivSum _ _), Fintype.card_sum,
    Fintype.card_congr (OrdSum.equivSum _ _), Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]

theorem d_val_sum_inversions {n : ℕ} (v : Fin n ≃ P) (m : Fin n) :
    d_val v m = ∑ k : Fin n,
      if m.val < k.val then probLt P (v k) (v m)
      else if k.val < m.val then -probLt P (v m) (v k)
      else 0 := by
  have hcard : (m.val : ℝ) = ∑ k : Fin n, if k.val < m.val then (1 : ℝ) else 0 := by
    rw [sum_boole, Fin.card_filter_val_lt, min_eq_right m.isLt.le]
  rw [d_val, meanRank_eq_sum_probLt v (v m), hcard, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rcases lt_trichotomy k.val m.val with hlt | heq | hgt
  · have hne : v k ≠ v m := v.injective.ne (Fin.ne_of_val_ne (by omega))
    have h1 : ¬ m.val < k.val := by omega
    simp only [hlt, h1, ↓reduceIte]
    linarith [probLt_add_symm P hne]
  · have hm : k = m := Fin.ext heq
    subst hm
    have h1 : ¬ k.val < k.val := lt_irrefl _
    simp only [h1, ↓reduceIte, sub_zero]
    rw [probLt_of_ge P le_rfl]
  · have h1 : ¬ k.val < m.val := by omega
    simp only [hgt, h1, ↓reduceIte, sub_zero]

/-- Subtracting two-step-apart corrected displacements kills adjacent inversions
and leaves at most two negative crossing terms when `v j < v (j + 2)`. -/
theorem e_diff_lower {n : ℕ} (v : Fin n ≃ P) {j : ℕ} (hj0 : 1 ≤ j) (hj3 : j + 3 < n)
    (hlt : v ⟨j, by omega⟩ < v ⟨j + 2, by omega⟩) :
    -probLt P (v ⟨j + 2, by omega⟩) (v ⟨j - 1, by omega⟩) -
      probLt P (v ⟨j + 3, hj3⟩) (v ⟨j, by omega⟩) ≤
      (d_val v ⟨j + 2, by omega⟩ + probLt P (v ⟨j + 2, by omega⟩) (v ⟨j + 1, by omega⟩) -
        probLt P (v ⟨j + 3, hj3⟩) (v ⟨j + 2, by omega⟩)) -
      (d_val v ⟨j, by omega⟩ + probLt P (v ⟨j, by omega⟩) (v ⟨j - 1, by omega⟩) -
        probLt P (v ⟨j + 1, by omega⟩) (v ⟨j, by omega⟩)) := by
  let e_m (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m + 1 < n) : ℝ :=
    d_val v ⟨m, by omega⟩ + probLt P (v ⟨m, by omega⟩) (v ⟨m - 1, by omega⟩) -
      probLt P (v ⟨m + 1, hm1⟩) (v ⟨m, by omega⟩)
  change _ ≤ e_m (j + 2) (by omega) hj3 - e_m j hj0 (by omega)
  let f (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m + 1 < n) (k : Fin n) : ℝ :=
    if m + 2 ≤ k.val then probLt P (v k) (v ⟨m, by omega⟩)
    else if k.val + 2 ≤ m then -probLt P (v ⟨m, by omega⟩) (v k)
    else 0
  have he_eq (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m + 1 < n) :
      e_m m hm0 hm1 = ∑ k : Fin n, f m hm0 hm1 k := by
    let g (k : Fin n) : ℝ :=
      if m < k.val then probLt P (v k) (v ⟨m, by omega⟩)
      else if k.val < m then -probLt P (v ⟨m, by omega⟩) (v k)
      else 0
    have hd : d_val v ⟨m, by omega⟩ = ∑ k : Fin n, g k := d_val_sum_inversions v ⟨m, by omega⟩
    let prev : Fin n := ⟨m - 1, by omega⟩
    let next : Fin n := ⟨m + 1, hm1⟩
    have hpn : prev ≠ next := Fin.ne_of_val_ne (by dsimp [prev, next]; omega)
    have hdiff : ∑ k : Fin n, (g k - f m hm0 hm1 k) =
        probLt P (v next) (v ⟨m, by omega⟩) - probLt P (v ⟨m, by omega⟩) (v prev) := by
      have hterm (k : Fin n) : g k - f m hm0 hm1 k =
          (if k = next then probLt P (v next) (v ⟨m, by omega⟩) else 0) +
          (if k = prev then -probLt P (v ⟨m, by omega⟩) (v prev) else 0) := by
        by_cases hkn : k = next
        · subst hkn
          have hne : next ≠ prev := hpn.symm
          have h1 : m < next.val := by dsimp [next]; omega
          have h2 : ¬ m + 2 ≤ next.val := by dsimp [next]; omega
          have h3 : ¬ next.val + 2 ≤ m := by dsimp [next]; omega
          simp [g, f, h1, h2, h3, hne]
        · by_cases hkp : k = prev
          · subst hkp
            have h1 : ¬ m < prev.val := by dsimp [prev]; omega
            have h2 : prev.val < m := by dsimp [prev]; omega
            have h3 : ¬ m + 2 ≤ prev.val := by dsimp [prev]; omega
            have h4 : ¬ prev.val + 2 ≤ m := by dsimp [prev]; omega
            simp [g, f, h1, h2, h3, h4, hkn]
          · have hv_ne_n : k.val ≠ m + 1 := fun e => hkn (Fin.ext e)
            have hv_ne_p : k.val ≠ m - 1 := fun e => hkp (Fin.ext e)
            simp only [hkn, hkp, ↓reduceIte, add_zero]
            by_cases hlt1 : m < k.val
            · have h2 : m + 2 ≤ k.val := by omega
              simp [g, f, hlt1, h2]
            · by_cases hlt2 : k.val < m
              · have h2 : ¬ m + 2 ≤ k.val := by omega
                have h3 : k.val + 2 ≤ m := by omega
                simp [g, f, hlt1, hlt2, h2, h3]
              · have h2 : ¬ m + 2 ≤ k.val := by omega
                have h3 : ¬ k.val + 2 ≤ m := by omega
                simp [g, f, hlt1, hlt2, h2, h3]
      calc
        ∑ k : Fin n, (g k - f m hm0 hm1 k)
          = ∑ k : Fin n, ((if k = next then probLt P (v next) (v ⟨m, by omega⟩) else 0) +
              (if k = prev then -probLt P (v ⟨m, by omega⟩) (v prev) else 0)) :=
            sum_congr rfl fun k _ => hterm k
        _ = probLt P (v next) (v ⟨m, by omega⟩) + (-probLt P (v ⟨m, by omega⟩) (v prev)) := by
            rw [sum_add_distrib]
            simp only [sum_ite_eq', mem_univ, ↓reduceIte]
        _ = _ := by ring
    rw [sum_sub_distrib] at hdiff
    dsimp only [e_m]
    linarith only [hd, hdiff]
  rw [he_eq (j + 2) (by omega) hj3, he_eq j hj0 (by omega), ← sum_sub_distrib]
  let idxPrev : Fin n := ⟨j - 1, by omega⟩
  let idxNext : Fin n := ⟨j + 3, hj3⟩
  have hnePN : idxPrev ≠ idxNext := Fin.ne_of_val_ne (by dsimp [idxPrev, idxNext]; omega)
  have hsum_target :
      -probLt P (v ⟨j + 2, by omega⟩) (v idxPrev) - probLt P (v idxNext) (v ⟨j, by omega⟩) =
      ∑ k : Fin n, ((if k = idxPrev then -probLt P (v ⟨j + 2, by omega⟩) (v idxPrev) else 0) +
        (if k = idxNext then -probLt P (v idxNext) (v ⟨j, by omega⟩) else 0)) := by
    rw [sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  rw [hsum_target]
  apply sum_le_sum
  intro k _
  have hzero : probLt P (v ⟨j + 2, by omega⟩) (v ⟨j, by omega⟩) = 0 := probLt_of_ge P hlt.le
  by_cases hk1 : k = idxPrev
  · subst hk1
    have hne : idxPrev ≠ idxNext := hnePN
    have c1 : ¬ j + 2 + 2 ≤ idxPrev.val := by dsimp [idxPrev]; omega
    have c2 : idxPrev.val + 2 ≤ j + 2 := by dsimp [idxPrev]; omega
    have c3 : ¬ j + 2 ≤ idxPrev.val := by dsimp [idxPrev]; omega
    have c4 : ¬ idxPrev.val + 2 ≤ j := by dsimp [idxPrev]; omega
    simp [f, hne, c1, c2, c3, c4]
  · by_cases hk2 : k = idxNext
    · subst hk2
      have c1 : ¬ j + 2 + 2 ≤ idxNext.val := by dsimp [idxNext]; omega
      have c2 : ¬ idxNext.val + 2 ≤ j + 2 := by dsimp [idxNext]; omega
      have c3 : j + 2 ≤ idxNext.val := by dsimp [idxNext]; omega
      simp [f, hk1, c1, c2, c3]
    · simp only [hk1, hk2, ↓reduceIte, add_zero]
      have hkp : k.val ≠ j - 1 := fun e => hk1 (Fin.ext e)
      have hkn : k.val ≠ j + 3 := fun e => hk2 (Fin.ext e)
      by_cases hb1 : j + 4 ≤ k.val
      · have c1 : j + 2 + 2 ≤ k.val := by omega
        have c2 : j + 2 ≤ k.val := by omega
        simp only [f, c1, c2, ↓reduceIte, sub_nonneg]
        exact probEvent_mono P fun L h => h.trans (rankOf_strictMono L hlt)
      · by_cases hb2 : k.val + 2 ≤ j
        · have c1 : ¬ j + 2 + 2 ≤ k.val := by omega
          have c2 : k.val + 2 ≤ j + 2 := by omega
          have c3 : ¬ j + 2 ≤ k.val := by omega
          simp only [f, c1, c2, c3, hb2, ↓reduceIte, sub_neg_eq_add]
          have hle : probLt P (v ⟨j + 2, by omega⟩) (v k) ≤ probLt P (v ⟨j, by omega⟩) (v k) :=
            probEvent_mono P fun L h => (rankOf_strictMono L hlt).trans h
          linarith only [hle]
        · have hcase : k.val = j ∨ k.val = j + 1 ∨ k.val = j + 2 := by omega
          rcases hcase with hk | hk | hk
          · have hk' : k = ⟨j, by omega⟩ := Fin.ext hk
            rw [hk']
            have c1 : ¬ j + 2 + 2 ≤ j := by omega
            have c3 : ¬ j + 2 ≤ j := by omega
            simp [f, c1, c3, hzero]
          · have c1 : ¬ j + 2 + 2 ≤ k.val := by omega
            have c2 : ¬ k.val + 2 ≤ j + 2 := by omega
            have c3 : ¬ j + 2 ≤ k.val := by omega
            have c4 : ¬ k.val + 2 ≤ j := by omega
            simp [f, c1, c2, c3, c4]
          · have hk' : k = ⟨j + 2, by omega⟩ := Fin.ext hk
            rw [hk']
            have c1 : ¬ j + 2 + 2 ≤ j + 2 := by omega
            simp [f, c1, hzero]

theorem rebate_lower_of_ratio {a : ℚ} (cert : NumericCertStmt a) {s u : ℝ}
    (hsu : u / (a : ℝ) ≤ s) :
    K_r a - k_r a - lam_r a * max (U_r a - u) 0 ≤ rebate_r a s := by
  have ha : 0 < (a : ℝ) := (Window.parameter_bounds cert).1
  have hT : 0 < T_r a := Window.T_pos cert
  have hmin : min (u / (a : ℝ)) (star_r a) ≤ min s (star_r a) := min_le_min_right _ hsu
  have h1 : T_r a * min (u / (a : ℝ)) (star_r a) ≤ rebate_r a s :=
    mul_le_mul_of_nonneg_left hmin hT.le
  have h2 : T_r a * min (u / (a : ℝ)) (star_r a) = lam_r a * min u (U_r a) := by
    unfold T_r star_r
    rw [mul_comm (a : ℝ) (lam_r a), mul_assoc, mul_min_of_nonneg _ _ ha.le,
      mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ ha.ne']
  have h3 : lam_r a * min u (U_r a) = K_r a - k_r a - lam_r a * max (U_r a - u) 0 := by
    have hk : K_r a - k_r a = lam_r a * U_r a := by
      unfold k_r T_r star_r
      field_simp [ha.ne']
      ring
    rw [hk]
    rcases le_total u (U_r a) with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
      ring
  linarith only [h1, h2, h3]

end Propagation

set_option maxHeartbeats 600000 in
/-- Core propagation contradiction on an opaque padded poset `Q`. Keeping `Q` abstract prevents
`isDefEq` from unfolding `PadPoset` / `OrdSum` instances during dual reflections. -/
theorem propagation_contradiction {Q : Type} [PartialOrder Q] [Fintype Q] [DecidableEq Q]
    (facts : ClassicalOrderPolytopeFacts) (a : ℚ) (cert : NumericCertStmt a)
    (hbound : ∀ x y : Q, min (probLt Q x y) (probLt Q y x) ≤ (a : ℝ))
    (hntQ : IsNotTotalOrder Q)
    (v : Fin (Fintype.card Q) ≃ Q)
    (hv : ∀ i j : Fin (Fintype.card Q), i < j → probLt Q (v j) (v i) ≤ (a : ℝ))
    (hN_ge : 15 ≤ Fintype.card Q)
    (hpad_lo : ∀ i : Fin (Fintype.card Q), i.val < 5 → d_val v i = 0)
    (hpad_hi : ∀ i : Fin (Fintype.card Q), Fintype.card Q - 10 ≤ i.val →
      d_val v i = 0 ∧ ∀ x : Q, ¬ IsIncomp x (v i)) : False := by
  have ⟨ha_pos, _, _⟩ := Window.parameter_bounds cert
  let N := Fintype.card Q
  obtain ⟨i₀, hi₀_pos, hM_max, hM_right⟩ := exists_rightmost_maximizer v hntQ
  let M : ℝ := d_val v i₀
  have hi₀_lo : 5 ≤ i₀.val := by
    by_contra hlt
    have h0 := hpad_lo i₀ (by omega)
    linarith only [hi₀_pos, h0]
  have hi₀_hi : i₀.val < N - 10 := by
    by_contra hge
    have h0 := (hpad_hi i₀ (by dsimp only [N] at hge; omega)).1
    linarith only [hi₀_pos, h0]
  -- Local indexed helpers along the majority order `v`
  let el (m : ℕ) (hm : m < N) : Q := v ⟨m, hm⟩
  let dAt (m : ℕ) (hm : m < N) : ℝ := d_val v ⟨m, hm⟩
  let pAt (m : ℕ) (hm : m + 1 < N) : ℝ := probLt Q (el (m + 1) hm) (el m (by omega))
  let δAt (m : ℕ) (hm : m + 1 < N) : ℝ := (a : ℝ) - pAt m hm
  let sAt (m : ℕ) (hm : m + 1 < N) : ℝ := edge_s Q (el m (by omega)) (el (m + 1) hm)
  let eAt (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m + 1 < N) : ℝ :=
    dAt m (by omega) + pAt (m - 1) (by omega) - pAt m hm1
  have hp_le (m : ℕ) (hm : m + 1 < N) : pAt m hm ≤ (a : ℝ) :=
    hv ⟨m, by omega⟩ ⟨m + 1, hm⟩ (Fin.mk_lt_mk.mpr (by omega))
  have hδ_nonneg (m : ℕ) (hm : m + 1 < N) : 0 ≤ δAt m hm := sub_nonneg.mpr (hp_le m hm)
  have hd_le_M (m : ℕ) (hm : m < N) : dAt m hm ≤ M := hM_max ⟨m, hm⟩
  have hspan_d (m k : ℕ) (hm : m < N) (hk : k < N) :
      meanRank Q (el k hk) - meanRank Q (el m hm) =
        ((k : ℝ) - (m : ℝ)) + dAt k hk - dAt m hm := by
    dsimp only [dAt, d_val, el]
    ring
  -- Back-bound predicate W(m) from equation (6.1)
  let BackBound (m : ℕ) (hm : m + 1 < N) : Prop :=
    M - 2 * K_r a - δAt m hm + rebate_r a (sAt m hm) ≤ dAt m (by omega) ∨
      M - K_r a - dmax_r a ≤ dAt m (by omega)
  have force_at (m : ℕ) (hm : m + 2 < N)
      (hin : IsIncomp (el m (by omega)) (el (m + 1) (by omega)))
      (hW : BackBound m (by omega)) :
      IsDWindow Q (el m (by omega)) (el (m + 1) (by omega)) (el (m + 2) hm) := by
    have hsp : meanRank Q (el (m + 2) hm) - meanRank Q (el m (by omega)) ≤
        2 + 2 * K_r a + ((a : ℝ) - probLt Q (el (m + 1) (by omega)) (el m (by omega))) -
          rebate_r a (edge_s Q (el m (by omega)) (el (m + 1) (by omega))) ∨
        meanRank Q (el (m + 2) hm) - meanRank Q (el m (by omega)) ≤ 2 + K_r a + dmax_r a := by
      have hs := hspan_d m (m + 2) (by omega) hm
      have hcast : ((m + 2 : ℕ) : ℝ) - (m : ℝ) = 2 := by push_cast; ring
      have hdm : dAt (m + 2) hm ≤ M := hd_le_M (m + 2) hm
      rcases hW with h1 | h2
      · left
        dsimp only [δAt, sAt, pAt] at h1
        linarith only [hs, hcast, hdm, h1]
      · right
        linarith only [hs, hcast, hdm, h2]
    exact force_window facts cert hin
      (v.injective.ne (Fin.ne_of_val_ne (by dsimp; omega)))
      (v.injective.ne (Fin.ne_of_val_ne (by dsimp; omega)))
      (hp_le m (by omega)) (hp_le (m + 1) hm)
      (hv ⟨m, by omega⟩ ⟨m + 2, hm⟩ (Fin.mk_lt_mk.mpr (by omega)))
      hsp
  -- Induction invariant at j from equation (6.2)
  let Inv (j : ℕ) (hj0 : 1 ≤ j) (hj1 : j + 1 < N) : Prop :=
    IsDWindow Q (el (j - 1) (by omega)) (el j (by omega)) (el (j + 1) hj1) ∧
    BackBound (j - 1) (by omega) ∧
    M - K_r a ≤ eAt j hj0 hj1
  -- Base case at j = i₀ + 1
  have hbase : Inv (i₀.val + 1) (by omega) (by omega) := by
    have hin : IsIncomp (el i₀.val i₀.isLt) (el (i₀.val + 1) (by omega)) := by
      have hne : el i₀.val i₀.isLt ≠ el (i₀.val + 1) (by omega) :=
        v.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
      rcases Window.majority_cases cert hne (hp_le i₀.val (by omega)) with hlt | hin
      · exfalso
        have hstep := meanRank_step_of_lt hlt
        have hsp := hspan_d i₀.val (i₀.val + 1) i₀.isLt (by omega)
        have hcast : ((i₀.val + 1 : ℕ) : ℝ) - (i₀.val : ℝ) = 1 := by push_cast; ring
        have hltM : dAt (i₀.val + 1) (by omega) < M :=
          hM_right ⟨i₀.val + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        have hEq : dAt i₀.val i₀.isLt = M := rfl
        linarith only [hstep, hsp, hcast, hltM, hEq]
      · exact hin
    have hW0 : BackBound i₀.val (by omega) := by
      left
      have hreb := Window.rebate_le cert (sAt i₀.val (by omega))
      have hK : 0 < K_r a := cert.k_range.1.trans cert.k_range.2.1
      have hδ : 0 ≤ δAt i₀.val (by omega) := hδ_nonneg i₀.val (by omega)
      have hEq : dAt i₀.val i₀.isLt = M := rfl
      linarith only [hreb, hK, hδ, hEq]
    have hw0 : IsDWindow Q (el i₀.val i₀.isLt) (el (i₀.val + 1) (by omega))
        (el (i₀.val + 2) (by omega)) := force_at i₀.val (by omega) hin hW0
    have htr := dwindow_transfer facts cert hw0 (hp_le i₀.val (by omega))
      (hp_le (i₀.val + 1) (by omega))
    have hsp := hspan_d i₀.val (i₀.val + 1) i₀.isLt (by omega)
    have hcast : ((i₀.val + 1 : ℕ) : ℝ) - (i₀.val : ℝ) = 1 := by push_cast; ring
    have hreb0 : 0 ≤ rebate_r a (edge_s Q (el (i₀.val + 1) (by omega))
        (el (i₀.val + 2) (by omega))) := by
      unfold rebate_r
      exact mul_nonneg (Window.T_pos cert).le
        (le_min (edge_s_range _ _).1 cert.star_range.1.le)
    have hEq : dAt i₀.val i₀.isLt = M := rfl
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Nat.add_sub_cancel] using hw0
    · simpa only [Nat.add_sub_cancel] using hW0
    · dsimp only [eAt, pAt]
      simp only [Nat.add_sub_cancel]
      linarith only [htr, hsp, hcast, hreb0, hEq]
  -- Inductive step: from Inv j with j < N - 10, derive Inv (j + 2) or Inv (j + 3)
  have hstep : ∀ j (hj0 : 1 ≤ j) (hjhi : j < N - 10),
      Inv j hj0 (by omega) →
        Inv (j + 2) (by omega) (by omega) ∨ Inv (j + 3) (by omega) (by omega) := by
    intro j hj0 hjhi ⟨hw_prev, hW_prev, hej⟩
    have hdj : M - K_r a - δAt j (by omega) ≤ dAt j (by omega) := by
      dsimp only [eAt, δAt] at hej ⊢
      linarith only [hej, hp_le (j - 1) (by omega)]
    have hWj : BackBound j (by omega) := by
      left
      have hreb := Window.rebate_le cert (sAt j (by omega))
      linarith only [hdj, hreb]
    have hwj : IsDWindow Q (el j (by omega)) (el (j + 1) (by omega)) (el (j + 2) (by omega)) :=
      force_at j (by omega) hw_prev.right hWj
    have htrj := dwindow_transfer facts cert hwj (hp_le j (by omega)) (hp_le (j + 1) (by omega))
    have hspj := hspan_d j (j + 1) (by omega) (by omega)
    have hcast1 : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
    have hWj1 : BackBound (j + 1) (by omega) := by
      left
      dsimp only [δAt, sAt, pAt] at hdj ⊢
      linarith only [hdj, htrj, hspj, hcast1]
    have hwj1 : IsDWindow Q (el (j + 1) (by omega)) (el (j + 2) (by omega))
        (el (j + 3) (by omega)) := force_at (j + 1) (by omega) hwj.right hWj1
    by_cases he2 : M - K_r a ≤ eAt (j + 2) (by omega) (by omega)
    · left
      refine ⟨?_, ?_, he2⟩
      · simpa only [show j + 2 - 1 = j + 1 by omega] using hwj1
      · simpa only [show j + 2 - 1 = j + 1 by omega] using hWj1
    · right
      have he2_lt : eAt (j + 2) (by omega) (by omega) < M - K_r a := lt_of_not_ge he2
      let Δ₀ : ℝ := eAt j hj0 (by omega) - (M - K_r a)
      have hΔ₀ : 0 ≤ Δ₀ := sub_nonneg.mpr hej
      have hdrop_eq : crossingDrop (el j (by omega)) (el (j + 1) (by omega))
          (el (j + 2) (by omega)) (el (j + 3) (by omega)) (pAt (j - 1) (by omega)) =
          eAt (j + 2) (by omega) (by omega) - eAt j hj0 (by omega) := by
        have hs := hspan_d j (j + 2) (by omega) (by omega)
        have hc : ((j + 2 : ℕ) : ℝ) - (j : ℝ) = 2 := by push_cast; ring
        dsimp only [crossingDrop, pair_p, eAt, pAt]
        simp only [show j + 2 - 1 = j + 1 by omega]
        linarith only [hs, hc]
      have hdrop_lt : crossingDrop (el j (by omega)) (el (j + 1) (by omega))
          (el (j + 2) (by omega)) (el (j + 3) (by omega)) (pAt (j - 1) (by omega)) < -Δ₀ := by
        dsimp only [Δ₀]
        linarith only [hdrop_eq, he2_lt]
      -- At least one of the two crossing probabilities is positive
      have hsum_cross := Propagation.e_diff_lower v hj0 (by omega) hwj.outer
      have hcross_pos : 0 < probLt Q (el (j + 2) (by omega)) (el (j - 1) (by omega)) ∨
          0 < probLt Q (el (j + 3) (by omega)) (el j (by omega)) := by
        by_contra hnone
        push Not at hnone
        have h1 : probLt Q (el (j + 2) (by omega)) (el (j - 1) (by omega)) ≤ 0 := hnone.1
        have h2 : probLt Q (el (j + 3) (by omega)) (el j (by omega)) ≤ 0 := hnone.2
        have he_diff_lt : eAt (j + 2) (by omega) (by omega) - eAt j hj0 (by omega) < 0 := by
          linarith only [hdrop_eq, hdrop_lt, hΔ₀]
        have he_sub : eAt (j + 2) (by omega) (by omega) - eAt j hj0 (by omega) =
            (d_val v ⟨j + 2, by omega⟩ + probLt Q (v ⟨j + 2, by omega⟩) (v ⟨j + 1, by omega⟩) -
              probLt Q (v ⟨j + 3, by omega⟩) (v ⟨j + 2, by omega⟩)) -
            (d_val v ⟨j, by omega⟩ + probLt Q (v ⟨j, by omega⟩) (v ⟨j - 1, by omega⟩) -
              probLt Q (v ⟨j + 1, by omega⟩) (v ⟨j, by omega⟩)) := by
          dsimp only [eAt, pAt, dAt, el]
          have e1 : (⟨j + 2 - 1 + 1, by omega⟩ : Fin N) = ⟨j + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          have e2 : (⟨j + 2 - 1, by omega⟩ : Fin N) = ⟨j + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have e3 : (⟨j - 1 + 1, by omega⟩ : Fin N) = ⟨j, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [e1, e2, e3]
        dsimp only [el] at h1 h2
        linarith only [hsum_cross, h1, h2, he_diff_lt, he_sub]
      -- First exclude a past crossing: probLt Q (v (j+2)) (v (j-1)) = 0
      have hno_past : ¬ 0 < probLt Q (el (j + 2) (by omega)) (el (j - 1) (by omega)) := by
        intro hpast
        let u : ℝ := probLt Q (el (j + 2) (by omega)) (el (j - 1) (by omega))
        have hu_le : u ≤ (a : ℝ) :=
          hv ⟨j - 1, by omega⟩ ⟨j + 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        have hin_past : IsIncomp (el (j - 1) (by omega)) (el (j + 2) (by omega)) := by
          have hne : el (j - 1) (by omega) ≠ el (j + 2) (by omega) :=
            v.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
          rcases Window.majority_cases cert hne hu_le with hlt | hin
          · exfalso
            have h0 := probLt_of_ge Q hlt.le
            linarith only [hpast, h0]
          · exact hin
        -- Dual crossing window (w₀, w₁, w₂, w₃) = (v_{j+2}, v_{j+1}, v_j, v_{j-1})
        let w₀ : Qᵒᵈ := OrderDual.toDual (el (j + 2) (by omega))
        let w₁ : Qᵒᵈ := OrderDual.toDual (el (j + 1) (by omega))
        let w₂ : Qᵒᵈ := OrderDual.toDual (el j (by omega))
        let w₃ : Qᵒᵈ := OrderDual.toDual (el (j - 1) (by omega))
        let incD : ℝ := pair_p Q (el (j + 2) (by omega)) (el (j + 3) (by omega))
        have e0_el : el (j - 1 + 1) (by omega) = el j (by omega) := by
          dsimp only [el]; congr 1; exact Fin.ext (by dsimp only; omega)
        have hH_dual : CrossingWindow a w₀ w₁ w₂ w₃ incD :=
          { first_lt_third := hwj.outer
            second_lt_fourth := hw_prev.outer
            first_incomp := ⟨hwj.right.1, hwj.right.2⟩
            middle_incomp := ⟨hwj.left.1, hwj.left.2⟩
            outer_incomp := ⟨hin_past.1, hin_past.2⟩
            incoming_le := hp_le (j + 2) (by omega)
            first_le := by
              change probLt Qᵒᵈ w₁ w₀ ≤ (a : ℝ)
              rw [probLt_dual]
              exact hp_le (j + 1) (by omega)
            middle_le := by
              change probLt Qᵒᵈ w₂ w₁ ≤ (a : ℝ)
              rw [probLt_dual]
              exact hp_le j (by omega)
            last_le := by
              change probLt Qᵒᵈ w₃ w₂ ≤ (a : ℝ)
              rw [probLt_dual]
              exact hv ⟨j - 1, by omega⟩ ⟨j, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) }
        have hdrop_dual : crossingDrop w₀ w₁ w₂ w₃ incD < -Δ₀ := by
          have hd := crossingDrop_dual (el (j - 1) (by omega)) (el j (by omega))
            (el (j + 1) (by omega)) (el (j + 2) (by omega)) (el (j + 3) (by omega))
          have hd' : crossingDrop w₀ w₁ w₂ w₃ incD =
              crossingDrop (el j (by omega)) (el (j + 1) (by omega))
                (el (j + 2) (by omega)) (el (j + 3) (by omega)) (pAt (j - 1) (by omega)) := by
            dsimp only [pair_p] at hd
            dsimp only [w₀, w₁, w₂, w₃, incD, pAt, pair_p]
            simpa only [e0_el] using hd
          linarith only [hd', hdrop_lt]
        have hminD : ∀ x y : Qᵒᵈ, min (probLt Qᵒᵈ x y) (probLt Qᵒᵈ y x) ≤ (a : ℝ) :=
          crossing_minority_dual hbound
        have hd2_lt : dAt (j + 2) (by omega) <
            M - K_r a + δAt (j + 1) (by omega) - δAt (j + 2) (by omega) := by
          dsimp only [eAt, δAt] at he2_lt ⊢
          simp only [show j + 2 - 1 = j + 1 by omega] at he2_lt
          linarith only [he2_lt]
        have hspan_past : meanRank Qᵒᵈ w₃ - meanRank Qᵒᵈ w₀ =
            3 + dAt (j + 2) (by omega) - dAt (j - 1) (by omega) := by
          change meanRank Qᵒᵈ (OrderDual.toDual (el (j - 1) (by omega))) -
            meanRank Qᵒᵈ (OrderDual.toDual (el (j + 2) (by omega))) = _
          rw [meanRank_sub_dual (el (j + 2) (by omega)) (el (j - 1) (by omega))]
          have hs := hspan_d (j - 1) (j + 2) (by omega) (by omega)
          have hc : ((j + 2 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ) = 3 := by
            have h1 : (j - 1 : ℕ) + 3 = j + 2 := by omega
            have h2 : ((j - 1 : ℕ) : ℝ) + 3 = ((j + 2 : ℕ) : ℝ) := by exact_mod_cast h1
            linarith
          linarith only [hs, hc]
        have hu_dual : pair_p Qᵒᵈ w₀ w₃ = u := by
          change probLt Qᵒᵈ w₃ w₀ = u
          rw [probLt_dual]
        have hbudget_sum (B : CrossingBudget a w₀ w₁ w₂ w₃ incD Δ₀) :
            2 * (δAt j (by omega) + δAt (j + 1) (by omega)) +
              δAt (j - 1) (by omega) + δAt (j + 2) (by omega) + Δ₀ + crossingZ w₀ w₁ w₂ <
              crossingD a w₀ w₃ := by
          have hb := B.drop_bound.trans_le (B.upper.trans (min_le_left _ _))
          have e1 : pair_p Qᵒᵈ w₀ w₁ = pAt (j + 1) (by omega) := by
            change probLt Qᵒᵈ w₁ w₀ = _; rw [probLt_dual]
          have e2 : pair_p Qᵒᵈ w₁ w₂ = pAt j (by omega) := by
            change probLt Qᵒᵈ w₂ w₁ = _; rw [probLt_dual]
          have e3 : pair_p Qᵒᵈ w₂ w₃ = pAt (j - 1) (by omega) := by
            change probLt Qᵒᵈ w₃ w₂ = probLt Q (el (j - 1 + 1) (by omega)) (el (j - 1) (by omega))
            rw [probLt_dual, e0_el]
          have e4 : incD = pAt (j + 2) (by omega) := rfl
          rw [e1, e2, e3, e4] at hb
          dsimp only [δAt]
          linarith only [hb]
        rcases hW_prev with hW1 | hW2
        · obtain ⟨B, hspanI⟩ := crossing_typeI facts cert hminD hH_dual hΔ₀ hdrop_dual
          have hbud := hbudget_sum B
          have hu_rev : u ≤ pAt (j - 1) (by omega) * sAt (j - 1) (by omega) := by
            have h := Window.intervening_reversal hw_prev.left
              (fun L => rankOf L (el (j + 2) (by omega)) < rankOf L (el (j - 1) (by omega)))
              (fun L hL => ⟨rankOf_strictMono L hwj.outer, hL⟩)
            dsimp only [pAt, sAt]
            rwa [e0_el]
          have hs_ge : u / (a : ℝ) ≤ sAt (j - 1) (by omega) := by
            rw [div_le_iff₀ ha_pos]
            have hps : pAt (j - 1) (by omega) * sAt (j - 1) (by omega) ≤
                (a : ℝ) * sAt (j - 1) (by omega) :=
              mul_le_mul_of_nonneg_right (hp_le (j - 1) (by omega)) (edge_s_range _ _).1
            linarith only [hu_rev, hps]
          have hreb := Propagation.rebate_lower_of_ratio cert hs_ge
          rw [hu_dual] at hspanI
          have hδj := hδ_nonneg j (by omega)
          have hδ1 := hδ_nonneg (j + 1) (by omega)
          have hδ2 := hδ_nonneg (j + 2) (by omega)
          linarith only [hspan_past, hspanI, hW1, hd2_lt, hreb, hbud, hΔ₀, hδj, hδ1, hδ2]
        · obtain ⟨B, hspanII⟩ := crossing_typeII facts cert hminD hH_dual hΔ₀ hdrop_dual
          have hbud := hbudget_sum B
          have hδj := hδ_nonneg j (by omega)
          have hδ1 := hδ_nonneg (j + 1) (by omega)
          have hδm := hδ_nonneg (j - 1) (by omega)
          have hδ2 := hδ_nonneg (j + 2) (by omega)
          linarith only [hspan_past, hspanII, hW2, hd2_lt, hbud, hΔ₀, hδj, hδ1, hδm, hδ2]
      -- Hence the future crossing probability is strictly positive!
      have hfut : 0 < probLt Q (el (j + 3) (by omega)) (el j (by omega)) :=
        hcross_pos.resolve_left hno_past
      have hin_fut : IsIncomp (el j (by omega)) (el (j + 3) (by omega)) := by
        have hne : el j (by omega) ≠ el (j + 3) (by omega) :=
          v.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
        have hu_le : probLt Q (el (j + 3) (by omega)) (el j (by omega)) ≤ (a : ℝ) :=
          hv ⟨j, by omega⟩ ⟨j + 3, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        rcases Window.majority_cases cert hne hu_le with hlt | hin
        · exfalso
          have h0 := probLt_of_ge Q hlt.le
          linarith only [hfut, h0]
        · exact hin
      have hH_fut : CrossingWindow a (el j (by omega)) (el (j + 1) (by omega))
          (el (j + 2) (by omega)) (el (j + 3) (by omega)) (pAt (j - 1) (by omega)) :=
        { first_lt_third := hwj.outer
          second_lt_fourth := hwj1.outer
          first_incomp := hwj.left
          middle_incomp := hwj.right
          outer_incomp := hin_fut
          incoming_le := hp_le (j - 1) (by omega)
          first_le := hp_le j (by omega)
          middle_le := hp_le (j + 1) (by omega)
          last_le := hp_le (j + 2) (by omega) }
      obtain ⟨B, hspanI⟩ := crossing_typeI facts cert hbound hH_fut hΔ₀ hdrop_lt
      have hcons := Crossing.consequences cert hH_fut hΔ₀ B
      have hbud : 2 * (δAt j (by omega) + δAt (j + 1) (by omega)) +
          δAt (j - 1) (by omega) + δAt (j + 2) (by omega) + Δ₀ +
          crossingZ (el j (by omega)) (el (j + 1) (by omega)) (el (j + 2) (by omega)) <
          crossingD a (el j (by omega)) (el (j + 3) (by omega)) := by
        have hb := B.drop_bound.trans_le (B.upper.trans (min_le_left _ _))
        dsimp only [δAt, pAt, pair_p] at hb ⊢
        linarith only [hb]
      have hZ_nonneg : 0 ≤ crossingZ (el j (by omega)) (el (j + 1) (by omega))
          (el (j + 2) (by omega)) :=
        le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (Crossing.longGap_le_surplus hwj.outer hwj.left hwj.right)
      -- 1) Restore e_{j+3} ≥ M - K
      have he3 : M - K_r a ≤ eAt (j + 3) (by omega) (by omega) := by
        have hk : 0 < k_r a := cert.k_range.1
        have hlam : 0 < lam_r a := Crossing.lambda_pos cert
        have hmax0 : 0 ≤ max (U_r a - pair_p Q (el j (by omega)) (el (j + 3) (by omega))) 0 :=
          le_max_right _ _
        have hDZ : crossingD a (el j (by omega)) (el (j + 3) (by omega)) -
            crossingZ (el j (by omega)) (el (j + 1) (by omega)) (el (j + 2) (by omega)) <
            meanRank Q (el (j + 3) (by omega)) - meanRank Q (el j (by omega)) - 3 := by
          linarith only [hspanI, hk, mul_nonneg hlam.le hmax0]
        have hs3 := hspan_d j (j + 3) (by omega) (by omega)
        have hc3 : ((j + 3 : ℕ) : ℝ) - (j : ℝ) = 3 := by push_cast; ring
        have hδj := hδ_nonneg j (by omega)
        have hδ1 := hδ_nonneg (j + 1) (by omega)
        have hδm := hδ_nonneg (j - 1) (by omega)
        have hδ3 := hδ_nonneg (j + 3) (by omega)
        have he3_eq : eAt (j + 3) (by omega) (by omega) - eAt j hj0 (by omega) =
            meanRank Q (el (j + 3) (by omega)) - meanRank Q (el j (by omega)) - 3 +
              δAt (j - 1) (by omega) + δAt (j + 3) (by omega) -
              δAt j (by omega) - δAt (j + 2) (by omega) := by
          dsimp only [eAt, δAt, pAt]
          simp only [show j + 3 - 1 = j + 2 by omega]
          linarith only [hs3, hc3]
        dsimp only [Δ₀] at hbud ⊢
        linarith only [he3_eq, hDZ, hbud, hδj, hδ1, hδm, hδ3, hej]
      -- 2) Recover second alternative of W(j+2): M - K - dmax ≤ d_{j+2}
      have hWj2 : BackBound (j + 2) (by omega) := by
        right
        let x := el j (by omega)
        let y := el (j + 3) (by omega)
        let u := pair_p Q x y
        let β := pair_beta Q x y
        let D := crossingD a x y
        have hδj := hδ_nonneg j (by omega)
        have hδ1 := hδ_nonneg (j + 1) (by omega)
        have hδm := hδ_nonneg (j - 1) (by omega)
        have hδ2 := hδ_nonneg (j + 2) (by omega)
        have h2δ : 2 * δAt j (by omega) < D := by
          change 2 * δAt j (by omega) < crossingD a (el j (by omega)) (el (j + 3) (by omega))
          linarith only [hbud, hδ1, hδm, hδ2, hΔ₀, hZ_nonneg]
        have hD_lt : D < 4 * U_r a := hcons.2.2.2.2.1
        have hs3 := hspan_d j (j + 3) (by omega) (by omega)
        have hc3 : ((j + 3 : ℕ) : ℝ) - (j : ℝ) = 3 := by push_cast; ring
        have hspan_hi : meanRank Q y - meanRank Q x ≤ 3 + K_r a + δAt j (by omega) := by
          linarith only [hs3, hc3, hd_le_M (j + 3) (by omega), hdj]
        have hspan_lt4 : meanRank Q y - meanRank Q x < 4 := by
          linarith only [hspan_hi, h2δ, hD_lt, cert.forward_span]
        have hu_lt : probLt Q y x < 1 / 9 := hcons.2.2.1.trans cert.cutoff_range.2.2
        have hr4 : u / β < 4 := by
          change probLt Q y x / probAdj Q x y < 4
          rw [probAdj_symm hin_fut]
          exact pivot_gap_ratio_lt_four facts hin_fut hu_lt hspan_lt4
        have hw_nonneg : 0 ≤ u - β := by
          have hle : β ≤ u := (probAdj_symm hin_fut).le.trans (probAdj_le_probLt Q y x)
          linarith only [hle]
        have hfib := fiber_span facts hin_fut
        have hL0 : 0 ≤ L_star x y := L_star_nonneg x y
        have hβ0 : 0 ≤ β := (pair_beta_pos hin_fut).le
        have hDeq := crossingD_eq a x y
        have hfb_le : (21 : ℝ) / 4 * D - δAt j (by omega) ≤ forwardBudget a := by
          unfold forwardBudget
          have h5w : 0 ≤ (5 - u / β) * (u - β) := mul_nonneg (by linarith only [hr4]) hw_nonneg
          have hβL : 0 ≤ β * L_star x y := mul_nonneg hβ0 hL0
          change 9 / 2 - 21 * u + β * L_star x y + (31 / 2 - u / β) * (u - β) ≤
            meanRank Q y - meanRank Q x at hfib
          change D = 4 * (U_r a - u) + 2 * (u - β) at hDeq
          linarith only [hfib, hspan_hi, hDeq, h5w, hβL]
        have hD_sub : D - 2 * δAt j (by omega) ≤ dmax_r a := by
          unfold dmax_r
          linarith only [hfb_le, hδj]
        -- Connect d_{j+2} - d_j to D using crossingZ_span and B.upper
        have hzsp := crossingZ_span (el j (by omega)) (el (j + 1) (by omega))
          (el (j + 2) (by omega))
        have hs2 := hspan_d j (j + 2) (by omega) (by omega)
        have hc2 : ((j + 2 : ℕ) : ℝ) - (j : ℝ) = 2 := by push_cast; ring
        have hB_D : 2 * (3 * (a : ℝ) - 1 + blockMass (el j (by omega)) (el (j + 1) (by omega))
            (el (j + 2) (by omega))) ≤ D := B.upper.trans (min_le_left _ _)
        dsimp only [pair_p] at hzsp
        dsimp only [δAt, pAt, pair_p] at hdj hD_sub hδ1 ⊢
        linarith only [hzsp, hs2, hc2, hB_D, hZ_nonneg, hδ1, hdj, hD_sub]
      have hwj2 : IsDWindow Q (el (j + 2) (by omega)) (el (j + 3) (by omega))
          (el (j + 4) (by omega)) := force_at (j + 2) (by omega) hwj1.right hWj2
      refine ⟨?_, ?_, he3⟩
      · simpa only [show j + 3 - 1 = j + 2 by omega] using hwj2
      · simpa only [show j + 3 - 1 = j + 2 by omega] using hWj2
  -- Downward strong induction on `N - j` reaches `C_{10}` and derives False
  have hcontra_prop : ∀ k j (hj0 : 1 ≤ j) (hj1 : j + 1 < N), N - j = k → Inv j hj0 hj1 → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hj0 hj1 hk hinv
      by_cases hjhi : j < N - 10
      · rcases hstep j hj0 hjhi hinv with h2 | h3
        · exact ih (N - (j + 2)) (by omega) (j + 2) (by omega) (by omega) rfl h2
        · exact ih (N - (j + 3)) (by omega) (j + 3) (by omega) (by omega) rfl h3
      · have hge' : Fintype.card Q - 10 ≤ j := by
          change N - 10 ≤ j
          omega
        exact (hpad_hi ⟨j, by omega⟩ hge').2 (el (j - 1) (by omega)) hinv.1.left
  exact hcontra_prop (N - (i₀.val + 1)) (i₀.val + 1) (by omega) (by omega) rfl hbase

/-- Main Theorem for any certified threshold `a` (covering both `1429/5000` and `28581/100000`). -/
theorem main_theorem_of_cert (a : ℚ) (cert : NumericCertStmt a) :
    ClassicalOrderPolytopeFacts → BalanceBoundStmt a := by
  intro facts P _ _ _ hnt
  by_contra hcontra
  have hmin : ∀ x y : P, min (probLt P x y) (probLt P y x) ≤ (a : ℝ) := fun x y =>
    le_of_not_gt fun h => hcontra ⟨x, y, h⟩
  have ⟨ha_pos, ha_lt, _⟩ := Window.parameter_bounds cert
  have hbound : ∀ x y : PadPoset P, min (probLt (PadPoset P) x y) (probLt (PadPoset P) y x) ≤ (a : ℝ) :=
    pad_minority_bound ha_pos.le hmin
  let v := majorityOrder ha_lt hbound
  have hv : ∀ i j : Fin (Fintype.card (PadPoset P)), i < j → probLt (PadPoset P) (v j) (v i) ≤ (a : ℝ) :=
    fun i j hij => (majorityOrder_spec ha_lt hbound i j hij).1
  exact propagation_contradiction facts a cert hbound (pad_notTotal hnt) v hv
    (by rw [Propagation.padPoset_card]; omega)
    (fun i hi => ((pad_displacements ha_lt v hv i).1 hi).2)
    (fun i hi => by
      obtain ⟨t, ht, h0⟩ := (pad_displacements ha_lt v hv i).2 hi
      exact ⟨h0, fun x => by rw [ht]; exact Propagation.not_incomp_padTop x t⟩)

theorem main_theorem_28581 : MainTheorem28581Stmt :=
  main_theorem_of_cert (28581 / 100000) numericCert_28581

theorem main_theorem_1429 : MainTheorem1429Stmt :=
  main_theorem_of_cert (1429 / 5000) numericCert_1429

theorem main_theorem_two_sevenths : MainTheoremTwoSeventhsStmt := by
  intro facts P _ _ _ hnt
  obtain ⟨x, y, hxy⟩ := main_theorem_28581 facts P hnt
  refine ⟨x, y, lt_trans ?_ hxy⟩
  have hq : ((2 / 7 : ℚ) : ℝ) < ((28581 / 100000 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr twoSevenths_lt_28581
  simpa using hq

end PosetBalance
