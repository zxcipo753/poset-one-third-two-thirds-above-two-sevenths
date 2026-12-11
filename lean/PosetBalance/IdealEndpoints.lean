module
public import PosetBalance.SpecGate
public import PosetBalance.PosetBasics

@[expose] public section

namespace PosetBalance

open scoped BigOperators
open Finset

section IdealEndpoints

variable {R : Type} [PartialOrder R] [Fintype R] [DecidableEq R]

private noncomputable def idealCountAt (I : Finset R) (k : Fin (Fintype.card R)) : ℕ :=
  (univ.filter (fun L : LinearExt R => L.toEquiv k ∈ I)).card

private theorem idealCountAt_step {I : Finset R} (hI : IsIdeal I)
    (k : Fin (Fintype.card R)) (hk : k.val + 1 < Fintype.card R) :
    idealCountAt I ⟨k.val + 1, hk⟩ ≤ idealCountAt I k := by
  classical
  let k' : Fin (Fintype.card R) := ⟨k.val + 1, hk⟩
  let Sboth := univ.filter (fun L : LinearExt R => L.toEquiv k ∈ I ∧ L.toEquiv k' ∈ I)
  let A := univ.filter (fun L : LinearExt R => L.toEquiv k ∈ I ∧ L.toEquiv k' ∉ I)
  let B := univ.filter (fun L : LinearExt R => L.toEquiv k ∉ I ∧ L.toEquiv k' ∈ I)
  have hdisjA : Disjoint Sboth A := by
    rw [Finset.disjoint_left]
    intro L h1 h2
    exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
  have hdisjB : Disjoint Sboth B := by
    rw [Finset.disjoint_left]
    intro L h1 h2
    exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
  have hAeq : univ.filter (fun L : LinearExt R => L.toEquiv k ∈ I) = Sboth ∪ A := by
    ext L
    simp only [Sboth, A, mem_union, mem_filter, mem_univ, true_and]
    tauto
  have hBeq : univ.filter (fun L : LinearExt R => L.toEquiv k' ∈ I) = Sboth ∪ B := by
    ext L
    simp only [Sboth, B, mem_union, mem_filter, mem_univ, true_and]
    tauto
  have hcardA : idealCountAt I k = Sboth.card + A.card := by
    unfold idealCountAt
    rw [hAeq, Finset.card_union_of_disjoint hdisjA]
  have hcardB : idealCountAt I k' = Sboth.card + B.card := by
    unfold idealCountAt
    rw [hBeq, Finset.card_union_of_disjoint hdisjB]
  have hBA : B.card ≤ A.card := by
    let swapL (L : LinearExt R) : LinearExt R :=
      if h : IsIncomp (L.toEquiv k) (L.toEquiv k') then
        L.swapAt h (by
          change (L.toEquiv.symm (L.toEquiv k')).val = (L.toEquiv.symm (L.toEquiv k)).val + 1
          simp [k'])
      else L
    have hincomp : ∀ L ∈ B, IsIncomp (L.toEquiv k) (L.toEquiv k') := by
      intro L hL
      have hBmem := (mem_filter.mp hL).2
      refine ⟨fun hle => hBmem.1 (hI hBmem.2 hle), fun hle => ?_⟩
      have hm := L.mono (L.toEquiv k') (L.toEquiv k) hle
      simp only [Equiv.symm_apply_apply] at hm
      exact Nat.not_succ_le_self k.val hm
    have hswap_apply : ∀ L ∈ B,
        (swapL L).toEquiv = L.toEquiv.trans (Equiv.swap (L.toEquiv k) (L.toEquiv k')) := by
      intro L hL
      simp only [swapL, hincomp L hL, dite_true, LinearExt.swapAt]
    apply Finset.card_le_card_of_injOn swapL
    · intro L hL
      have hBmem := (mem_filter.mp hL).2
      have hsw := hswap_apply L hL
      simp only [A, mem_coe, mem_filter, mem_univ, true_and]
      rw [hsw]
      simp [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, hBmem.1, hBmem.2]
    · intro L₁ hL₁ L₂ hL₂ heq
      have h1 := hswap_apply L₁ hL₁
      have h2 := hswap_apply L₂ hL₂
      have heqE : (swapL L₁).toEquiv = (swapL L₂).toEquiv := congrArg LinearExt.toEquiv heq
      rw [h1, h2] at heqE
      have hk_eq : L₁.toEquiv k' = L₂.toEquiv k' := by
        have h := Equiv.congr_fun heqE k
        simpa [Equiv.trans_apply, Equiv.swap_apply_left] using h
      have hk'_eq : L₁.toEquiv k = L₂.toEquiv k := by
        have h := Equiv.congr_fun heqE k'
        simpa [Equiv.trans_apply, Equiv.swap_apply_right] using h
      apply LinearExt.ext R
      apply Equiv.ext
      intro j
      have hj := Equiv.congr_fun heqE j
      simp only [Equiv.trans_apply] at hj
      rw [hk'_eq, hk_eq] at hj
      exact (Equiv.swap (L₂.toEquiv k) (L₂.toEquiv k')).injective hj
  show idealCountAt I k' ≤ idealCountAt I k
  omega

private theorem idealCountAt_antitone {I : Finset R} (hI : IsIdeal I)
    {i j : Fin (Fintype.card R)} (hij : i ≤ j) :
    idealCountAt I j ≤ idealCountAt I i := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.val = i.val + d := Nat.exists_eq_add_of_le hij
  induction d generalizing j with
  | zero =>
    have hj : j = i := Fin.ext (by omega)
    rw [hj]
  | succ d ih =>
    have hlt : i.val + d < Fintype.card R := by omega
    let m : Fin (Fintype.card R) := ⟨i.val + d, hlt⟩
    have hmval : m.val = i.val + d := rfl
    have hstep := idealCountAt_step hI m (by omega)
    have hjeq : (⟨m.val + 1, by omega⟩ : Fin (Fintype.card R)) = j := Fin.ext (by change m.val + 1 = j.val; omega)
    rw [hjeq] at hstep
    exact hstep.trans (ih (by change i.val ≤ m.val; omega) hmval)

private theorem sum_idealCountAt (I : Finset R) :
    ∑ k : Fin (Fintype.card R), idealCountAt I k = extCount R * I.card := by
  unfold idealCountAt extCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner (L : LinearExt R) :
      (∑ k : Fin (Fintype.card R), if L.toEquiv k ∈ I then (1 : ℕ) else 0) = I.card := by
    rw [← Finset.card_filter]
    exact Finset.card_equiv L.toEquiv
      (s := univ.filter (fun k : Fin (Fintype.card R) => L.toEquiv k ∈ I))
      (t := I)
      (fun k => by simp)
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Proof of `ClassicalOrderPolytopeFacts.ideal_endpoints` by adjacent-swap injection. -/
theorem ideal_endpoints_proved :
    ∀ (R : Type) [PartialOrder R] [Fintype R] [DecidableEq R] [Nonempty R]
      (I : Finset R), IsIdeal I →
      (I.card : ℝ) / (Fintype.card R : ℝ) ≤
        probEvent R (fun L => L.toEquiv ⟨0, Fintype.card_pos⟩ ∈ I) ∧
      probEvent R (fun L => L.toEquiv
        ⟨Fintype.card R - 1, Nat.sub_lt Fintype.card_pos (by decide)⟩ ∈ I) ≤
        (I.card : ℝ) / (Fintype.card R : ℝ) := by
  intro R _ _ _ _ I hI
  let first : Fin (Fintype.card R) := ⟨0, Fintype.card_pos⟩
  let last : Fin (Fintype.card R) := ⟨Fintype.card R - 1, Nat.sub_lt Fintype.card_pos (by decide)⟩
  have hsum := sum_idealCountAt I
  have hupper : extCount R * I.card ≤ Fintype.card R * idealCountAt I first := by
    rw [← hsum]
    calc
      ∑ k : Fin (Fintype.card R), idealCountAt I k
          ≤ ∑ _k : Fin (Fintype.card R), idealCountAt I first :=
        Finset.sum_le_sum (fun k _ => idealCountAt_antitone hI (Nat.zero_le k.val))
      _ = Fintype.card R * idealCountAt I first := by
        simp [Finset.sum_const, smul_eq_mul]
  have hlower : Fintype.card R * idealCountAt I last ≤ extCount R * I.card := by
    rw [← hsum]
    calc
      Fintype.card R * idealCountAt I last
          = ∑ _k : Fin (Fintype.card R), idealCountAt I last := by
        simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ k : Fin (Fintype.card R), idealCountAt I k :=
        Finset.sum_le_sum (fun k _ => idealCountAt_antitone hI (by
          change k.val ≤ Fintype.card R - 1
          have := k.isLt
          omega))
  have hn_pos : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos (α := R)
  have he_pos : (0 : ℝ) < (extCount R : ℝ) := by exact_mod_cast extCount_pos R
  have hupperR : (extCount R : ℝ) * (I.card : ℝ) ≤
      (Fintype.card R : ℝ) * (idealCountAt I first : ℝ) := by exact_mod_cast hupper
  have hlowerR : (Fintype.card R : ℝ) * (idealCountAt I last : ℝ) ≤
      (extCount R : ℝ) * (I.card : ℝ) := by exact_mod_cast hlower
  constructor
  · change (I.card : ℝ) / (Fintype.card R : ℝ) ≤ (idealCountAt I first : ℝ) / (extCount R : ℝ)
    rw [div_le_div_iff₀ hn_pos he_pos]
    linarith
  · change (idealCountAt I last : ℝ) / (extCount R : ℝ) ≤ (I.card : ℝ) / (Fintype.card R : ℝ)
    rw [div_le_div_iff₀ he_pos hn_pos]
    linarith

end IdealEndpoints

end PosetBalance
