module
public import PosetBalance.SpecGate

@[expose] public section

namespace PosetBalance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem diagrams70_verified : Diagrams70Stmt := by
  unfold Diagrams70Stmt
  decide

namespace YoungDiag4

theorem mem_subdiags {b d : YoungDiag4} :
    b ∈ d.subdiags ↔ b.r0 ≤ d.r0 ∧ b.r1 ≤ d.r1 ∧ b.r2 ≤ d.r2 ∧ b.r3 ≤ d.r3 := by
  simp [subdiags]

theorem subdiags_mono {b d : YoungDiag4} (h : b ∈ d.subdiags) : b.subdiags ⊆ d.subdiags := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := mem_subdiags.mp h
  intro c hc
  obtain ⟨k₀, k₁, k₂, k₃⟩ := mem_subdiags.mp hc
  exact mem_subdiags.mpr ⟨k₀.trans h₀, k₁.trans h₁, k₂.trans h₂, k₃.trans h₃⟩

theorem shortCount_eq_card_filter (d : YoungDiag4) :
    d.shortCount = (d.subdiags.filter (fun b => b.height < 3)).card := by
  have h := Finset.card_filter_add_card_filter_not (s := d.subdiags) (fun b => 3 ≤ b.height)
  simp only [not_le] at h
  unfold shortCount tallCount
  omega

theorem twoLoss_nonneg (d : YoungDiag4) : 0 ≤ d.twoLoss := (diagrams70_verified.2.1 d).1

theorem twoLoss_of_short (d : YoungDiag4) (h : d.height < 3) : 2 ≤ d.twoLoss :=
  (diagrams70_verified.2.1 d).2.1 h

theorem height_counts (d : YoungDiag4) :
    5 * (2 - d.twoLoss) ≤ 2 * (d.tallCount : ℤ) ∧
    9 * (2 - d.twoLoss) ≤ 2 * (d.shortCount : ℤ) := (diagrams70_verified.2.1 d).2.2

set_option maxRecDepth 16384 in
theorem height_ge_three_iff (d : YoungDiag4) : 3 ≤ d.height ↔ 0 < d.r2.val := by
  revert d
  decide

def clipRow (n : ℕ) : Fin 5 := ⟨min n 4, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem clipRow_mono {i j : ℕ} (h : i ≤ j) : clipRow i ≤ clipRow j :=
  min_le_min h le_rfl

/-- Intersection with the first four rows and columns of a Mathlib Young diagram. -/
noncomputable def clip (d : YoungDiagram) : YoungDiag4 where
  r0 := clipRow (d.rowLen 0)
  r1 := clipRow (d.rowLen 1)
  r2 := clipRow (d.rowLen 2)
  r3 := clipRow (d.rowLen 3)
  h01 := clipRow_mono (d.rowLen_anti 0 1 (by decide))
  h12 := clipRow_mono (d.rowLen_anti 1 2 (by decide))
  h23 := clipRow_mono (d.rowLen_anti 2 3 (by decide))

def rowWidth (d : YoungDiag4) (i : Fin 4) : ℕ := ![d.r0.val, d.r1.val, d.r2.val, d.r3.val] i

theorem rowWidth_clip (d : YoungDiagram) (i : Fin 4) :
    (clip d).rowWidth i = min (d.rowLen i.val) 4 := by
  fin_cases i <;> rfl

theorem mem_clip_iff (d : YoungDiagram) (i j : Fin 4) :
    j.val < (clip d).rowWidth i ↔ (i.val, j.val) ∈ d := by
  rw [rowWidth_clip, lt_min_iff, YoungDiagram.mem_iff_lt_rowLen]
  exact and_iff_left j.isLt

theorem clip_tall_iff (d : YoungDiagram) : 3 ≤ (clip d).height ↔ (2, 0) ∈ d := by
  rw [height_ge_three_iff, YoungDiagram.mem_iff_lt_rowLen]
  change 0 < min (d.rowLen 2) 4 ↔ 0 < d.rowLen 2
  exact lt_min_iff.trans (and_iff_left (by decide))

theorem clip_mono {b d : YoungDiagram} (h : b ≤ d) : clip b ∈ (clip d).subdiags := by
  have row (i : ℕ) : b.rowLen i ≤ d.rowLen i := by
    by_contra! hh
    exact (lt_irrefl (d.rowLen i))
      (YoungDiagram.mem_iff_lt_rowLen.mp (h (YoungDiagram.mem_iff_lt_rowLen.mpr hh)))
  exact mem_subdiags.mpr ⟨clipRow_mono (row 0), clipRow_mono (row 1),
    clipRow_mono (row 2), clipRow_mono (row 3)⟩

/-- A nonempty shape extending beyond the square has a strictly negative summand in twice the loss. -/
theorem omitted_summand_neg {h w : ℕ} (hh : 0 < h) (hw : 0 < w) (hout : 4 < h ∨ 4 < w) :
    11 - 2 * (h : ℤ) - 2 * (w : ℤ) < 0 := by omega

end YoungDiag4
end PosetBalance
