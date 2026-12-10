module
public import PosetBalance.PosetBasics
public import PosetBalance.YoungDiagrams
public import PosetBalance.PairTails

@[expose] public section

namespace PosetBalance

open Finset
open scoped BigOperators

variable {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]

def IsBase (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (x y : P) (L : LinearExt P) : Prop :=
  rankOf L x = rankOf L y + 1

abbrev Bases (x y : P) := {L : LinearExt P // IsBase P x y L}

def InFiberDomain (x y : P) (K : LinearExt P) : Prop :=
  IsBase P x y K ∨ rankOf K x < rankOf K y

instance (x y : P) (L : LinearExt P) : Decidable (IsBase P x y L) :=
  inferInstanceAs (Decidable (_ = _))
instance (x y : P) (L : LinearExt P) : Decidable (InFiberDomain x y L) :=
  inferInstanceAs (Decidable (_ ∨ _))

def atRank (L : LinearExt P) (k : ℕ) (hk : k < Fintype.card P) : P := L.toEquiv ⟨k,hk⟩

@[simp] theorem rank_atRank (L : LinearExt P) (k : ℕ) (hk : k < Fintype.card P) :
    rankOf L (atRank L k hk) = k := congrArg Fin.val (L.toEquiv.symm_apply_apply _)

def sortedLeft (K : LinearExt P) (x y z : P) : Prop := rankOf K z < rankOf K x ∨ z ≤ y

theorem sortedLeft_ideal (K : LinearExt P) (x y : P) {a b : P} (h : a ≤ b) (hb : sortedLeft K x y b) :
    sortedLeft K x y a :=
  hb.elim (fun e => Or.inl (lt_of_le_of_lt (show rankOf K a ≤ rankOf K b from K.mono _ _ h) e))
    (fun e => Or.inr (h.trans e))

noncomputable def sortKey (K : LinearExt P) (x y z : P) : ℕ := by
  classical
  exact if sortedLeft K x y z then rankOf K z else Fintype.card P + rankOf K z

noncomputable def stableSort (K : LinearExt P) (x y : P) : LinearExt P := by
  classical
  refine LinearExt.ofKey (sortKey K x y) ?_ ?_
  · intro a b h
    have ha := rankOf_lt_card K a
    have hb := rankOf_lt_card K b
    apply rankOf_injective K
    unfold sortKey at h
    split at h <;> split at h <;> omega
  · intro a b hab
    have ha := rankOf_lt_card K a
    have hk := rankOf_strictMono K hab
    by_cases h₁ : sortedLeft K x y a
    · by_cases h₂ : sortedLeft K x y b
      · simpa [sortKey,h₁,h₂] using hk
      · simpa [sortKey,h₁,h₂] using ha.trans_le (Nat.le_add_right (Fintype.card P) (rankOf K b))
    · have h₂ : ¬ sortedLeft K x y b := fun e => h₁ (sortedLeft_ideal K x y hab.le e)
      simpa [sortKey,h₁,h₂] using hk

theorem sort_before (K : LinearExt P) (x y a b : P) :
    rankOf (stableSort K x y) a < rankOf (stableSort K x y) b ↔
      (sortedLeft K x y a ∧ ¬ sortedLeft K x y b) ∨
      ((sortedLeft K x y a ↔ sortedLeft K x y b) ∧ rankOf K a < rankOf K b) := by
  classical
  have hlt := LinearExt.ofKey_before (sortKey K x y)
    (fun a b h => by
      have ha := rankOf_lt_card K a
      have hb := rankOf_lt_card K b
      by_cases h₁ : sortedLeft K x y a <;> by_cases h₂ : sortedLeft K x y b <;>
        simp only [sortKey, h₁, h₂, ↓reduceIte] at h
      · exact rankOf_injective K h
      · omega
      · omega
      · exact rankOf_injective K (by omega))
    (fun a b hab => by
      have ha := rankOf_lt_card K a
      have hk := rankOf_strictMono K hab
      by_cases h₁ : sortedLeft K x y a
      · by_cases h₂ : sortedLeft K x y b
        · simpa [sortKey, h₁, h₂] using hk
        · simpa [sortKey, h₁, h₂] using ha.trans_le (Nat.le_add_right (Fintype.card P) (rankOf K b))
      · have h₂ : ¬ sortedLeft K x y b := fun e => h₁ (sortedLeft_ideal K x y hab.le e)
        simpa [sortKey, h₁, h₂] using hk) a b
  rw [show rankOf (stableSort K x y) a < rankOf (stableSort K x y) b ↔ sortKey K x y a < sortKey K x y b from hlt]
  have := rankOf_lt_card K a
  have := rankOf_lt_card K b
  by_cases ha : sortedLeft K x y a <;> by_cases hb : sortedLeft K x y b
  all_goals simp [sortKey,ha,hb]
  all_goals omega

theorem sortedLeft_last {x y : P} {K : LinearExt P} (he : InFiberDomain x y K) {z : P}
    (h : sortedLeft K x y z) : rankOf K z ≤ rankOf K y := by
  rcases h with hz | hz
  · rcases he with he | he
    · unfold IsBase at he; omega
    · omega
  · exact K.mono _ _ hz

theorem stableSort_base {x y : P} (h : IsIncomp x y) {K : LinearExt P} (he : InFiberDomain x y K) :
    IsBase P x y (stableSort K x y) := by
  have hx : ¬ sortedLeft K x y x := by simp [sortedLeft,h.1]
  have hy : sortedLeft K x y y := Or.inr le_rfl
  apply (adjacent_iff_no_between ..).2
  refine ⟨(sort_before ..).2 (Or.inl ⟨hy,hx⟩),?_⟩
  intro t ht
  have aa := (sort_before ..).1 ht.1
  have bb := (sort_before ..).1 ht.2
  by_cases hh : sortedLeft K x y t
  · have := sortedLeft_last he hh
    simp [hy,hh] at aa
    omega
  · have hn : ¬ rankOf K t < rankOf K x := fun e => hh (Or.inl e)
    simp [hx,hh] at bb
    omega

/-- The two internally ordered lists are the letters on either side of the cut
in the base. Consecutive movable suffixes/prefixes are selected by the allowed cells. -/
structure SortData (L K : LinearExt P) (x y : P) : Prop where
  left : ∀ t, rankOf L t ≤ rankOf L y ↔ sortedLeft K x y t
  rows : ∀ a b, rankOf L a ≤ rankOf L y → rankOf L b ≤ rankOf L y →
    (rankOf L a < rankOf L b ↔ rankOf K a < rankOf K b)
  cols : ∀ a b, rankOf L y < rankOf L a → rankOf L y < rankOf L b →
    (rankOf L a < rankOf L b ↔ rankOf K a < rankOf K b)

theorem stableSort_data {x y : P} {K : LinearExt P} (he : InFiberDomain x y K) :
    SortData (stableSort K x y) K x y := by
  have hy : sortedLeft K x y y := Or.inr le_rfl
  have side (t) : rankOf (stableSort K x y) t ≤ rankOf (stableSort K x y) y ↔ sortedLeft K x y t := by
    rw [← not_lt,sort_before]
    by_cases ht : sortedLeft K x y t
    · simp [hy,ht,not_lt_of_ge (sortedLeft_last he ht)]
    · simp [hy,ht]
  refine ⟨side,fun a b ha hb => ?_,fun a b ha hb => ?_⟩
  · simp [sort_before,(side a).1 ha,(side b).1 hb]
  · simp [sort_before,mt (side a).2 ha.not_ge,mt (side b).2 hb.not_ge]

theorem SortData.sort_eq {x y : P} {L K : LinearExt P} (h : SortData L K x y) : stableSort K x y = L := by
  apply LinearExt.ext_before
  intro a b
  rw [sort_before, ← h.left a, ← h.left b]
  by_cases ha : rankOf L a ≤ rankOf L y <;> by_cases hb : rankOf L b ≤ rankOf L y
  · simp [ha,hb,h.rows _ _ ha hb]
  · simp [ha,hb]; omega
  · simp [ha,hb]; omega
  · simp [ha,hb,h.cols _ _ (lt_of_not_ge ha) (lt_of_not_ge hb)]

def cellAllowed (L : LinearExt P) (x y : P) (i j : ℕ) : Prop :=
  ∀ a b : P, rankOf L a ≤ rankOf L y → rankOf L x ≤ rankOf L b →
    rankOf L y-rankOf L a ≤ i → rankOf L b-rankOf L x ≤ j →
      a ≤ y ∧ ¬ b ≤ y ∧ ¬ a ≤ b

noncomputable def rectangleDiagram (h w : ℕ) (p : ℕ → ℕ → Prop)
    (closed : ∀ i j k l, k ≤ i → l ≤ j → p i j → p k l) : YoungDiagram := by
  classical
  refine ⟨((range h ×ˢ range w).filter (fun c => p c.1 c.2)), ?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ hle hm
  obtain ⟨hm,hp⟩ := mem_filter.mp hm
  obtain ⟨hh,hw⟩ := mem_product.mp hm
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (hle.1.trans_lt (mem_range.mp hh)),
    mem_range.mpr (hle.2.trans_lt (mem_range.mp hw))⟩,closed i j k l hle.1 hle.2 hp⟩

@[simp] theorem mem_rectangleDiagram (h w : ℕ) (p : ℕ → ℕ → Prop)
    (closed : ∀ i j k l, k ≤ i → l ≤ j → p i j → p k l) (i j : ℕ) :
    (i,j) ∈ rectangleDiagram h w p closed ↔ i < h ∧ j < w ∧ p i j := by
  classical
  change (i, j) ∈ (range h ×ˢ range w).filter (fun c => p c.1 c.2) ↔ _
  simp [and_assoc]

noncomputable def baseDiagram (L : LinearExt P) (x y : P) : YoungDiagram :=
  rectangleDiagram (rankOf L y+1) (Fintype.card P-rankOf L x) (cellAllowed L x y)
    (fun _ _ _ _ hi hj hp a b ha hb h₁ h₂ => hp a b ha hb (h₁.trans hi) (h₂.trans hj))

@[simp] theorem mem_baseDiagram (L : LinearExt P) (x y : P) (i j : ℕ) :
    (i,j) ∈ baseDiagram L x y ↔ i ≤ rankOf L y ∧ j < Fintype.card P-rankOf L x ∧ cellAllowed L x y i j := by
  exact (mem_rectangleDiagram (rankOf L y + 1) (Fintype.card P - rankOf L x)
    (cellAllowed L x y) _ i j).trans (by rw [Nat.lt_succ_iff])

/-- Read the first set in decreasing base rank, the second in increasing base rank. -/
noncomputable def baseRuns (L : LinearExt P) (x y : P) : Finset P × Finset P := by
  classical
  exact (univ.filter (fun a => rankOf L a ≤ rankOf L y ∧
    ∀ t, rankOf L a ≤ rankOf L t → rankOf L t ≤ rankOf L y → t ≤ y),
    univ.filter (fun b => rankOf L x ≤ rankOf L b ∧
    ∀ t, rankOf L x ≤ rankOf L t → rankOf L t ≤ rankOf L b → ¬ t ≤ y))

theorem mem_baseDiagram_runs (L : LinearExt P) (x y a b : P)
    (ha : rankOf L a ≤ rankOf L y) (hb : rankOf L x ≤ rankOf L b) :
    (rankOf L y-rankOf L a, rankOf L b-rankOf L x) ∈ baseDiagram L x y ↔
    a ∈ (baseRuns L x y).1 ∧ b ∈ (baseRuns L x y).2 ∧
      ∀ d e : P, rankOf L a ≤ rankOf L d → rankOf L d ≤ rankOf L y →
        rankOf L x ≤ rankOf L e → rankOf L e ≤ rankOf L b → ¬ d ≤ e := by
  classical
  have hbnd := rankOf_lt_card L b
  simp only [mem_baseDiagram,baseRuns,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨_,_,h⟩
    refine ⟨⟨ha,fun d hd hy => (h d b hy hb (by omega) le_rfl).1⟩,
      ⟨hb,fun e hx he => (h a e ha hx le_rfl (by omega)).2.1⟩,?_⟩
    exact fun d e hd hy hx he => (h d e hy hx (by omega) (by omega)).2.2
  · rintro ⟨⟨_,rows⟩,⟨_,cols⟩,cross⟩
    refine ⟨Nat.sub_le ..,by omega,?_⟩
    intro d e hy hx hi hj
    have hd : rankOf L a ≤ rankOf L d := by omega
    have he : rankOf L e ≤ rankOf L b := by omega
    exact ⟨rows d hd hy,cols e hx he,cross d e hd hy hx he⟩

abbrev Shapes (d : YoungDiagram) := {μ : YoungDiagram // μ ≤ d}

noncomputable instance (d : YoungDiagram) : Fintype (Shapes d) :=
  Fintype.ofInjective (fun μ => (⟨μ.val.cells,mem_powerset.mpr μ.property⟩ : ↥d.cells.powerset))
    (fun _ _ e => Subtype.ext (YoungDiagram.ext (congrArg (fun s : ↥d.cells.powerset => s.val) e)))

section Shuffle
variable {x y : P} {L : LinearExt P} (hb : IsBase P x y L)
variable {μ : YoungDiagram} (hm : μ ≤ baseDiagram L x y)

include hm in
theorem shape_row_bound (i : ℕ) : μ.rowLen i ≤ Fintype.card P-rankOf L x := by
  by_contra! h
  exact (lt_irrefl _) ((mem_baseDiagram ..).1 (hm (YoungDiagram.mem_iff_lt_rowLen.mpr h))).2.1

include hm in
theorem shape_col_bound (j : ℕ) : μ.colLen j ≤ rankOf L y+1 := by
  by_contra! h
  have H := (mem_baseDiagram ..).1 (hm (YoungDiagram.mem_iff_lt_colLen.mpr h))
  omega

def shuffleRank (L : LinearExt P) (x y : P) (μ : YoungDiagram) (z : P) : ℕ :=
  if rankOf L z ≤ rankOf L y then rankOf L z + μ.rowLen (rankOf L y-rankOf L z)
  else rankOf L z - μ.colLen (rankOf L z-rankOf L x)

theorem shuffle_row_lt {a b : P} (ha : rankOf L a < rankOf L b) (hby : rankOf L b ≤ rankOf L y) :
    shuffleRank L x y μ a < shuffleRank L x y μ b := by
  have H := μ.rowLen_anti (rankOf L y-rankOf L b) (rankOf L y-rankOf L a) (by omega)
  simp only [shuffleRank,ha.le.trans hby,hby,↓reduceIte]
  omega

include hm in
theorem shuffle_col_lt {a b : P} (ha : rankOf L a < rankOf L b) (hya : rankOf L y < rankOf L a) :
    shuffleRank L x y μ a < shuffleRank L x y μ b := by
  have H := μ.colLen_anti (rankOf L a-rankOf L x) (rankOf L b-rankOf L x) (by omega)
  have := shape_col_bound hm (rankOf L a-rankOf L x)
  simp only [shuffleRank,hya.not_ge,(hya.trans ha).not_ge,↓reduceIte]
  omega

include hb hm in
theorem shuffle_across {a b : P} (ha : rankOf L a ≤ rankOf L y) (hb' : rankOf L x ≤ rankOf L b) :
    let cell := (rankOf L y-rankOf L a,rankOf L b-rankOf L x)
    (cell ∈ μ → shuffleRank L x y μ b < shuffleRank L x y μ a) ∧
    (cell ∉ μ → shuffleRank L x y μ a < shuffleRank L x y μ b) := by
  have base : rankOf L x = rankOf L y+1 := hb
  have hby : ¬ rankOf L b ≤ rankOf L y := by omega
  have := shape_col_bound hm (rankOf L b-rankOf L x)
  simp only [shuffleRank,ha,hby,↓reduceIte]
  constructor
  · intro e
    have h₁ := YoungDiagram.mem_iff_lt_rowLen.mp e
    have h₂ := YoungDiagram.mem_iff_lt_colLen.mp e
    omega
  · intro e
    have h₁ := mt YoungDiagram.mem_iff_lt_rowLen.mpr e
    have h₂ := mt YoungDiagram.mem_iff_lt_colLen.mpr e
    omega

include hb hm in
noncomputable def shuffle : LinearExt P := by
  have base : rankOf L x = rankOf L y+1 := hb
  refine LinearExt.ofRanks (shuffleRank L x y μ) ?_ ?_ ?_
  · intro z
    have := rankOf_lt_card L z
    have := rankOf_lt_card L x
    have := shape_row_bound hm (rankOf L y-rankOf L z)
    unfold shuffleRank
    split <;> omega
  · intro a b e
    by_contra hn
    have ne := (rankOf_injective L).ne hn
    have sameRow (a b : P) (ha : rankOf L a ≤ rankOf L y) (hb : rankOf L b ≤ rankOf L y)
        (eq : shuffleRank L x y μ a = shuffleRank L x y μ b) : rankOf L a = rankOf L b := by
      rcases lt_trichotomy (rankOf L a) (rankOf L b) with h | h | h
      · exact ((shuffle_row_lt (x := x) h hb).ne eq).elim
      · exact h
      · exact ((shuffle_row_lt (x := x) h ha).ne eq.symm).elim
    by_cases ha : rankOf L a ≤ rankOf L y <;> by_cases hb' : rankOf L b ≤ rankOf L y
    · exact ne (sameRow _ _ ha hb' e)
    · have hh := shuffle_across hb hm ha (show rankOf L x ≤ rankOf L b by omega)
      by_cases he : (rankOf L y-rankOf L a,rankOf L b-rankOf L x) ∈ μ
      · exact (hh.1 he).ne e.symm
      · exact (hh.2 he).ne e
    · have hh := shuffle_across hb hm hb' (show rankOf L x ≤ rankOf L a by omega)
      by_cases he : (rankOf L y-rankOf L b,rankOf L a-rankOf L x) ∈ μ
      · exact (hh.1 he).ne e
      · exact (hh.2 he).ne e.symm
    · rcases lt_or_gt_of_ne ne with hh | hh
      · exact (shuffle_col_lt hm hh (lt_of_not_ge ha)).ne e
      · exact (shuffle_col_lt hm hh (lt_of_not_ge hb')).ne e.symm
  · intro a b hab
    have hr := rankOf_strictMono L hab
    by_cases hb' : rankOf L b ≤ rankOf L y
    · exact shuffle_row_lt hr hb'
    by_cases ha : rankOf L a ≤ rankOf L y
    · have hbx : rankOf L x ≤ rankOf L b := by omega
      apply (shuffle_across hb hm ha hbx).2
      intro he
      exact (((mem_baseDiagram ..).1 (hm he)).2.2 a b ha hbx le_rfl le_rfl).2.2 hab.le
    · exact shuffle_col_lt hm hr (lt_of_not_ge ha)

@[simp] theorem rank_shuffle (z : P) : rankOf (shuffle hb hm) z = shuffleRank L x y μ z := rfl

theorem shuffle_gap : gap (shuffle hb hm) x y = (μ.colLen 0 : ℤ) + μ.rowLen 0 - 1 := by
  have base : rankOf L x = rankOf L y+1 := hb
  have hd := shape_col_bound hm 0
  simp only [gap,rank_shuffle,shuffleRank,le_refl,↓reduceIte,Nat.sub_self,
    show ¬rankOf L x ≤ rankOf L y by omega,Nat.cast_add]
  omega

theorem shuffle_data : SortData L (shuffle hb hm) x y := by
  have base : rankOf L x = rankOf L y+1 := hb
  refine ⟨?_,?_,?_⟩
  · intro t
    by_cases ht : rankOf L t ≤ rankOf L y
    · refine iff_of_true ht ?_
      have hh := shuffle_across hb hm ht (le_refl (rankOf L x))
      by_cases he : (rankOf L y-rankOf L t,rankOf L x-rankOf L x) ∈ μ
      · exact Or.inr (((mem_baseDiagram ..).1 (hm he)).2.2 t x ht le_rfl le_rfl le_rfl).1
      · exact Or.inl (hh.2 he)
    · refine iff_of_false ht ?_
      rintro (he | he)
      · by_cases htx : t = x
        · subst t; exact (lt_irrefl _ he)
        · have hh : rankOf L x < rankOf L t := by
            have := (rankOf_injective L).ne htx; omega
          exact (shuffle_col_lt hm hh (by omega)).not_gt he
      · exact ht (L.mono _ _ he)
  · intro a b ha hb'
    refine ⟨fun hh => shuffle_row_lt hh hb',fun hh => ?_⟩
    by_contra! hn
    rcases eq_or_lt_of_le hn with e | e
    · exact hh.ne (congrArg _ (rankOf_injective L e).symm)
    · exact (shuffle_row_lt (x := x) (μ := μ) e ha).not_gt hh
  · intro a b ha hb'
    refine ⟨fun hh => shuffle_col_lt hm hh ha,fun hh => ?_⟩
    by_contra! hn
    rcases eq_or_lt_of_le hn with e | e
    · exact hh.ne (congrArg _ (rankOf_injective L e).symm)
    · exact (shuffle_col_lt hm e hb').not_gt hh

theorem shuffle_domain : InFiberDomain x y (shuffle hb hm) := by
  have hg := shuffle_gap hb hm
  have eq := @YoungDiagram.mem_iff_lt_rowLen μ 0 0
  have eq' := @YoungDiagram.mem_iff_lt_colLen μ 0 0
  by_cases h : (0,0) ∈ μ
  · exact Or.inr (by have := eq.mp h; have := eq'.mp h; unfold gap at hg; omega)
  · exact Or.inl (by have := mt eq.mpr h; have := mt eq'.mpr h; unfold gap at hg; unfold IsBase; omega)

end Shuffle

section Inversions
variable {x y : P} {L K : LinearExt P} (hb : IsBase P x y L) (data : SortData L K x y)

def invertedCell (L K : LinearExt P) (x y : P) (i j : ℕ) : Prop :=
  ∃ a b : P, rankOf L a + i = rankOf L y ∧ rankOf L b = rankOf L x+j ∧ rankOf K b < rankOf K a

theorem cell_letters {i j : ℕ} (hi : i ≤ rankOf L y) (hj : j < Fintype.card P-rankOf L x) :
    ∃ a b : P, rankOf L a+i = rankOf L y ∧ rankOf L b = rankOf L x+j := by
  have hy := rankOf_lt_card L y
  have hx := rankOf_lt_card L x
  exact ⟨atRank L (rankOf L y-i) (by omega),atRank L (rankOf L x+j) (by omega),
    by rw [rank_atRank]; omega,rank_atRank ..⟩

include hb data in
theorem invertedCell_closed {i j k l : ℕ} (hk : k ≤ i) (hl : l ≤ j)
    (hc : invertedCell L K x y i j) : invertedCell L K x y k l := by
  obtain ⟨a,b,ha,hb',inv⟩ := hc
  have base : rankOf L x = rankOf L y+1 := hb
  obtain ⟨c,d,ec,ed⟩ := cell_letters (L := L) (x := x) (y := y) (i := k) (j := l)
    (by omega) (by have := rankOf_lt_card L b; omega)
  have hr : rankOf K a ≤ rankOf K c := by
    apply le_of_not_gt
    intro e
    have := (data.rows c a (by omega) (by omega)).2 e
    omega
  have hcol : rankOf K d ≤ rankOf K b := by
    apply le_of_not_gt
    intro e
    have := (data.cols b d (by omega) (by omega)).2 e
    omega
  exact ⟨c,d,ec,ed,lt_of_le_of_lt hcol (inv.trans_le hr)⟩

include hb data in
noncomputable def inversionDiagram : YoungDiagram :=
  rectangleDiagram (rankOf L y+1) (Fintype.card P-rankOf L x) (invertedCell L K x y)
    (fun _ _ _ _ => invertedCell_closed hb data)

theorem mem_inversionDiagram (i j : ℕ) :
    (i,j) ∈ inversionDiagram hb data ↔ invertedCell L K x y i j := by
  rw [inversionDiagram,mem_rectangleDiagram]
  refine ⟨fun hh => hh.2.2,fun hh => ⟨?_,?_,hh⟩⟩
  · obtain ⟨a,_,ha,_,_⟩ := hh
    omega
  · obtain ⟨_,b,_,hb',_⟩ := hh
    have := rankOf_lt_card L b
    omega

theorem inverted_at {a b : P} (ha : rankOf L a ≤ rankOf L y) (hb' : rankOf L x ≤ rankOf L b) :
    (rankOf L y-rankOf L a,rankOf L b-rankOf L x) ∈ inversionDiagram hb data ↔ rankOf K b < rankOf K a := by
  rw [mem_inversionDiagram]
  constructor
  · rintro ⟨a',b',e,f,r⟩
    have h₁ : a' = a := rankOf_injective L (by omega)
    have h₂ : b' = b := rankOf_injective L (by omega)
    simpa only [h₁,h₂] using r
  · intro he
    exact ⟨a,b,by omega,by omega,he⟩

theorem inversionDiagram_le : inversionDiagram hb data ≤ baseDiagram L x y := by
  rintro ⟨i,j⟩ hij
  have rect : i < rankOf L y+1 ∧ j < Fintype.card P-rankOf L x ∧ invertedCell L K x y i j :=
    (mem_rectangleDiagram (rankOf L y+1) (Fintype.card P-rankOf L x) (invertedCell L K x y)
      (fun _ _ _ _ => invertedCell_closed hb data) i j).mp hij
  apply (mem_baseDiagram ..).2
  refine ⟨by omega,rect.2.1,?_⟩
  intro a b ha hbx hi hj
  have inv := (inverted_at hb data ha hbx).1 ((inversionDiagram hb data).up_left_mem hi hj hij)
  have base : rankOf L x = rankOf L y+1 := hb
  have hbr : ¬ sortedLeft K x y b := mt (data.left b).2 (by omega)
  have hkb : ¬ rankOf K b < rankOf K x := fun he => hbr (Or.inl he)
  have hd : a ≤ y := ((data.left a).1 ha).resolve_left (by omega)
  exact ⟨hd,fun e => hbr (Or.inr e),fun e => inv.not_ge (K.mono _ _ e)⟩

theorem shuffle_inversions : shuffle hb (inversionDiagram_le hb data) = K := by
  let H := shuffle_data hb (inversionDiagram_le hb data)
  have base : rankOf L x = rankOf L y+1 := hb
  apply LinearExt.ext_before
  intro a b
  by_cases ha : rankOf L a ≤ rankOf L y <;> by_cases hb' : rankOf L b ≤ rankOf L y
  · exact (H.rows a b ha hb').symm.trans (data.rows a b ha hb')
  · have hbx : rankOf L x ≤ rankOf L b := by omega
    have rule := shuffle_across hb (inversionDiagram_le hb data) ha hbx
    have hne : rankOf K a ≠ rankOf K b := by
      intro he; have eq := rankOf_injective K he; subst b; omega
    by_cases he : rankOf K b < rankOf K a
    · exact iff_of_false (rule.1 ((inverted_at hb data ha hbx).2 he)).not_gt he.not_gt
    · exact iff_of_true (rule.2 (mt (inverted_at hb data ha hbx).1 he)) (by omega)
  · have hax : rankOf L x ≤ rankOf L a := by omega
    have rule := shuffle_across hb (inversionDiagram_le hb data) hb' hax
    by_cases he : rankOf K a < rankOf K b
    · exact iff_of_true (rule.1 ((inverted_at hb data hb' hax).2 he)) he
    · exact iff_of_false (rule.2 (mt (inverted_at hb data hb' hax).1 he)).not_gt he
  · exact (H.cols a b (lt_of_not_ge ha) (lt_of_not_ge hb')).symm.trans
      (data.cols a b (lt_of_not_ge ha) (lt_of_not_ge hb'))

theorem inversions_shuffle {μ : YoungDiagram} (hm : μ ≤ baseDiagram L x y) :
    inversionDiagram hb (shuffle_data hb hm) = μ := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  by_cases hi : i ≤ rankOf L y <;> by_cases hj : j < Fintype.card P-rankOf L x
  · obtain ⟨a,b,ea,eb⟩ := cell_letters hi hj
    have ha : rankOf L a ≤ rankOf L y := by omega
    have hb' : rankOf L x ≤ rankOf L b := by omega
    have ei : rankOf L y-rankOf L a = i := by omega
    have ej : rankOf L b-rankOf L x = j := by omega
    have r := inverted_at hb (shuffle_data hb hm) ha hb'
    have s := shuffle_across hb hm ha hb'
    rw [ei,ej] at r s
    exact r.trans ⟨fun he => Classical.byContradiction (fun hn => (s.2 hn).asymm he), s.1⟩
  all_goals
    have bad : (i,j) ∉ baseDiagram L x y := fun he => by
      obtain ⟨hi',hj',_⟩ := (mem_baseDiagram L x y i j).mp he
      omega
    exact iff_of_false (fun he => bad (inversionDiagram_le hb (shuffle_data hb hm) he)) (fun he => bad (hm he))

end Inversions

noncomputable def fiberEquiv {x y : P} (L : Bases x y) :
    {K : LinearExt P // InFiberDomain x y K ∧ stableSort K x y = L.val} ≃ Shapes (baseDiagram L.val x y) := by
  let data (K : {K : LinearExt P // InFiberDomain x y K ∧ stableSort K x y = L.val}) :
      SortData L.val K.val x y := by
    have hsd := stableSort_data K.2.1
    rw [K.2.2] at hsd
    exact hsd
  exact
    { toFun := fun K => ⟨inversionDiagram L.2 (data K),inversionDiagram_le L.2 (data K)⟩
      invFun := fun μ => ⟨shuffle L.2 μ.2,shuffle_domain L.2 μ.2,(shuffle_data L.2 μ.2).sort_eq⟩
      left_inv := fun K => Subtype.ext (shuffle_inversions L.2 (data K))
      right_inv := fun μ => Subtype.ext (inversions_shuffle L.2 μ.2) }

noncomputable def sortingEquiv {x y : P} (h : IsIncomp x y) :
    {K : LinearExt P // InFiberDomain x y K} ≃ Σ L : Bases x y, Shapes (baseDiagram L.val x y) := by
  let U := {K : LinearExt P // InFiberDomain x y K}
  let sort (K : U) : Bases x y := ⟨stableSort K.val x y,stableSort_base h K.2⟩
  let flat (L : Bases x y) : {K : U // sort K = L} ≃
      {K : LinearExt P // InFiberDomain x y K ∧ stableSort K x y = L.val} :=
    { toFun := fun K => ⟨K.val.val,K.val.2,congrArg Subtype.val K.2⟩
      invFun := fun K => ⟨⟨K.val,K.2.1⟩,Subtype.ext K.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.sigmaFiberEquiv sort).symm.trans
    (Equiv.sigmaCongrRight (fun L => (flat L).trans (fiberEquiv L)))

theorem sortingEquiv_decode {x y : P} (h : IsIncomp x y)
    (s : Σ L : Bases x y, Shapes (baseDiagram L.val x y)) :
    ((sortingEquiv h).symm s).val = shuffle s.1.2 s.2.2 := rfl

theorem positive_shuffle_iff {x y : P} (L : Bases x y) (μ : Shapes (baseDiagram L.val x y)) :
    rankOf (shuffle L.2 μ.2) x < rankOf (shuffle L.2 μ.2) y ↔ (0,0) ∈ μ.val := by
  have hg := shuffle_gap L.2 μ.2
  unfold gap at hg
  by_cases hc : (0,0) ∈ μ.val
  · have := YoungDiagram.mem_iff_lt_colLen.mp hc
    have := YoungDiagram.mem_iff_lt_rowLen.mp hc
    exact iff_of_true (by omega) hc
  · have := mt YoungDiagram.mem_iff_lt_colLen.mpr hc
    have := mt YoungDiagram.mem_iff_lt_rowLen.mpr hc
    exact iff_of_false (by omega) hc

noncomputable def positiveFiberEquiv {x y : P} (h : IsIncomp x y) :
    {K : LinearExt P // rankOf K x < rankOf K y} ≃
      Σ L : Bases x y, {μ : Shapes (baseDiagram L.val x y) // (0,0) ∈ μ.val} := by
  let decode (s : Σ L : Bases x y, {μ : Shapes (baseDiagram L.val x y) // (0,0) ∈ μ.val}) :
      {K : LinearExt P // rankOf K x < rankOf K y} :=
    ⟨shuffle s.1.2 s.2.val.2,(positive_shuffle_iff s.1 s.2.val).2 s.2.2⟩
  refine (Equiv.ofBijective decode ⟨?_,?_⟩).symm
  · rintro ⟨L,μ,hμ⟩ ⟨M,ν,hν⟩ eq
    have es : (Sigma.mk L μ : Σ B : Bases x y, Shapes (baseDiagram B.val x y)) = ⟨M,ν⟩ :=
      (sortingEquiv h).symm.injective
        (Subtype.ext (by simpa [sortingEquiv_decode, decode] using congrArg Subtype.val eq))
    cases es
    rfl
  · intro K
    obtain ⟨⟨L,μ⟩,he⟩ := (sortingEquiv h).symm.surjective ⟨K.val,Or.inr K.2⟩
    have hv : shuffle L.2 μ.2 = K.val := congrArg Subtype.val he
    exact ⟨⟨L,μ,(positive_shuffle_iff L μ).1 (hv.symm ▸ K.2)⟩,Subtype.ext hv⟩

namespace YoungDiag4

theorem rowWidth_antitone (d : YoungDiag4) : Antitone d.rowWidth := by
  apply (Fin.antitone_iff_succ_le (n := 3)).2
  intro i
  fin_cases i
  · exact d.h01
  · exact d.h12
  · exact d.h23

set_option maxRecDepth 16384 in
theorem rowWidth_properties : ∀ (d : YoungDiag4) (i : Fin 4),
    d.rowWidth i ≤ 4 ∧ (0 < d.rowWidth i ↔ i.val < d.height) := by decide

noncomputable def toYoung (d : YoungDiag4) : YoungDiagram :=
  rectangleDiagram 4 4 (fun i j => ∃ hi : i < 4, j < d.rowWidth ⟨i,hi⟩)
    (fun _ _ k _ hi hj ⟨h,e⟩ => ⟨hi.trans_lt h,hj.trans_lt
      (e.trans_le (rowWidth_antitone d (show (⟨k,hi.trans_lt h⟩ : Fin 4) ≤ ⟨_,h⟩ from hi)))⟩)

theorem mem_toYoung (d : YoungDiag4) (i j : ℕ) :
    (i,j) ∈ d.toYoung ↔ ∃ hi : i < 4, j < d.rowWidth ⟨i,hi⟩ := by
  rw [toYoung,mem_rectangleDiagram]
  exact ⟨fun hh => hh.2.2,fun ⟨hi,hj⟩ => ⟨hi,hj.trans_le (rowWidth_properties d _).1,hi,hj⟩⟩

theorem toYoung_rowLen (d : YoungDiag4) (i : Fin 4) : d.toYoung.rowLen i.val = d.rowWidth i := by
  apply eq_of_forall_lt_iff
  intro j
  simp [← YoungDiagram.mem_iff_lt_rowLen,mem_toYoung,i.isLt]

theorem toYoung_height (d : YoungDiag4) : d.toYoung.colLen 0 = d.height := by
  have hh : d.height ≤ 4 := List.countP_le_length
  apply eq_of_forall_lt_iff
  intro i
  rw [← YoungDiagram.mem_iff_lt_colLen,mem_toYoung]
  by_cases hi : i < 4
  · simp [hi,(rowWidth_properties d ⟨i,hi⟩).2]
  · simp [hi]; omega

theorem toYoung_width (d : YoungDiag4) : d.toYoung.rowLen 0 = d.width :=
  toYoung_rowLen d 0

theorem rowWidth_ext {a b : YoungDiag4} (h : ∀ i, a.rowWidth i = b.rowWidth i) : a = b := by
  have e₀ : a.r0 = b.r0 := Fin.ext (h 0)
  have e₁ : a.r1 = b.r1 := Fin.ext (h 1)
  have e₂ : a.r2 = b.r2 := Fin.ext (h 2)
  have e₃ : a.r3 = b.r3 := Fin.ext (h 3)
  cases a; cases b; congr

theorem clip_toYoung (d : YoungDiag4) : clip d.toYoung = d := by
  apply rowWidth_ext
  intro i
  rw [rowWidth_clip,toYoung_rowLen,min_eq_left (rowWidth_properties d i).1]

theorem toYoung_le_of_subdiag {d : YoungDiagram} {a : YoungDiag4} (h : a ∈ (clip d).subdiags) :
    a.toYoung ≤ d := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := mem_subdiags.mp h
  have row (i : Fin 4) : a.rowWidth i ≤ (clip d).rowWidth i := by
    fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃
  rintro ⟨i,j⟩ hc
  obtain ⟨hi,hj⟩ := (mem_toYoung a i j).1 hc
  have he := hj.trans_le (row ⟨i,hi⟩)
  rw [rowWidth_clip] at he
  exact YoungDiagram.mem_iff_lt_rowLen.mpr (lt_min_iff.mp he).1

theorem toYoung_clip_of_fits (d : YoungDiagram) (hh : d.colLen 0 ≤ 4) (hw : d.rowLen 0 ≤ 4) :
    (clip d).toYoung = d := by
  apply le_antisymm (toYoung_le_of_subdiag (mem_subdiags.mpr ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩))
  rintro ⟨i,j⟩ he
  have hi := YoungDiagram.mem_iff_lt_colLen.mp (d.up_left_mem le_rfl (Nat.zero_le _) he)
  have hj := YoungDiagram.mem_iff_lt_rowLen.mp (d.up_left_mem (Nat.zero_le _) le_rfl he)
  apply (mem_toYoung ..).2
  refine ⟨hi.trans_le hh,?_⟩
  rw [rowWidth_clip]
  exact lt_min_iff.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mp he,hj.trans_le hw⟩

end YoungDiag4

section Loss
variable {x y : P}

noncomputable def clippedDiagram (L : Bases x y) : YoungDiag4 := YoungDiag4.clip (baseDiagram L.val x y)

noncomputable def baseLoss (L : Bases x y) : ℝ := ((clippedDiagram L).twoLoss : ℝ)/2

noncomputable def L_star (x y : P) : ℝ := (∑ L : Bases x y, baseLoss L) / Fintype.card (Bases x y)

theorem baseLoss_nonneg (L : Bases x y) : 0 ≤ baseLoss L :=
  div_nonneg (by exact_mod_cast (clippedDiagram L).twoLoss_nonneg) (by norm_num)

theorem L_star_nonneg (x y : P) : 0 ≤ L_star x y :=
  div_nonneg (sum_nonneg fun L _ => baseLoss_nonneg L) (Nat.cast_nonneg _)

noncomputable def clippedEmbedding (d : YoungDiagram) : ↥(YoungDiag4.clip d).subdiags ↪ Shapes d where
  toFun a := ⟨a.val.toYoung,YoungDiag4.toYoung_le_of_subdiag a.property⟩
  inj' a b e := Subtype.ext (by
    have same : a.val.toYoung = b.val.toYoung := congrArg (fun μ : Shapes d => μ.val) e
    simpa only [YoungDiag4.clip_toYoung] using congrArg YoungDiag4.clip same)

noncomputable def shuffleEmbedding (L : Bases x y) : Shapes (baseDiagram L.val x y) ↪ LinearExt P where
  toFun μ := shuffle L.2 μ.2
  inj' _ _ e := (fiberEquiv L).symm.injective (Subtype.ext e)

noncomputable def fiberTall (L : Bases x y) : Finset (LinearExt P) :=
  (univ.filter (fun μ : Shapes (baseDiagram L.val x y) => 3 ≤ μ.val.colLen 0)).map (shuffleEmbedding L)

noncomputable def fiberShort (L : Bases x y) : Finset (LinearExt P) :=
  (univ.filter (fun μ : Shapes (baseDiagram L.val x y) => μ.val.colLen 0 < 3)).map (shuffleEmbedding L)

theorem base_mem_fiberShort (L : Bases x y) : L.val ∈ fiberShort L := by
  let μ : Shapes (baseDiagram L.val x y) := ⟨⊥,bot_le⟩
  have row (i : ℕ) : μ.val.rowLen i = 0 := by
    apply Nat.eq_zero_of_not_pos
    exact fun e => YoungDiagram.notMem_bot (i,0) (YoungDiagram.mem_iff_lt_rowLen.mpr e)
  have col (j : ℕ) : μ.val.colLen j = 0 := by
    apply Nat.eq_zero_of_not_pos
    exact fun e => YoungDiagram.notMem_bot (0,j) (YoungDiagram.mem_iff_lt_colLen.mpr e)
  refine mem_map.mpr ⟨μ,mem_filter.mpr ⟨mem_univ _,by rw [col]; decide⟩,?_⟩
  apply LinearExt.ext_rank
  intro z
  change shuffleRank L.val x y μ.val z = rankOf L.val z
  simp [shuffleRank,row,col]

theorem clipped_height_count (d : YoungDiagram) (p : ℕ → Prop) [DecidablePred p] :
    (((YoungDiag4.clip d).subdiags).filter (fun a => p a.height)).card ≤
      (univ.filter (fun μ : Shapes d => p (μ.val.colLen 0))).card := by
  classical
  let S := (YoungDiag4.clip d).subdiags
  let f (a : ↥(S.filter (fun a => p a.height))) :
      ↥(univ.filter (fun μ : Shapes d => p (μ.val.colLen 0))) :=
    ⟨clippedEmbedding d ⟨a.val,(mem_filter.mp a.property).1⟩,mem_filter.mpr ⟨mem_univ _,
      (a.val.toYoung_height).symm ▸ (mem_filter.mp a.property).2⟩⟩
  apply card_le_card_of_injective (f := f)
  intro _ _ e
  have eq := (clippedEmbedding d).injective
    (congrArg (fun z : ↥(univ.filter (fun μ : Shapes d => p (μ.val.colLen 0))) => z.val) e)
  exact Subtype.ext (congrArg (fun z : ↥S => z.val) eq)

theorem fiber_counts (L : Bases x y) :
    5*(1-baseLoss L) ≤ ((fiberTall L).card : ℝ) ∧
    9*(1-baseLoss L) ≤ ((fiberShort L).card : ℝ) := by
  let d := baseDiagram L.val x y
  obtain ⟨h₁,h₂⟩ := (clippedDiagram L).height_counts
  have c₁ := clipped_height_count d (3 ≤ ·)
  have c₂ := clipped_height_count d (· < 3)
  have hl : ((clippedDiagram L).tallCount : ℤ) ≤ (fiberTall L).card := by
    unfold fiberTall; rw [card_map]; exact_mod_cast c₁
  have hr : ((clippedDiagram L).shortCount : ℤ) ≤ (fiberShort L).card := by
    unfold fiberShort; rw [card_map,YoungDiag4.shortCount_eq_card_filter]; exact_mod_cast c₂
  have left : 5*(2-(clippedDiagram L).twoLoss) ≤ 2*((fiberTall L).card : ℤ) := by omega
  have right : 9*(2-(clippedDiagram L).twoLoss) ≤ 2*((fiberShort L).card : ℤ) := by omega
  have left' : 5*(2-((clippedDiagram L).twoLoss : ℝ)) ≤ 2*(fiberTall L).card := by exact_mod_cast left
  have right' : 9*(2-((clippedDiagram L).twoLoss : ℝ)) ≤ 2*(fiberShort L).card := by exact_mod_cast right
  unfold baseLoss
  constructor <;> linarith

theorem short_base_loss (L : Bases x y) (h : (clippedDiagram L).height < 3) : 1 ≤ baseLoss L := by
  have he : (2 : ℝ) ≤ (clippedDiagram L).twoLoss := by exact_mod_cast YoungDiag4.twoLoss_of_short _ h
  unfold baseLoss
  linarith

theorem third_row_witness (L : Bases x y) (hc : (2,0) ∈ baseDiagram L.val x y) :
    ∃ t w : P, rankOf L.val y = rankOf L.val w+1 ∧ rankOf L.val w = rankOf L.val t+1 ∧
      t < y ∧ w < y ∧ IsIncomp t x ∧ IsIncomp w x ∧
      ∀ μ : Shapes (baseDiagram L.val x y),
        (rankOf (shuffle L.2 μ.2) x < rankOf (shuffle L.2 μ.2) t ↔ 3 ≤ μ.val.colLen 0) := by
  obtain ⟨hi,_,allow⟩ := (mem_baseDiagram ..).1 hc
  let row (i : ℕ) := atRank L.val (rankOf L.val y-i)
    ((Nat.sub_le (rankOf L.val y) i).trans_lt (rankOf_lt_card L.val y))
  have R (i : ℕ) : rankOf L.val (row i) = rankOf L.val y-i := rank_atRank ..
  have base : rankOf L.val x = rankOf L.val y+1 := L.2
  have rowProp (i : ℕ) (h₁ : 0 < i) (h₂ : i ≤ 2) : row i < y ∧ IsIncomp (row i) x := by
    have e := allow (row i) x (by rw [R]; omega) le_rfl (by rw [R]; omega) (by omega)
    have hh := R i
    have ne : row i ≠ y := fun eq => by rw [eq] at hh; omega
    exact ⟨lt_of_le_of_ne e.1 ne, e.2.2, fun hle => by
      have le : rankOf L.val x ≤ rankOf L.val (row i) := L.val.mono _ _ hle
      omega⟩
  refine ⟨row 2,row 1,by rw [R 1]; omega,by rw [R 1,R 2]; omega,(rowProp 2 (by decide) le_rfl).1,
    (rowProp 1 (by decide) (by decide)).1,(rowProp 2 (by decide) le_rfl).2,
    (rowProp 1 (by decide) (by decide)).2,?_⟩
  intro μ
  have hh := shuffle_across L.2 μ.2 (a := row 2) (b := x) (by rw [R]; omega) le_rfl
  have ir : rankOf L.val y - rankOf L.val (row 2) = 2 := by rw [R]; omega
  simp only [ir,Nat.sub_self,YoungDiagram.mem_iff_lt_colLen] at hh
  exact ⟨fun h => Classical.byContradiction (fun hn => (hh.2 (by omega)).asymm h),
    fun h => hh.1 (by omega)⟩

/-- On a specified three-letter ending the height test refers to that
particular third-row letter in every shuffle of the base. -/
theorem third_row_of_block (L : Bases x y) {t w : P} (hxy : IsIncomp x y)
    (ht : t < y) (hw : w < y) (htx : IsIncomp t x) (hwx : IsIncomp w x)
    (hy : rankOf L.val y = rankOf L.val w+1) (hw' : rankOf L.val w = rankOf L.val t+1) :
    (2,0) ∈ baseDiagram L.val x y ∧ ∀ μ : Shapes (baseDiagram L.val x y),
      (rankOf (shuffle L.2 μ.2) x < rankOf (shuffle L.2 μ.2) t ↔ 3 ≤ μ.val.colLen 0) := by
  have hc : (2,0) ∈ baseDiagram L.val x y := by
    apply (mem_baseDiagram ..).2
    refine ⟨by omega,by have := rankOf_lt_card L.val x; omega,?_⟩
    intro a b ha hb hi hj
    have eb : b = x := rankOf_injective L.val (by omega)
    subst b
    have er : rankOf L.val a = rankOf L.val t ∨ rankOf L.val a = rankOf L.val w ∨
        rankOf L.val a = rankOf L.val y := by omega
    rcases er with e | e | e
    · rw [rankOf_injective L.val e]
      exact ⟨ht.le,hxy.1,htx.1⟩
    · rw [rankOf_injective L.val e]
      exact ⟨hw.le,hxy.1,hwx.1⟩
    · rw [rankOf_injective L.val e]
      exact ⟨le_rfl,hxy.1,hxy.2⟩
  obtain ⟨t',w',hy',hw'',_,_,_,_,allShapes⟩ := third_row_witness L hc
  have e : t' = t := rankOf_injective L.val (by omega)
  exact ⟨hc,e ▸ allShapes⟩

theorem baseLoss_witness (L : Bases x y) (h : baseLoss L < 1) :
    3 ≤ (clippedDiagram L).height ∧
    ∃ t w : P, rankOf L.val y = rankOf L.val w+1 ∧ rankOf L.val w = rankOf L.val t+1 ∧
      t < y ∧ w < y ∧ IsIncomp t x ∧ IsIncomp w x ∧
      ∀ μ : Shapes (baseDiagram L.val x y),
        (rankOf (shuffle L.2 μ.2) x < rankOf (shuffle L.2 μ.2) t ↔ 3 ≤ μ.val.colLen 0) := by
  have hh : 3 ≤ (clippedDiagram L).height := by
    by_contra! he
    exact h.not_ge (short_base_loss L he)
  exact ⟨hh,third_row_witness L ((YoungDiag4.clip_tall_iff _).1 hh)⟩

noncomputable def diagramDeficit (μ : YoungDiagram) : ℝ :=
  if (0,0) ∈ μ then 9/2-((μ.colLen 0 : ℝ)+μ.rowLen 0-1) else 0

theorem clipped_deficit (d : YoungDiag4) :
    (∑ a ∈ d.subdiags, diagramDeficit a.toYoung) = 31/2-(d.twoLoss : ℝ)/2 := by
  have eq (a : YoungDiag4) : diagramDeficit a.toYoung =
      (if 0 < a.width then ((11-2*(a.height : ℤ)-2*(a.width : ℤ) : ℤ) : ℝ) else 0)/2 := by
    simp only [diagramDeficit,YoungDiagram.mem_iff_lt_rowLen,YoungDiag4.toYoung_width,YoungDiag4.toYoung_height]
    by_cases hw : 0 < a.width
    · simp only [hw,↓reduceIte]
      push_cast
      ring
    · simp [hw]
  simp only [eq,← sum_div,← sum_filter, YoungDiag4.twoLoss,Int.cast_sub,Int.cast_sum,Int.cast_ofNat]
  ring

theorem deficit_sum_bound (d : YoungDiagram) :
    (∑ μ : Shapes d, diagramDeficit μ.val) ≤ 31/2 - ((YoungDiag4.clip d).twoLoss : ℝ)/2 := by
  classical
  let e := clippedEmbedding d
  let S := univ.map e
  have leSum : (∑ μ : Shapes d, diagramDeficit μ.val) ≤ ∑ μ ∈ S, diagramDeficit μ.val := by
    apply sum_le_sum_of_subset_of_nonpos (subset_univ _)
    intro μ _ hm
    have outside : 4 < μ.val.colLen 0 ∨ 4 < μ.val.rowLen 0 := by
      by_contra! hf
      apply hm
      let a : ↥(YoungDiag4.clip d).subdiags := ⟨YoungDiag4.clip μ.val,YoungDiag4.clip_mono μ.2⟩
      exact mem_map.mpr ⟨a,mem_univ _,Subtype.ext (YoungDiag4.toYoung_clip_of_fits _ hf.1 hf.2)⟩
    unfold diagramDeficit
    split
    · next hc =>
        have hh := YoungDiagram.mem_iff_lt_colLen.mp hc
        have hw := YoungDiagram.mem_iff_lt_rowLen.mp hc
        have H := YoungDiag4.omitted_summand_neg hh hw outside
        have H' : (11 : ℝ)-2*μ.val.colLen 0-2*μ.val.rowLen 0 < 0 := by exact_mod_cast H
        linarith
    · exact le_rfl
  refine leSum.trans_eq ?_
  rw [show S = univ.map e from rfl, sum_map]
  change ∑ a : ↥(YoungDiag4.clip d).subdiags, diagramDeficit a.val.toYoung = _
  rw [Finset.sum_coe_sort (s := (YoungDiag4.clip d).subdiags)
    (f := fun a : YoungDiag4 => diagramDeficit a.toYoung), clipped_deficit]

theorem base_count_mass {x y : P} (h : IsIncomp x y) :
    (Fintype.card (Bases x y) : ℝ) / extCount P = pair_beta P x y := by
  rw [pair_beta,probAdj_symm h,probAdj,probEvent]
  have counts := Fintype.card_subtype (fun K : LinearExt P => rankOf K x = rankOf K y + 1)
  exact congrArg (fun n : ℕ => (n : ℝ) / extCount P)
    ((show Fintype.card (Bases x y) = Fintype.card {K : LinearExt P // rankOf K x = rankOf K y + 1}
      from Fintype.card_congr (Equiv.refl _)).trans counts)

theorem fiber_deficit_sum {x y : P} (h : IsIncomp x y) :
    (∑ K : LinearExt P, (if rankOf K x < rankOf K y then 9/2-(gap K x y : ℝ) else 0)) =
      ∑ L : Bases x y, ∑ μ : Shapes (baseDiagram L.val x y), diagramDeficit μ.val := by
  classical
  let g (K : LinearExt P) : ℝ := if rankOf K x < rankOf K y then 9/2-(gap K x y : ℝ) else 0
  have outside (K : LinearExt P) (hk : ¬ InFiberDomain x y K) : g K = 0 := by
    have hn : ¬ rankOf K x < rankOf K y := fun e => hk (Or.inr e)
    simp [g,hn]
  calc
    ∑ K, g K = ∑ K ∈ univ.filter (InFiberDomain x y), g K := by
      apply Eq.symm
      exact sum_subset (filter_subset _ _) (fun K _ hK => outside K (fun e => hK (mem_filter.mpr ⟨mem_univ _,e⟩)))
    _ = ∑ K : {K : LinearExt P // InFiberDomain x y K}, g K.val := by
      simpa only [subtype_univ] using (sum_subtype_eq_sum_filter (s := univ) (p := InFiberDomain x y) g).symm
    _ = ∑ t : Σ L : Bases x y, Shapes (baseDiagram L.val x y), g (shuffle t.1.2 t.2.2) :=
      ((sortingEquiv h).symm.sum_comp (fun K => g K.val)).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro L _
      apply sum_congr rfl
      intro μ _
      simp only [g,positive_shuffle_iff,shuffle_gap,Int.cast_sub,Int.cast_add,Int.cast_natCast,
        Int.cast_one,diagramDeficit]

theorem fiber_posMean_bound {x y : P} (h : IsIncomp x y) :
    9/2*(1-pair_p P x y) - 31/2*pair_beta P x y + pair_beta P x y*L_star x y ≤ pair_posMean P x y := by
  let D := (extCount P : ℝ)
  let B := (Fintype.card (Bases x y) : ℝ)
  have hd : 0 < D := Nat.cast_pos.mpr (extCount_pos P)
  have mass : B/D = pair_beta P x y := base_count_mass h
  have bpos : 0 < B := by
    have hh := pair_beta_pos h
    rw [← mass] at hh
    exact (div_pos_iff_of_pos_right hd).1 hh
  have H := (fiber_deficit_sum h).le.trans (sum_le_sum (s := univ)
    (fun (L : Bases x y) _ => deficit_sum_bound (baseDiagram L.val x y)))
  have R : (∑ L : Bases x y, (31/2-baseLoss L)) =
      B*(31/2) - ∑ L : Bases x y, baseLoss L := by simp [sum_sub_distrib,B]
  change _ ≤ ∑ L : Bases x y, (31/2-baseLoss L) at H
  rw [R] at H
  have point (K : LinearExt P) : (if rankOf K x < rankOf K y then (9:ℝ)/2-(gap K x y : ℝ) else 0) =
      (9/2)*(if rankOf K x < rankOf K y then 1 else 0) - max (gap K x y : ℝ) 0 := by
    by_cases he : rankOf K x < rankOf K y
    · have hp : (0 : ℝ) ≤ gap K x y := by exact_mod_cast (show (0 : ℤ) ≤ gap K x y by unfold gap; omega)
      simp [he,max_eq_left hp]
    · have hp : (gap K x y : ℝ) ≤ 0 := by exact_mod_cast (show gap K x y ≤ (0 : ℤ) by unfold gap; omega)
      simp [he,max_eq_right hp]
  simp only [point,sum_sub_distrib,← mul_sum,sum_boole] at H
  let C : ℝ := (univ.filter (fun K : LinearExt P => rankOf K x < rankOf K y)).card
  let M := ∑ K : LinearExt P, max (gap K x y : ℝ) 0
  let losses := ∑ L : Bases x y, baseLoss L
  have normalized : 9/2*(C/D) - M/D ≤ 31/2*(B/D) - losses/D := calc
    _ = (9/2*C - M)/D := by ring
    _ ≤ (B*(31/2) - losses)/D := div_le_div_of_nonneg_right H hd.le
    _ = _ := by ring
  have complement : C/D + pair_p P x y = 1 := probLt_add_symm P h.ne
  have loss : pair_beta P x y * L_star x y = losses/D := by
    rw [← mass]
    exact div_mul_div_cancel₀' bpos.ne' D losses
  change _ ≤ M/D
  rw [loss]
  linarith only [normalized,complement,mass]

theorem fiber_span (facts : ClassicalOrderPolytopeFacts) {x y : P} (h : IsIncomp x y) :
    let u := pair_p P x y
    let β := pair_beta P x y
    let r := u/β
    let w := u-β
    9/2-21*u + β*L_star x y + (31/2-r)*w ≤ meanRank P y-meanRank P x := by
  dsimp only
  rw [pair_span_difference]
  have pos := fiber_posMean_bound h
  have neg := pair_negMean_bound facts h
  have hh : pair_p P x y^2 / pair_beta P x y =
      pair_p P x y + (pair_p P x y / pair_beta P x y)*(pair_p P x y-pair_beta P x y) := by
    rw [div_mul_eq_mul_div,add_div' _ _ _ (pair_beta_pos h).ne']
    apply congrArg (fun z : ℝ => z / pair_beta P x y)
    ring
  rw [hh] at neg
  linarith

end Loss
end PosetBalance
