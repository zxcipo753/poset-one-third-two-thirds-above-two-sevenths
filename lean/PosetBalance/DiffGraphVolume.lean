module
public import PosetBalance.RoundedMidpoint
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic

@[expose] public section

namespace PosetBalance

open scoped BigOperators
open Finset Filter

/-! ### Difference-constraint directed multigraphs and grid-count limit `W_G` -/

/-- A directed walk from `u` to `v` in a directed multigraph on `Option (Fin n)`. -/
inductive IsDirPath {n E : ℕ} (src dst : Fin E → Option (Fin n)) :
    Option (Fin n) → Option (Fin n) → List (Fin E) → Prop where
  | nil (u : Option (Fin n)) : IsDirPath src dst u u []
  | cons {u w : Option (Fin n)} {e : Fin E} {p : List (Fin E)} :
      src e = u → IsDirPath src dst (dst e) w p → IsDirPath src dst u w (e :: p)

/-- A strongly connected directed multigraph with anchor `none` and `n` free vertices `some i`. -/
structure DiffGraph where
  n : ℕ
  E : ℕ
  src : Fin E → Option (Fin n)
  dst : Fin E → Option (Fin n)
  strongConn : ∀ u v : Option (Fin n), ∃ p : List (Fin E), IsDirPath src dst u v p

/-- Evaluate an anchored potential `z : Fin n → α` on `Option (Fin n)` with `none ↦ 0`. -/
def evalVert {α : Type*} [Zero α] {n : ℕ} (z : Fin n → α) : Option (Fin n) → α
  | none => 0
  | some i => z i

/-- Real-valued difference operator `(D_e z) = z(dst e) - z(src e)`. -/
def diffOp (G : DiffGraph) (e : Fin G.E) (z : Fin G.n → ℝ) : ℝ :=
  evalVert z (G.dst e) - evalVert z (G.src e)

/-- Integer-valued difference operator `(D_e z) = z(dst e) - z(src e)`. -/
def diffOpZ (G : DiffGraph) (e : Fin G.E) (z : Fin G.n → ℤ) : ℤ :=
  evalVert z (G.dst e) - evalVert z (G.src e)

/-- An edge is a loop if its source and target coincide. -/
def DiffGraph.IsLoop (G : DiffGraph) (e : Fin G.E) : Prop := G.src e = G.dst e

lemma diffOp_of_isLoop (G : DiffGraph) {e : Fin G.E} (hl : G.IsLoop e) (z : Fin G.n → ℝ) :
    diffOp G e z = 0 := by
  unfold diffOp DiffGraph.IsLoop at *
  rw [hl, sub_self]

lemma diffOpZ_of_isLoop (G : DiffGraph) {e : Fin G.E} (hl : G.IsLoop e) (z : Fin G.n → ℤ) :
    diffOpZ G e z = 0 := by
  unfold diffOpZ DiffGraph.IsLoop at *
  rw [hl, sub_self]

lemma diffOpZ_cast (G : DiffGraph) (e : Fin G.E) (z : Fin G.n → ℤ) :
    (diffOpZ G e z : ℝ) = diffOp G e (fun i => (z i : ℝ)) := by
  unfold diffOpZ diffOp
  cases G.dst e <;> cases G.src e <;> simp [evalVert]

/-! ### Shortest directed paths and coordinate bounds -/

private lemma isDirPath_append {n E : ℕ} {src dst : Fin E → Option (Fin n)}
    {u v w : Option (Fin n)} {p q : List (Fin E)}
    (hp : IsDirPath src dst u v p) (hq : IsDirPath src dst v w q) :
    IsDirPath src dst u w (p ++ q) := by
  induction hp with
  | nil _ => exact hq
  | cons hsrc _ ih => exact IsDirPath.cons hsrc (ih hq)

private lemma dirPath_split_at {n E : ℕ} {src dst : Fin E → Option (Fin n)}
    {u v : Option (Fin n)} {p : List (Fin E)} (hp : IsDirPath src dst u v p)
    (k : ℕ) (hk : k ≤ p.length) :
    ∃ w : Option (Fin n),
      IsDirPath src dst u w (p.take k) ∧ IsDirPath src dst w v (p.drop k) := by
  induction hp generalizing k with
  | nil u =>
    exact ⟨u, by simp [IsDirPath.nil], by simp [IsDirPath.nil]⟩
  | @cons u v e p hsrc hp ih =>
    cases k with
    | zero =>
      exact ⟨u, IsDirPath.nil u, IsDirPath.cons hsrc hp⟩
    | succ k =>
      have hk' : k ≤ p.length := Nat.le_of_succ_le_succ hk
      obtain ⟨w, h1, h2⟩ := ih k hk'
      exact ⟨w, IsDirPath.cons hsrc h1, h2⟩

/-- Every directed walk can be shortened to a walk of length at most `n`. -/
lemma exists_short_dirPath {n E : ℕ} {src dst : Fin E → Option (Fin n)}
    {u v : Option (Fin n)} {p : List (Fin E)} (hp : IsDirPath src dst u v p) :
    ∃ q : List (Fin E), IsDirPath src dst u v q ∧ q.length ≤ n := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : ℕ, p.length = L := ⟨_, rfl⟩
  induction L using Nat.strong_induction_on generalizing p with
  | h L ih =>
    by_cases hle : L ≤ n
    · exact ⟨p, hp, hL.trans_le hle⟩
    · have hgt : n + 1 < L + 1 := by omega
      have hvert : ∀ k : Fin (L + 1), ∃ w : Option (Fin n),
          IsDirPath src dst u w (p.take k.val) ∧ IsDirPath src dst w v (p.drop k.val) :=
        fun k => dirPath_split_at hp k.val (by omega)
      choose vert hvert using hvert
      have hcard : Fintype.card (Option (Fin n)) < Fintype.card (Fin (L + 1)) := by
        simp only [Fintype.card_option, Fintype.card_fin]
        exact hgt
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt vert hcard
      wlog hlt : i < j generalizing i j
      · exact this j i hij.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
      have hq : IsDirPath src dst u v (p.take i.val ++ p.drop j.val) :=
        isDirPath_append (hvert i).1 (heq ▸ (hvert j).2)
      have hqlen : (p.take i.val ++ p.drop j.val).length < L := by
        rw [List.length_append, List.length_take, List.length_drop, hL]
        have hi : i.val < L + 1 := i.isLt
        have hj : j.val < L + 1 := j.isLt
        have hij' : i.val < j.val := hlt
        omega
      exact ih _ hqlen hq rfl

private lemma evalVert_sub_le_of_dirPath (G : DiffGraph) {u v : Option (Fin G.n)}
    {p : List (Fin G.E)} (hp : IsDirPath G.src G.dst u v p)
    {z : Fin G.n → ℝ} {B : ℝ} (hB : ∀ e : Fin G.E, diffOp G e z ≤ B) :
    evalVert z v - evalVert z u ≤ (p.length : ℝ) * B := by
  induction hp with
  | nil u => simp
  | @cons u w e p hsrc _ ih =>
    have he : evalVert z (G.dst e) - evalVert z u ≤ B := by
      simpa [diffOp, hsrc] using hB e
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

lemma abs_coord_le_of_diffOp_le (G : DiffGraph) {z : Fin G.n → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ e : Fin G.E, diffOp G e z ≤ B) (i : Fin G.n) :
    |z i| ≤ (G.n : ℝ) * B := by
  obtain ⟨p₁, hp₁⟩ := G.strongConn none (some i)
  obtain ⟨q₁, hq₁, hlen₁⟩ := exists_short_dirPath hp₁
  have h1 := evalVert_sub_le_of_dirPath G hq₁ hB
  simp only [evalVert, sub_zero] at h1
  have h1' : z i ≤ (G.n : ℝ) * B :=
    h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen₁) hB0)
  obtain ⟨p₂, hp₂⟩ := G.strongConn (some i) none
  obtain ⟨q₂, hq₂, hlen₂⟩ := exists_short_dirPath hp₂
  have h2 := evalVert_sub_le_of_dirPath G hq₂ hB
  simp only [evalVert, zero_sub] at h2
  have h2' : -z i ≤ (G.n : ℝ) * B :=
    h2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen₂) hB0)
  exact abs_le.mpr ⟨by linarith, h1'⟩

/-! ### Grid sets and normalized counts `Q_N` -/

def boxFinset (n M : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(M : ℤ)) (M : ℤ))

lemma mem_boxFinset {n M : ℕ} {z : Fin n → ℤ} :
    z ∈ boxFinset n M ↔ ∀ i : Fin n, -(M : ℤ) ≤ z i ∧ z i ≤ (M : ℤ) := by
  simp [boxFinset, Fintype.mem_piFinset, Finset.mem_Icc]

lemma card_boxFinset (n M : ℕ) : (boxFinset n M).card = (2 * M + 1) ^ n := by
  unfold boxFinset
  rw [Fintype.card_piFinset]
  have hcard : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
    rw [Int.card_Icc]
    omega
  simp [hcard]

noncomputable def gridBound (G : DiffGraph) (N : ℕ) (h : Fin G.E → ℝ) : ℕ :=
  ⌈(G.n : ℝ) * (N : ℝ) * (1 + ∑ e : Fin G.E, |h e|)⌉₊ + 1

noncomputable def gridSet (G : DiffGraph) (N : ℕ) (h : Fin G.E → ℝ) : Finset (Fin G.n → ℤ) := by
  classical
  exact (boxFinset G.n (gridBound G N h)).filter
    (fun z => ∀ e : Fin G.E, (diffOpZ G e z : ℝ) ≤ (N : ℝ) * h e)

lemma mem_gridSet (G : DiffGraph) (N : ℕ) (h : Fin G.E → ℝ) (z : Fin G.n → ℤ) :
    z ∈ gridSet G N h ↔ ∀ e : Fin G.E, (diffOpZ G e z : ℝ) ≤ (N : ℝ) * h e := by
  classical
  unfold gridSet
  rw [Finset.mem_filter, mem_boxFinset]
  constructor
  · exact fun h => h.2
  · intro hz
    refine ⟨?_, hz⟩
    let B : ℝ := (N : ℝ) * (1 + ∑ e : Fin G.E, |h e|)
    have hB0 : 0 ≤ B := by
      apply mul_nonneg (Nat.cast_nonneg _)
      have hsum : 0 ≤ ∑ e : Fin G.E, |h e| := Finset.sum_nonneg (fun e _ => abs_nonneg _)
      linarith
    have hdiff_le : ∀ e : Fin G.E, diffOp G e (fun i => (z i : ℝ)) ≤ B := by
      intro e
      rw [← diffOpZ_cast]
      have h1 := hz e
      have he_le : h e ≤ 1 + ∑ f : Fin G.E, |h f| := by
        have hle_sum : |h e| ≤ ∑ f : Fin G.E, |h f| :=
          Finset.single_le_sum (f := fun f => |h f|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e)
        linarith [le_abs_self (h e)]
      exact h1.trans (mul_le_mul_of_nonneg_left he_le (Nat.cast_nonneg N))
    intro i
    have habs := abs_coord_le_of_diffOp_le G hB0 hdiff_le i
    have hM : (G.n : ℝ) * B ≤ (gridBound G N h : ℝ) := by
      unfold gridBound B
      have hceil := Nat.le_ceil ((G.n : ℝ) * (N : ℝ) * (1 + ∑ e : Fin G.E, |h e|))
      push_cast
      linarith
    have hleR : |(z i : ℝ)| ≤ (gridBound G N h : ℝ) := habs.trans hM
    rw [abs_le] at hleR
    exact ⟨by exact_mod_cast hleR.1, by exact_mod_cast hleR.2⟩

/-- Normalized grid count `Q_N(h) = |gridSet G N h| / N^n`. -/
noncomputable def Q_N (G : DiffGraph) (N : ℕ) (h : Fin G.E → ℝ) : ℝ :=
  ((gridSet G N h).card : ℝ) / (N : ℝ) ^ G.n

lemma Q_N_nonneg (G : DiffGraph) (N : ℕ) (h : Fin G.E → ℝ) : 0 ≤ Q_N G N h :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

lemma Q_N_eq_zero_of_neg_loop (G : DiffGraph) {N : ℕ} (hN : 1 ≤ N) {h : Fin G.E → ℝ}
    {e : Fin G.E} (hl : G.IsLoop e) (hneg : h e < 0) : Q_N G N h = 0 := by
  have hempty : gridSet G N h = ∅ := by
    ext z
    simp only [mem_gridSet, notMem_empty, iff_false, not_forall]
    refine ⟨e, ?_⟩
    rw [diffOpZ_of_isLoop G hl z, Int.cast_zero]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith [mul_neg_of_pos_of_neg hNpos hneg]
  simp [Q_N, hempty]

/-! ### Slab-count bound on nonloop edges -/

private lemma card_int_interval_bound (S : Finset ℤ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hdiff : ∀ a ∈ S, ∀ b ∈ S, (a : ℝ) - (b : ℝ) ≤ δ) : S.card ≤ ⌊δ⌋₊ + 1 := by
  by_cases hne : S.Nonempty
  · let a := S.min' hne
    let b := S.max' hne
    have habR : (b : ℝ) - (a : ℝ) ≤ δ := hdiff b (S.max'_mem hne) a (S.min'_mem hne)
    have hab_nat : (b - a).toNat ≤ ⌊δ⌋₊ := by
      have hba_nn : 0 ≤ b - a := sub_nonneg.mpr (S.min'_le b (S.max'_mem hne))
      rw [Nat.le_floor_iff hδ]
      have hcast : ((b - a).toNat : ℝ) = (b : ℝ) - (a : ℝ) := by
        have h1 : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg hba_nn
        exact_mod_cast h1
      linarith
    have hsub : S ⊆ Finset.Icc a b := fun x hx =>
      Finset.mem_Icc.mpr ⟨S.min'_le x hx, S.le_max' x hx⟩
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Icc] at hcard
    have hba_nn : 0 ≤ b - a := sub_nonneg.mpr (S.min'_le b (S.max'_mem hne))
    have h1 : (b + 1 - a).toNat = (b - a).toNat + 1 := by omega
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-- Number of points in `boxFinset G.n M` satisfying a slab constraint on a nonloop edge `e`. -/
lemma card_slab_le (G : DiffGraph) (M : ℕ) {e : Fin G.E} (hnl : ¬ G.IsLoop e)
    (lo hi : ℝ) (hlo : lo ≤ hi) :
    ((boxFinset G.n M).filter
      (fun z => lo ≤ (diffOpZ G e z : ℝ) ∧ (diffOpZ G e z : ℝ) ≤ hi)).card ≤
    (2 * M + 1) ^ (G.n - 1) * (⌊hi - lo⌋₊ + 2) := by
  classical
  have hex : ∃ i₀ : Fin G.n,
      (G.dst e = some i₀ ∧ G.src e ≠ some i₀) ∨ (G.src e = some i₀ ∧ G.dst e ≠ some i₀) := by
    cases hd : G.dst e with
    | some i =>
      refine ⟨i, Or.inl ⟨rfl, fun hs => hnl (hs.trans hd.symm)⟩⟩
    | none =>
      cases hs : G.src e with
      | none => exact (hnl (hs.trans hd.symm)).elim
      | some i => exact ⟨i, Or.inr ⟨rfl, by simp⟩⟩
  rcases hex with ⟨i₀, hi₀⟩
  let Rest := {j : Fin G.n // j ≠ i₀}
  let proj (z : Fin G.n → ℤ) : Rest → ℤ := fun j => z j.1
  let S := (boxFinset G.n M).filter
    (fun z => lo ≤ (diffOpZ G e z : ℝ) ∧ (diffOpZ G e z : ℝ) ≤ hi)
  let RestBox : Finset (Rest → ℤ) :=
    Fintype.piFinset (fun _ : Rest => Finset.Icc (-(M : ℤ)) (M : ℤ))
  have hmaps : ∀ z ∈ S, proj z ∈ RestBox := by
    intro z hz
    have hbox := mem_boxFinset.mp (mem_filter.mp hz).1
    simp only [RestBox, Fintype.mem_piFinset, Finset.mem_Icc, proj]
    intro j
    exact hbox j.1
  have hRestBox_card : RestBox.card = (2 * M + 1) ^ (G.n - 1) := by
    unfold RestBox
    rw [Fintype.card_piFinset]
    have hcard : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
      rw [Int.card_Icc]; omega
    have hcardR : Fintype.card Rest = G.n - 1 := by
      have h1 : Fintype.card {x : Fin G.n // x = i₀} = 1 := Fintype.card_unique
      have h2 := Fintype.card_subtype_compl (fun x : Fin G.n => x = i₀)
      rw [Fintype.card_fin, h1] at h2
      exact h2
    simp [hcard, hcardR]
  have hdecomp : S.card = ∑ r ∈ RestBox, (S.filter (fun z => proj z = r)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  change S.card ≤ _
  rw [hdecomp]
  calc
    ∑ r ∈ RestBox, (S.filter (fun z => proj z = r)).card
        ≤ ∑ _r ∈ RestBox, (⌊hi - lo⌋₊ + 2) := by
      refine Finset.sum_le_sum (fun r _ => ?_)
      let F := S.filter (fun z => proj z = r)
      let Vals : Finset ℤ := F.image (fun z => z i₀)
      have hcardF : F.card = Vals.card := by
        symm
        apply Finset.card_image_of_injOn
        intro z₁ hz₁ z₂ hz₂ hval
        have hr1 := (mem_filter.mp hz₁).2
        have hr2 := (mem_filter.mp hz₂).2
        funext j
        by_cases hj : j = i₀
        · subst hj; exact hval
        · exact congrFun (hr1.trans hr2.symm) ⟨j, hj⟩
      rw [hcardF]
      have hval_diff : ∀ a ∈ Vals, ∀ b ∈ Vals, (a : ℝ) - (b : ℝ) ≤ hi - lo := by
        intro a ha b hb
        rcases mem_image.mp ha with ⟨z₁, hz₁, rfl⟩
        rcases mem_image.mp hb with ⟨z₂, hz₂, rfl⟩
        have hs1 := (mem_filter.mp (mem_filter.mp hz₁).1).2
        have hs2 := (mem_filter.mp (mem_filter.mp hz₂).1).2
        have hr_eq : ∀ j : Fin G.n, j ≠ i₀ → z₁ j = z₂ j := fun j hj =>
          congrFun ((mem_filter.mp hz₁).2.trans (mem_filter.mp hz₂).2.symm) ⟨j, hj⟩
        have heq_other (u : Option (Fin G.n)) (hu : u ≠ some i₀) :
            evalVert z₁ u = evalVert z₂ u := by
          cases u with
          | none => rfl
          | some j => exact hr_eq j (fun e => hu (congrArg some e))
        rcases hi₀ with ⟨hdst, hsrc⟩ | ⟨hsrc, hdst⟩
        · have h1 : (diffOpZ G e z₁ : ℝ) - (diffOpZ G e z₂ : ℝ) = (z₁ i₀ : ℝ) - (z₂ i₀ : ℝ) := by
            unfold diffOpZ
            rw [hdst, heq_other (G.src e) hsrc]
            simp [evalVert]
          linarith
        · have h1 : (diffOpZ G e z₂ : ℝ) - (diffOpZ G e z₁ : ℝ) = (z₁ i₀ : ℝ) - (z₂ i₀ : ℝ) := by
            unfold diffOpZ
            rw [hsrc, heq_other (G.dst e) hdst]
            simp [evalVert]
          linarith
      have hle := card_int_interval_bound Vals (hi - lo) (sub_nonneg.mpr hlo) hval_diff
      omega
    _ = RestBox.card * (⌊hi - lo⌋₊ + 2) := by simp [Finset.sum_const, smul_eq_mul]
    _ = (2 * M + 1) ^ (G.n - 1) * (⌊hi - lo⌋₊ + 2) := by rw [hRestBox_card]

/-! ### Coarse-vs-fine uniform error bound and existence of limit `W_G` -/

noncomputable def gridErrConst (G : DiffGraph) (B : ℝ) : ℝ :=
  (G.E : ℝ) * (2 * (G.n : ℝ) * B + 5) ^ (G.n - 1) * 4

lemma gridErrConst_nonneg (G : DiffGraph) {B : ℝ} (hB : 0 ≤ B) : 0 ≤ gridErrConst G B := by
  unfold gridErrConst
  positivity

/-- Coarse-vs-fine comparison `|Q_{NL}(h) - Q_N(h)| ≤ gridErrConst G B / N`. -/
theorem abs_Q_mul_sub_Q_le (G : DiffGraph) {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L)
    {h : Fin G.E → ℝ} {B : ℝ} (hB1 : 1 ≤ B) (hB : ∀ e : Fin G.E, |h e| ≤ B) :
    |Q_N G (N * L) h - Q_N G N h| ≤ gridErrConst G B / (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  by_cases hn0 : G.n = 0
  · have hset_eq : gridSet G (N * L) h = gridSet G N h := by
      ext z
      rw [mem_gridSet, mem_gridSet]
      refine forall_congr' (fun e => ?_)
      have hzero : diffOpZ G e z = 0 := by
        unfold diffOpZ
        cases hd : G.dst e with
        | none =>
          cases hs : G.src e with
          | none => simp [evalVert]
          | some i => exact (Nat.not_lt_zero i.val (hn0 ▸ i.isLt)).elim
        | some i => exact (Nat.not_lt_zero i.val (hn0 ▸ i.isLt)).elim
      rw [hzero, Int.cast_zero, Nat.cast_mul, mul_assoc]
      constructor
      · intro h1
        have hhe : 0 ≤ h e := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h1 hNpos) hLpos
        exact mul_nonneg hNpos.le hhe
      · intro h1
        have hhe : 0 ≤ h e := nonneg_of_mul_nonneg_right h1 hNpos
        exact mul_nonneg hNpos.le (mul_nonneg hLpos.le hhe)
    have hpow1 : ((N * L : ℕ) : ℝ) ^ G.n = 1 := by rw [hn0, pow_zero]
    have hpow2 : (N : ℝ) ^ G.n = 1 := by rw [hn0, pow_zero]
    unfold Q_N
    rw [hset_eq, hpow1, hpow2]
    simp only [div_one, sub_self, abs_zero]
    exact div_nonneg (gridErrConst_nonneg G (by linarith)) hNpos.le
  · have hn_pos : 1 ≤ G.n := by omega
    let M : ℕ := ⌈(G.n : ℝ) * (N : ℝ) * B⌉₊ + 1
    let Fine := gridSet G (N * L) h
    let Coarse := gridSet G N h
    let Rem := Fintype.piFinset (fun _ : Fin G.n => Finset.Ico (0 : ℤ) (L : ℤ))
    have hRem_card : Rem.card = L ^ G.n := by
      unfold Rem
      rw [Fintype.card_piFinset]
      have hc : (Finset.Ico (0 : ℤ) (L : ℤ)).card = L := by rw [Int.card_Ico]; omega
      simp [hc]
    let splitZ (z : Fin G.n → ℤ) : (Fin G.n → ℤ) × (Fin G.n → ℤ) :=
      (fun i => z i / (L : ℤ), fun i => z i % (L : ℤ))
    let joinKR (p : (Fin G.n → ℤ) × (Fin G.n → ℤ)) : Fin G.n → ℤ :=
      fun i => (L : ℤ) * p.1 i + p.2 i
    have hjoin_split (z : Fin G.n → ℤ) : joinKR (splitZ z) = z := by
      funext i; dsimp [joinKR, splitZ]; exact Int.mul_ediv_add_emod (z i) (L : ℤ)
    have hsplit_join (k r : Fin G.n → ℤ) (hr : r ∈ Rem) : splitZ (joinKR (k, r)) = (k, r) := by
      have hri : ∀ i, 0 ≤ r i ∧ r i < (L : ℤ) := fun i =>
        Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hr i)
      apply Prod.ext <;> funext i <;> dsimp [splitZ, joinKR]
      · have h1 := hri i
        rw [Int.mul_add_ediv_left _ _ (by omega : (L : ℤ) ≠ 0), Int.ediv_eq_zero_of_lt h1.1 h1.2,
          add_zero]
      · have h1 := hri i
        rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt h1.1 h1.2]
    let Bad : Finset (Fin G.n → ℤ) :=
      (boxFinset G.n M).filter (fun k =>
        ∃ e : Fin G.E, ¬ G.IsLoop e ∧
          (N : ℝ) * h e - 1 ≤ (diffOpZ G e k : ℝ) ∧ (diffOpZ G e k : ℝ) ≤ (N : ℝ) * h e + 1)
    have hdiff_r (r : Fin G.n → ℤ) (hr : r ∈ Rem) (e : Fin G.E) :
        -(L : ℤ) < diffOpZ G e r ∧ diffOpZ G e r < (L : ℤ) := by
      have hri : ∀ i, 0 ≤ r i ∧ r i < (L : ℤ) := fun i =>
        Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hr i)
      have hv : ∀ u : Option (Fin G.n), 0 ≤ evalVert r u ∧ evalVert r u < (L : ℤ) := by
        intro u; cases u with
        | none => simp [evalVert]; omega
        | some i => exact hri i
      have h1 := hv (G.dst e)
      have h2 := hv (G.src e)
      unfold diffOpZ
      omega
    have hdiff_join (k r : Fin G.n → ℤ) (e : Fin G.E) :
        diffOpZ G e (joinKR (k, r)) = (L : ℤ) * diffOpZ G e k + diffOpZ G e r := by
      unfold diffOpZ
      cases G.dst e <;> cases G.src e <;> simp [evalVert, joinKR] <;> ring
    have hdisagree_in_bad (k r : Fin G.n → ℤ) (hr : r ∈ Rem)
        (hdiff_mem : (joinKR (k, r) ∈ Fine ∧ k ∉ Coarse) ∨ (k ∈ Coarse ∧ joinKR (k, r) ∉ Fine)) :
        k ∈ Bad := by
      have hk_box : k ∈ boxFinset G.n M := by
        rw [mem_boxFinset]
        rcases hdiff_mem with ⟨hF, _⟩ | ⟨hC, _⟩
        · have hFz := (mem_gridSet G (N * L) h _).mp hF
          have hbound_z : ∀ e : Fin G.E,
              diffOp G e (fun i => (joinKR (k, r) i : ℝ)) ≤ ((N * L : ℕ) : ℝ) * B := by
            intro e
            rw [← diffOpZ_cast]
            exact (hFz e).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB e))
              (Nat.cast_nonneg _))
          intro i
          have habs := abs_coord_le_of_diffOp_le G (by positivity) hbound_z i
          have hri : 0 ≤ r i ∧ r i < (L : ℤ) := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hr i)
          have hL_abs : (L : ℝ) * |(k i : ℝ)| ≤ (G.n : ℝ) * ((N * L : ℕ) : ℝ) * B + (L : ℝ) := by
            have h1 : |(joinKR (k, r) i : ℝ)| ≤ (G.n : ℝ) * (((N * L : ℕ) : ℝ) * B) := habs
            have h2 : (joinKR (k, r) i : ℝ) = (L : ℝ) * (k i : ℝ) + (r i : ℝ) := by
              simp [joinKR]
            have h3 : |(r i : ℝ)| ≤ (L : ℝ) := by
              rw [abs_le]; constructor <;>
                [linarith [show (0 : ℝ) ≤ (r i : ℝ) by exact_mod_cast hri.1];
                 exact le_of_lt (by exact_mod_cast hri.2)]
            have h4 : |(L : ℝ) * (k i : ℝ)| ≤ |(joinKR (k, r) i : ℝ)| + |(r i : ℝ)| := by
              have heq : (L : ℝ) * (k i : ℝ) = (joinKR (k, r) i : ℝ) - (r i : ℝ) := by linarith
              rw [heq]; exact abs_sub _ _
            rw [abs_mul, abs_of_pos hLpos] at h4
            linarith
          have hdiv : |(k i : ℝ)| ≤ (G.n : ℝ) * (N : ℝ) * B + 1 := by
            have hrew : (G.n : ℝ) * ((N * L : ℕ) : ℝ) * B + (L : ℝ) =
                (L : ℝ) * ((G.n : ℝ) * (N : ℝ) * B + 1) := by push_cast; ring
            rw [hrew] at hL_abs
            exact le_of_mul_le_mul_left hL_abs hLpos
          have hMle : (G.n : ℝ) * (N : ℝ) * B + 1 ≤ (M : ℝ) := by
            unfold M; push_cast; linarith [Nat.le_ceil ((G.n : ℝ) * (N : ℝ) * B)]
          have hleM := abs_le.mp (hdiv.trans hMle)
          exact ⟨by exact_mod_cast hleM.1, by exact_mod_cast hleM.2⟩
        · have hCz := (mem_gridSet G N h k).mp hC
          have hbound_k : ∀ e : Fin G.E, diffOp G e (fun i => (k i : ℝ)) ≤ (N : ℝ) * B := by
            intro e
            rw [← diffOpZ_cast]
            exact (hCz e).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB e))
              (Nat.cast_nonneg _))
          intro i
          have habs := abs_coord_le_of_diffOp_le G (by positivity) hbound_k i
          have hMle : (G.n : ℝ) * ((N : ℝ) * B) ≤ (M : ℝ) := by
            unfold M; push_cast; linarith [Nat.le_ceil ((G.n : ℝ) * (N : ℝ) * B)]
          have hleM := abs_le.mp (habs.trans hMle)
          exact ⟨by exact_mod_cast hleM.1, by exact_mod_cast hleM.2⟩
      refine mem_filter.mpr ⟨hk_box, ?_⟩
      rcases hdiff_mem with ⟨hF, hnotC⟩ | ⟨hC, hnotF⟩
      · have hFz := (mem_gridSet G (N * L) h _).mp hF
        rw [mem_gridSet] at hnotC
        push Not at hnotC
        rcases hnotC with ⟨e, hegt⟩
        have hFe := hFz e
        rw [hdiff_join] at hFe
        have hnl : ¬ G.IsLoop e := by
          intro hl
          rw [diffOpZ_of_isLoop G hl k, Int.cast_zero] at hegt
          rw [diffOpZ_of_isLoop G hl k, diffOpZ_of_isLoop G hl r] at hFe
          simp only [mul_zero, add_zero, Int.cast_zero, Nat.cast_mul] at hFe
          nlinarith [hLpos]
        have hdr := hdiff_r r hr e
        have hdrR : -(L : ℝ) < (diffOpZ G e r : ℝ) := by exact_mod_cast hdr.1
        have hFeR : (L : ℝ) * (diffOpZ G e k : ℝ) + (diffOpZ G e r : ℝ) ≤
            (L : ℝ) * ((N : ℝ) * h e) := by
          push_cast at hFe ⊢; linarith
        refine ⟨e, hnl, by linarith, ?_⟩
        nlinarith [hLpos]
      · have hCz := (mem_gridSet G N h k).mp hC
        rw [mem_gridSet] at hnotF
        push Not at hnotF
        rcases hnotF with ⟨e, hegt⟩
        have hCe := hCz e
        rw [hdiff_join] at hegt
        have hnl : ¬ G.IsLoop e := by
          intro hl
          rw [diffOpZ_of_isLoop G hl k, Int.cast_zero] at hCe
          rw [diffOpZ_of_isLoop G hl k, diffOpZ_of_isLoop G hl r] at hegt
          simp only [mul_zero, add_zero, Int.cast_zero, Nat.cast_mul] at hegt
          nlinarith [hLpos]
        have hdr := hdiff_r r hr e
        have hdrR : (diffOpZ G e r : ℝ) < (L : ℝ) := by exact_mod_cast hdr.2
        have hgtR : (L : ℝ) * ((N : ℝ) * h e) <
            (L : ℝ) * (diffOpZ G e k : ℝ) + (diffOpZ G e r : ℝ) := by
          push_cast at hegt ⊢; linarith
        refine ⟨e, hnl, ?_, by linarith⟩
        nlinarith [hLpos]
    have hFine_le : Fine.card ≤ Coarse.card * L ^ G.n + Bad.card * L ^ G.n := by
      have hsub : Fine ⊆ (Coarse ×ˢ Rem).image joinKR ∪ (Bad ×ˢ Rem).image joinKR := by
        intro z hz
        let p := splitZ z
        have hr : p.2 ∈ Rem := by
          simp only [Rem, Fintype.mem_piFinset, Finset.mem_Ico, p, splitZ]
          intro i
          exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
        by_cases hk : p.1 ∈ Coarse
        · exact mem_union_left _ (mem_image.mpr ⟨p, mem_product.mpr ⟨hk, hr⟩, hjoin_split z⟩)
        · have hbad : p.1 ∈ Bad := hdisagree_in_bad p.1 p.2 hr (Or.inl ⟨by rwa [hjoin_split], hk⟩)
          exact mem_union_right _ (mem_image.mpr ⟨p, mem_product.mpr ⟨hbad, hr⟩, hjoin_split z⟩)
      calc
        Fine.card ≤ ((Coarse ×ˢ Rem).image joinKR ∪ (Bad ×ˢ Rem).image joinKR).card :=
          Finset.card_le_card hsub
        _ ≤ ((Coarse ×ˢ Rem).image joinKR).card + ((Bad ×ˢ Rem).image joinKR).card :=
          Finset.card_union_le _ _
        _ ≤ (Coarse ×ˢ Rem).card + (Bad ×ˢ Rem).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = Coarse.card * L ^ G.n + Bad.card * L ^ G.n := by
          rw [Finset.card_product, Finset.card_product, hRem_card]
    have hCoarse_le : Coarse.card * L ^ G.n ≤ Fine.card + Bad.card * L ^ G.n := by
      have hsub : (Coarse ×ˢ Rem).image joinKR ⊆ Fine ∪ (Bad ×ˢ Rem).image joinKR := by
        intro z hz
        rcases mem_image.mp hz with ⟨⟨k, r⟩, hkr, rfl⟩
        rcases mem_product.mp hkr with ⟨hk, hr⟩
        by_cases hF : joinKR (k, r) ∈ Fine
        · exact mem_union_left _ hF
        · have hbad : k ∈ Bad := hdisagree_in_bad k r hr (Or.inr ⟨hk, hF⟩)
          exact mem_union_right _ (mem_image.mpr ⟨(k, r), mem_product.mpr ⟨hbad, hr⟩, rfl⟩)
      have hcard_img : ((Coarse ×ˢ Rem).image joinKR).card = Coarse.card * L ^ G.n := by
        rw [Finset.card_image_of_injOn (fun p₁ hp₁ p₂ hp₂ heq => by
          have hr1 := (mem_product.mp (mem_coe.mp hp₁)).2
          have hr2 := (mem_product.mp (mem_coe.mp hp₂)).2
          have h1 := hsplit_join p₁.1 p₁.2 hr1
          have h2 := hsplit_join p₂.1 p₂.2 hr2
          rw [heq] at h1
          exact h1.symm.trans h2), Finset.card_product, hRem_card]
      calc
        Coarse.card * L ^ G.n = ((Coarse ×ˢ Rem).image joinKR).card := hcard_img.symm
        _ ≤ (Fine ∪ (Bad ×ˢ Rem).image joinKR).card := Finset.card_le_card hsub
        _ ≤ Fine.card + ((Bad ×ˢ Rem).image joinKR).card := Finset.card_union_le _ _
        _ ≤ Fine.card + (Bad ×ˢ Rem).card := Nat.add_le_add_left Finset.card_image_le _
        _ = Fine.card + Bad.card * L ^ G.n := by rw [Finset.card_product, hRem_card]
    have hBad_card : Bad.card ≤ G.E * ((2 * M + 1) ^ (G.n - 1) * 4) := by
      let Slab (e : Fin G.E) : Finset (Fin G.n → ℤ) :=
        if G.IsLoop e then ∅ else
          (boxFinset G.n M).filter (fun k =>
            (N : ℝ) * h e - 1 ≤ (diffOpZ G e k : ℝ) ∧ (diffOpZ G e k : ℝ) ≤ (N : ℝ) * h e + 1)
      have hBad_sub : Bad ⊆ Finset.univ.biUnion Slab := by
        intro k hk
        rcases mem_filter.mp hk with ⟨hbox, e, hnl, hlo, hhi⟩
        refine mem_biUnion.mpr ⟨e, mem_univ e, ?_⟩
        simp only [Slab, hnl, ite_false, mem_filter]
        exact ⟨hbox, hlo, hhi⟩
      have hSlab_le (e : Fin G.E) : (Slab e).card ≤ (2 * M + 1) ^ (G.n - 1) * 4 := by
        by_cases hl : G.IsLoop e
        · simp [Slab, hl]
        · simp only [Slab, hl, ite_false]
          have h1 := card_slab_le G M hl ((N : ℝ) * h e - 1) ((N : ℝ) * h e + 1) (by linarith)
          have hfl : ⌊((N : ℝ) * h e + 1) - ((N : ℝ) * h e - 1)⌋₊ = 2 := by
            have heq : ((N : ℝ) * h e + 1) - ((N : ℝ) * h e - 1) = (2 : ℕ) := by push_cast; ring
            rw [heq, Nat.floor_natCast]
          rw [hfl] at h1
          exact h1
      calc
        Bad.card ≤ (Finset.univ.biUnion Slab).card := Finset.card_le_card hBad_sub
        _ ≤ ∑ e : Fin G.E, (Slab e).card := Finset.card_biUnion_le
        _ ≤ ∑ _e : Fin G.E, ((2 * M + 1) ^ (G.n - 1) * 4) :=
          Finset.sum_le_sum (fun e _ => hSlab_le e)
        _ = G.E * ((2 * M + 1) ^ (G.n - 1) * 4) := by simp [Finset.sum_const, smul_eq_mul]
    have hM_le : (2 * M + 1 : ℝ) ≤ (2 * (G.n : ℝ) * B + 5) * (N : ℝ) := by
      have hceil_lt : (⌈(G.n : ℝ) * (N : ℝ) * B⌉₊ : ℝ) < (G.n : ℝ) * (N : ℝ) * B + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hMeq : (M : ℝ) = (⌈(G.n : ℝ) * (N : ℝ) * B⌉₊ : ℝ) + 1 := by simp [M]
      nlinarith
    have hBadR : (Bad.card : ℝ) / (N : ℝ) ^ G.n ≤ gridErrConst G B / (N : ℝ) := by
      have h1 : (Bad.card : ℝ) ≤ (G.E : ℝ) * ((2 * (M : ℝ) + 1) ^ (G.n - 1) * 4) := by
        exact_mod_cast hBad_card
      have h2 : (2 * (M : ℝ) + 1) ^ (G.n - 1) ≤
          ((2 * (G.n : ℝ) * B + 5) * (N : ℝ)) ^ (G.n - 1) :=
        pow_le_pow_left₀ (by positivity) hM_le _
      have h3 : (Bad.card : ℝ) ≤ gridErrConst G B * (N : ℝ) ^ (G.n - 1) := by
        unfold gridErrConst
        rw [mul_pow] at h2
        have h4 : (G.E : ℝ) * ((2 * (M : ℝ) + 1) ^ (G.n - 1) * 4) ≤
            (G.E : ℝ) * (((2 * (G.n : ℝ) * B + 5) ^ (G.n - 1) * (N : ℝ) ^ (G.n - 1)) * 4) := by
          gcongr
        linarith
      have hpow_split : (N : ℝ) ^ G.n = (N : ℝ) ^ (G.n - 1) * (N : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hn_pos]
      rw [hpow_split, div_le_iff₀ (mul_pos (pow_pos hNpos _) hNpos)]
      have heq : gridErrConst G B / (N : ℝ) * ((N : ℝ) ^ (G.n - 1) * (N : ℝ)) =
          gridErrConst G B * (N : ℝ) ^ (G.n - 1) := by
        field_simp [hNpos.ne']
      linarith
    have hQdiff : |Q_N G (N * L) h - Q_N G N h| ≤ (Bad.card : ℝ) / (N : ℝ) ^ G.n := by
      unfold Q_N
      have hFineR : (Fine.card : ℝ) ≤ (Coarse.card : ℝ) * (L : ℝ) ^ G.n +
          (Bad.card : ℝ) * (L : ℝ) ^ G.n := by exact_mod_cast hFine_le
      have hCoarseR : (Coarse.card : ℝ) * (L : ℝ) ^ G.n ≤ (Fine.card : ℝ) +
          (Bad.card : ℝ) * (L : ℝ) ^ G.n := by exact_mod_cast hCoarse_le
      have hden_pos : (0 : ℝ) < (N : ℝ) ^ G.n * (L : ℝ) ^ G.n :=
        mul_pos (pow_pos hNpos _) (pow_pos hLpos _)
      have hNL : ((N * L : ℕ) : ℝ) ^ G.n = (N : ℝ) ^ G.n * (L : ℝ) ^ G.n := by
        rw [Nat.cast_mul, mul_pow]
      change |(Fine.card : ℝ) / ((N * L : ℕ) : ℝ) ^ G.n - (Coarse.card : ℝ) / (N : ℝ) ^ G.n| ≤
        (Bad.card : ℝ) / (N : ℝ) ^ G.n
      rw [hNL, abs_le]
      constructor
      · have hLpow : (0 : ℝ) < (L : ℝ) ^ G.n := pow_pos hLpos _
        have hNpow : (0 : ℝ) < (N : ℝ) ^ G.n := pow_pos hNpos _
        rw [le_sub_iff_add_le]
        have hrew : -((Bad.card : ℝ) / (N : ℝ) ^ G.n) + (Coarse.card : ℝ) / (N : ℝ) ^ G.n =
            ((Coarse.card : ℝ) * (L : ℝ) ^ G.n - (Bad.card : ℝ) * (L : ℝ) ^ G.n) /
              ((N : ℝ) ^ G.n * (L : ℝ) ^ G.n) := by
          field_simp [hNpow.ne', hLpow.ne']
          ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
      · have hLpow : (0 : ℝ) < (L : ℝ) ^ G.n := pow_pos hLpos _
        have hNpow : (0 : ℝ) < (N : ℝ) ^ G.n := pow_pos hNpos _
        rw [sub_le_iff_le_add]
        have hrew : (Bad.card : ℝ) / (N : ℝ) ^ G.n + (Coarse.card : ℝ) / (N : ℝ) ^ G.n =
            ((Coarse.card : ℝ) * (L : ℝ) ^ G.n + (Bad.card : ℝ) * (L : ℝ) ^ G.n) /
              ((N : ℝ) ^ G.n * (L : ℝ) ^ G.n) := by
          field_simp [hNpow.ne', hLpow.ne']
          ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    exact hQdiff.trans hBadR

/-- The grid-count limit `W_G(h) = lim_{N → ∞} Q_N(h)`. -/
noncomputable def W_G (G : DiffGraph) (h : Fin G.E → ℝ) : ℝ :=
  limUnder atTop (fun N => Q_N G N h)

theorem tendsto_Q_N_W_G (G : DiffGraph) (h : Fin G.E → ℝ) :
    Tendsto (fun N => Q_N G N h) atTop (nhds (W_G G h)) := by
  let B : ℝ := 1 + ∑ e : Fin G.E, |h e|
  have hB1 : 1 ≤ B := by
    have : 0 ≤ ∑ e : Fin G.E, |h e| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hB : ∀ e : Fin G.E, |h e| ≤ B := fun e => by
    have h1 : |h e| ≤ ∑ f : Fin G.E, |h f| :=
      Finset.single_le_sum (f := fun f => |h f|) (fun _ _ => abs_nonneg _) (mem_univ e)
    linarith
  have hcauchy : CauchySeq (fun N => Q_N G N h) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let C : ℝ := gridErrConst G B + 1
    have hCpos : 0 < C := by linarith [gridErrConst_nonneg G (by linarith : 0 ≤ B)]
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C / ε)
    refine ⟨max N₀ 1, fun m hm n hn => ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have h1 := abs_Q_mul_sub_Q_le G hm1 hn1 hB1 hB
    have h2 := abs_Q_mul_sub_Q_le G hn1 hm1 hB1 hB
    rw [Nat.mul_comm n m] at h2
    have hdist : |Q_N G m h - Q_N G n h| ≤
        gridErrConst G B / (m : ℝ) + gridErrConst G B / (n : ℝ) := by
      calc
        |Q_N G m h - Q_N G n h|
            = |(Q_N G m h - Q_N G (m * n) h) + (Q_N G (m * n) h - Q_N G n h)| := by ring_nf
        _ ≤ |Q_N G m h - Q_N G (m * n) h| + |Q_N G (m * n) h - Q_N G n h| := abs_add_le _ _
        _ = |Q_N G (m * n) h - Q_N G m h| + |Q_N G (m * n) h - Q_N G n h| := by rw [abs_sub_comm]
        _ ≤ gridErrConst G B / (m : ℝ) + gridErrConst G B / (n : ℝ) := add_le_add h1 h2
    have hm_gt : 2 * C / ε < (m : ℝ) :=
      hN₀.trans_le (by exact_mod_cast (le_trans (le_max_left _ _) hm))
    have hn_gt : 2 * C / ε < (n : ℝ) :=
      hN₀.trans_le (by exact_mod_cast (le_trans (le_max_left _ _) hn))
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hbound_m : gridErrConst G B / (m : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hmpos]
      have hcm : 2 * C < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm_gt
      have hge : gridErrConst G B < C := by linarith
      nlinarith
    have hbound_n : gridErrConst G B / (n : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hnpos]
      have hcn : 2 * C < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn_gt
      have hge : gridErrConst G B < C := by linarith
      nlinarith
    rw [Real.dist_eq]
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have heq : W_G G h = L := hL.limUnder_eq
  rwa [heq]

/-- Uniform `O(1/N)` convergence rate `|Q_N(h) - W_G(h)| ≤ gridErrConst G B / N`. -/
theorem abs_Q_sub_W_le (G : DiffGraph) {N : ℕ} (hN : 1 ≤ N)
    {h : Fin G.E → ℝ} {B : ℝ} (hB1 : 1 ≤ B) (hB : ∀ e : Fin G.E, |h e| ≤ B) :
    |Q_N G N h - W_G G h| ≤ gridErrConst G B / (N : ℝ) := by
  have htend : Tendsto (fun L : ℕ => |Q_N G (N * L) h - Q_N G N h|) atTop
      (nhds |W_G G h - Q_N G N h|) := by
    have hsub : Tendsto (fun L : ℕ => Q_N G (N * L) h) atTop (nhds (W_G G h)) := by
      refine (tendsto_Q_N_W_G G h).comp ?_
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨b, fun L hL => le_trans hL (Nat.le_mul_of_pos_left L hN)⟩
    exact (hsub.sub tendsto_const_nhds).abs
  have hle : |W_G G h - Q_N G N h| ≤ gridErrConst G B / (N : ℝ) :=
    le_of_tendsto htend (by
      filter_upwards [Filter.eventually_ge_atTop 1] with L hL
      exact abs_Q_mul_sub_Q_le G hN hL hB1 hB)
  rwa [abs_sub_comm]

lemma W_G_nonneg (G : DiffGraph) (h : Fin G.E → ℝ) : 0 ≤ W_G G h :=
  ge_of_tendsto (tendsto_Q_N_W_G G h) (Eventually.of_forall (fun N => Q_N_nonneg G N h))

lemma W_G_mono (G : DiffGraph) {h h' : Fin G.E → ℝ} (hle : ∀ e, h e ≤ h' e) :
    W_G G h ≤ W_G G h' := by
  refine le_of_tendsto_of_tendsto (tendsto_Q_N_W_G G h) (tendsto_Q_N_W_G G h') ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  unfold Q_N
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg N) _)
  exact_mod_cast Finset.card_le_card (fun z hz => by
    rw [mem_gridSet] at hz ⊢
    intro e
    exact (hz e).trans (mul_le_mul_of_nonneg_left (hle e) (Nat.cast_nonneg N)))

lemma W_G_eq_zero_of_neg_loop (G : DiffGraph) {h : Fin G.E → ℝ}
    {e : Fin G.E} (hl : G.IsLoop e) (hneg : h e < 0) : W_G G h = 0 := by
  have hev : (fun N => Q_N G N h) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact Q_N_eq_zero_of_neg_loop G hN hl hneg
  exact tendsto_nhds_unique (tendsto_Q_N_W_G G h) ((tendsto_congr' hev).mpr tendsto_const_nhds)

/-! ### Lipschitz continuity, homogeneity, potential translation, strict positivity -/

/-- Lipschitz bound for `W_G` when loop truth values agree. -/
theorem abs_W_sub_W_le (G : DiffGraph) {h h' : Fin G.E → ℝ} {B δ : ℝ}
    (hB1 : 1 ≤ B) (hδ0 : 0 ≤ δ)
    (hBh : ∀ e, |h e| ≤ B) (hBh' : ∀ e, |h' e| ≤ B)
    (hdiff : ∀ e, |h' e - h e| ≤ δ)
    (hloop : ∀ e, G.IsLoop e → (0 ≤ h e ↔ 0 ≤ h' e)) :
    |W_G G h' - W_G G h| ≤ (G.E : ℝ) * (2 * (G.n : ℝ) * B + 5) ^ (G.n - 1) * (2 * δ) := by
  classical
  by_cases hn0 : G.n = 0
  · have hQeq : ∀ N ≥ 1, Q_N G N h' = Q_N G N h := by
      intro N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hset : gridSet G N h' = gridSet G N h := by
        ext z
        rw [mem_gridSet, mem_gridSet]
        refine forall_congr' (fun e => ?_)
        have hnl : G.IsLoop e := by
          unfold DiffGraph.IsLoop
          cases hd : G.dst e with
          | none =>
            cases hs : G.src e with
            | none => rfl
            | some i => exact (Nat.not_lt_zero i.val (hn0 ▸ i.isLt)).elim
          | some i => exact (Nat.not_lt_zero i.val (hn0 ▸ i.isLt)).elim
        rw [diffOpZ_of_isLoop G hnl z, Int.cast_zero]
        have hiff := (hloop e hnl).symm
        constructor <;> intro hle
        · exact mul_nonneg hNpos.le (hiff.mp (nonneg_of_mul_nonneg_right hle hNpos))
        · exact mul_nonneg hNpos.le (hiff.mpr (nonneg_of_mul_nonneg_right hle hNpos))
      simp [Q_N, hset]
    have hWeq : W_G G h' = W_G G h :=
      tendsto_nhds_unique (tendsto_Q_N_W_G G h')
        ((tendsto_congr' (by filter_upwards [eventually_ge_atTop 1] with N hN; exact hQeq N hN)).mpr
          (tendsto_Q_N_W_G G h))
    rw [hWeq, sub_self, abs_zero]
    positivity
  · have hn_pos : 1 ≤ G.n := by omega
    have hstep (N : ℕ) (hN : 1 ≤ N) :
        |Q_N G N h' - Q_N G N h| ≤
          (G.E : ℝ) * (2 * (G.n : ℝ) * B + 5) ^ (G.n - 1) * (2 * δ + 2 / (N : ℝ)) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      let M : ℕ := ⌈(G.n : ℝ) * (N : ℝ) * B⌉₊ + 1
      let S1 := gridSet G N h
      let S2 := gridSet G N h'
      let Slab (e : Fin G.E) : Finset (Fin G.n → ℤ) :=
        if G.IsLoop e then ∅ else
          (boxFinset G.n M).filter (fun z =>
            (N : ℝ) * h e - (N : ℝ) * δ ≤ (diffOpZ G e z : ℝ) ∧
            (diffOpZ G e z : ℝ) ≤ (N : ℝ) * h e + (N : ℝ) * δ)
      let Bad := Finset.univ.biUnion Slab
      have hbox_mem {k : Fin G.E → ℝ} (hBk : ∀ e, |k e| ≤ B) {z : Fin G.n → ℤ}
          (hz : z ∈ gridSet G N k) : z ∈ boxFinset G.n M := by
        rw [mem_boxFinset]
        have hkz := (mem_gridSet G N k z).mp hz
        have hbd : ∀ e, diffOp G e (fun i => (z i : ℝ)) ≤ (N : ℝ) * B := fun e => by
          rw [← diffOpZ_cast]
          exact (hkz e).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hBk e))
            (Nat.cast_nonneg _))
        intro i
        have habs := abs_coord_le_of_diffOp_le G (by positivity) hbd i
        have hMle : (G.n : ℝ) * ((N : ℝ) * B) ≤ (M : ℝ) := by
          unfold M; push_cast; linarith [Nat.le_ceil ((G.n : ℝ) * (N : ℝ) * B)]
        have hleM := abs_le.mp (habs.trans hMle)
        exact ⟨by exact_mod_cast hleM.1, by exact_mod_cast hleM.2⟩
      have hS1_sub : S1 ⊆ S2 ∪ Bad := by
        intro z hz
        by_cases hz2 : z ∈ S2
        · exact mem_union_left _ hz2
        · refine mem_union_right _ ?_
          have h1 := (mem_gridSet G N h z).mp hz
          rw [mem_gridSet] at hz2; push Not at hz2
          rcases hz2 with ⟨e, hegt⟩
          have hnl : ¬ G.IsLoop e := by
            intro hl
            have ha := h1 e
            rw [diffOpZ_of_isLoop G hl z, Int.cast_zero] at ha hegt
            have h0 : 0 ≤ h e := nonneg_of_mul_nonneg_right ha hNpos
            have h0' : 0 ≤ h' e := (hloop e hl).mp h0
            linarith [mul_nonneg hNpos.le h0']
          refine mem_biUnion.mpr ⟨e, mem_univ e, ?_⟩
          simp only [Slab, hnl, ite_false, mem_filter]
          have hde := abs_le.mp (hdiff e)
          have hmul1 : (N : ℝ) * (h e - δ) ≤ (N : ℝ) * h' e :=
            mul_le_mul_of_nonneg_left (by linarith) hNpos.le
          exact ⟨hbox_mem hBh hz, by linarith, by linarith [h1 e, mul_nonneg hNpos.le hδ0]⟩
      have hS2_sub : S2 ⊆ S1 ∪ Bad := by
        intro z hz
        by_cases hz1 : z ∈ S1
        · exact mem_union_left _ hz1
        · refine mem_union_right _ ?_
          have h2 := (mem_gridSet G N h' z).mp hz
          rw [mem_gridSet] at hz1; push Not at hz1
          rcases hz1 with ⟨e, hegt⟩
          have hnl : ¬ G.IsLoop e := by
            intro hl
            have ha := h2 e
            rw [diffOpZ_of_isLoop G hl z, Int.cast_zero] at ha hegt
            have h0' : 0 ≤ h' e := nonneg_of_mul_nonneg_right ha hNpos
            have h0 : 0 ≤ h e := (hloop e hl).mpr h0'
            linarith [mul_nonneg hNpos.le h0]
          refine mem_biUnion.mpr ⟨e, mem_univ e, ?_⟩
          simp only [Slab, hnl, ite_false, mem_filter]
          have hde := abs_le.mp (hdiff e)
          have hmul2 : (N : ℝ) * h' e ≤ (N : ℝ) * (h e + δ) :=
            mul_le_mul_of_nonneg_left (by linarith) hNpos.le
          exact ⟨hbox_mem hBh' hz, by linarith [mul_nonneg hNpos.le hδ0], by linarith [h2 e]⟩
      have hBad_card : Bad.card ≤ G.E * ((2 * M + 1) ^ (G.n - 1) * (⌊2 * (N : ℝ) * δ⌋₊ + 2)) := by
        have hSlab_le (e : Fin G.E) :
            (Slab e).card ≤ (2 * M + 1) ^ (G.n - 1) * (⌊2 * (N : ℝ) * δ⌋₊ + 2) := by
          by_cases hl : G.IsLoop e
          · simp [Slab, hl]
          · simp only [Slab, hl, ite_false]
            have h1 := card_slab_le G M hl ((N : ℝ) * h e - (N : ℝ) * δ)
              ((N : ℝ) * h e + (N : ℝ) * δ) (by nlinarith [hNpos, hδ0])
            have heq : ((N : ℝ) * h e + (N : ℝ) * δ) - ((N : ℝ) * h e - (N : ℝ) * δ) =
                2 * (N : ℝ) * δ := by ring
            rwa [heq] at h1
        calc
          Bad.card ≤ ∑ e : Fin G.E, (Slab e).card := Finset.card_biUnion_le
          _ ≤ ∑ _e : Fin G.E, ((2 * M + 1) ^ (G.n - 1) * (⌊2 * (N : ℝ) * δ⌋₊ + 2)) :=
            Finset.sum_le_sum (fun e _ => hSlab_le e)
          _ = G.E * ((2 * M + 1) ^ (G.n - 1) * (⌊2 * (N : ℝ) * δ⌋₊ + 2)) := by
            simp [Finset.sum_const, smul_eq_mul]
      have hdiff_card : |(S2.card : ℝ) - (S1.card : ℝ)| ≤ (Bad.card : ℝ) := by
        have h1 : S1.card ≤ S2.card + Bad.card :=
          (Finset.card_le_card hS1_sub).trans (Finset.card_union_le _ _)
        have h2 : S2.card ≤ S1.card + Bad.card :=
          (Finset.card_le_card hS2_sub).trans (Finset.card_union_le _ _)
        have h1R : (S1.card : ℝ) ≤ (S2.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast h1
        have h2R : (S2.card : ℝ) ≤ (S1.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hM_le : (2 * (M : ℝ) + 1) ≤ (2 * (G.n : ℝ) * B + 5) * (N : ℝ) := by
        have hceil_lt : (⌈(G.n : ℝ) * (N : ℝ) * B⌉₊ : ℝ) < (G.n : ℝ) * (N : ℝ) * B + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hMeq : (M : ℝ) = (⌈(G.n : ℝ) * (N : ℝ) * B⌉₊ : ℝ) + 1 := by simp [M]
        nlinarith
      have hfl_le : ((⌊2 * (N : ℝ) * δ⌋₊ + 2 : ℕ) : ℝ) ≤ (2 * δ + 2 / (N : ℝ)) * (N : ℝ) := by
        have h1 : (⌊2 * (N : ℝ) * δ⌋₊ : ℝ) ≤ 2 * (N : ℝ) * δ := Nat.floor_le (by positivity)
        have heq : (2 * δ + 2 / (N : ℝ)) * (N : ℝ) = 2 * (N : ℝ) * δ + 2 := by
          field_simp [hNpos.ne']
        push_cast
        linarith
      have hBadR : (Bad.card : ℝ) ≤
          (G.E : ℝ) * (2 * (G.n : ℝ) * B + 5) ^ (G.n - 1) * (2 * δ + 2 / (N : ℝ)) * (N : ℝ) ^ G.n := by
        have h1 : (Bad.card : ℝ) ≤ (G.E : ℝ) *
            ((2 * (M : ℝ) + 1) ^ (G.n - 1) * ((⌊2 * (N : ℝ) * δ⌋₊ + 2 : ℕ) : ℝ)) := by
          exact_mod_cast hBad_card
        have h2 : (2 * (M : ℝ) + 1) ^ (G.n - 1) ≤
            ((2 * (G.n : ℝ) * B + 5) * (N : ℝ)) ^ (G.n - 1) :=
          pow_le_pow_left₀ (by positivity) hM_le _
        have h3 : (2 * (M : ℝ) + 1) ^ (G.n - 1) * ((⌊2 * (N : ℝ) * δ⌋₊ + 2 : ℕ) : ℝ) ≤
            ((2 * (G.n : ℝ) * B + 5) * (N : ℝ)) ^ (G.n - 1) *
              ((2 * δ + 2 / (N : ℝ)) * (N : ℝ)) :=
          mul_le_mul h2 hfl_le (by positivity) (by positivity)
        have hpow : (N : ℝ) ^ (G.n - 1) * (N : ℝ) = (N : ℝ) ^ G.n := by
          rw [← pow_succ, Nat.sub_add_cancel hn_pos]
        calc
          (Bad.card : ℝ) ≤ (G.E : ℝ) *
              (((2 * (G.n : ℝ) * B + 5) * (N : ℝ)) ^ (G.n - 1) *
                ((2 * δ + 2 / (N : ℝ)) * (N : ℝ))) := h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          _ = (G.E : ℝ) * (2 * (G.n : ℝ) * B + 5) ^ (G.n - 1) * (2 * δ + 2 / (N : ℝ)) *
              ((N : ℝ) ^ (G.n - 1) * (N : ℝ)) := by rw [mul_pow]; ring
          _ = _ := by rw [hpow]
      unfold Q_N
      rw [← sub_div, abs_div, abs_of_pos (pow_pos hNpos _), div_le_iff₀ (pow_pos hNpos _)]
      exact hdiff_card.trans hBadR
    have ht1 : Tendsto (fun N : ℕ => |Q_N G N h' - Q_N G N h|) atTop
        (nhds |W_G G h' - W_G G h|) :=
      ((tendsto_Q_N_W_G G h').sub (tendsto_Q_N_W_G G h)).abs
    have ht2 : Tendsto
        (fun N : ℕ => (G.E : ℝ) * (2 * (G.n : ℝ) * B + 5) ^ (G.n - 1) * (2 * δ + 2 / (N : ℝ)))
        atTop (nhds ((G.E : ℝ) * (2 * (G.n : ℝ) * B + 5) ^ (G.n - 1) * (2 * δ + 0))) := by
      apply Filter.Tendsto.const_mul
      exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at ht2
    exact le_of_tendsto_of_tendsto ht1 ht2 (by
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact hstep N hN)

/-- Positive homogeneity `W_G(λ h) = λ^n W_G(h)` for `λ > 0`. -/
theorem W_G_smul (G : DiffGraph) {lam : ℝ} (hlam : 0 < lam) (h : Fin G.E → ℝ) :
    W_G G (fun e => lam * h e) = lam ^ G.n * W_G G h := by
  have hrat (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
      W_G G (fun e => ((p : ℝ) / (q : ℝ)) * h e) = ((p : ℝ) / (q : ℝ)) ^ G.n * W_G G h := by
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hQeq (M : ℕ) (hM : 1 ≤ M) :
        Q_N G (q * M) (fun e => ((p : ℝ) / (q : ℝ)) * h e) =
          ((p : ℝ) / (q : ℝ)) ^ G.n * Q_N G (p * M) h := by
      have hset : gridSet G (q * M) (fun e => ((p : ℝ) / (q : ℝ)) * h e) = gridSet G (p * M) h := by
        ext z
        rw [mem_gridSet, mem_gridSet]
        refine forall_congr' (fun e => ?_)
        have heq : ((q * M : ℕ) : ℝ) * (((p : ℝ) / (q : ℝ)) * h e) = ((p * M : ℕ) : ℝ) * h e := by
          push_cast; field_simp [hqpos.ne']
        rw [heq]
      unfold Q_N
      rw [hset]
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      push_cast
      rw [mul_pow, mul_pow, div_pow]
      field_simp [hqpos.ne', hppos.ne', hMpos.ne']
    have ht1 : Tendsto (fun M : ℕ => Q_N G (q * M) (fun e => ((p : ℝ) / (q : ℝ)) * h e))
        atTop (nhds (W_G G (fun e => ((p : ℝ) / (q : ℝ)) * h e))) :=
      (tendsto_Q_N_W_G G _).comp (by
        rw [Filter.tendsto_atTop_atTop]
        intro b; exact ⟨b, fun M hM => le_trans hM (Nat.le_mul_of_pos_left M hq)⟩)
    have ht2 : Tendsto (fun M : ℕ => ((p : ℝ) / (q : ℝ)) ^ G.n * Q_N G (p * M) h)
        atTop (nhds (((p : ℝ) / (q : ℝ)) ^ G.n * W_G G h)) :=
      ((tendsto_Q_N_W_G G h).comp (by
        rw [Filter.tendsto_atTop_atTop]
        intro b; exact ⟨b, fun M hM => le_trans hM (Nat.le_mul_of_pos_left M hp)⟩)).const_mul _
    exact tendsto_nhds_unique ht1 ((tendsto_congr' (by
      filter_upwards [eventually_ge_atTop 1] with M hM; exact hQeq M hM)).mpr ht2)
  let p_seq (k : ℕ) : ℕ := max 1 ⌈lam * ((k + 1 : ℕ) : ℝ)⌉₊
  let r_seq (k : ℕ) : ℝ := (p_seq k : ℝ) / ((k + 1 : ℕ) : ℝ)
  have hr_tend : Tendsto r_seq atTop (nhds lam) := by
    have hlow : ∀ k : ℕ, lam ≤ r_seq k := fun k => by
      dsimp only [r_seq, p_seq]
      rw [le_div_iff₀ (by positivity)]
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hhi : ∀ᶠ k : ℕ in atTop, r_seq k ≤ lam + 1 / ((k + 1 : ℕ) : ℝ) := by
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / lam)
      filter_upwards [eventually_ge_atTop K] with k hk
      have hge1 : 1 ≤ lam * ((k + 1 : ℕ) : ℝ) := by
        have hkK : 1 / lam < ((k + 1 : ℕ) : ℝ) :=
          hK.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)
        have := (div_lt_iff₀ hlam).mp hkK
        linarith
      have hp_eq : p_seq k = ⌈lam * ((k + 1 : ℕ) : ℝ)⌉₊ :=
        max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne')
      dsimp only [r_seq]
      rw [hp_eq]
      have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ lam * ((k + 1 : ℕ) : ℝ))
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hkpos]
      have heq : (lam + 1 / ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) =
          lam * ((k + 1 : ℕ) : ℝ) + 1 := by field_simp [hkpos.ne']
      linarith
    have ht_hi : Tendsto (fun k : ℕ => lam + 1 / ((k + 1 : ℕ) : ℝ)) atTop (nhds lam) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa only [add_zero] using (tendsto_const_nhds (x := lam)).add h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_hi
      (Eventually.of_forall hlow) hhi
  have hW_tend : Tendsto (fun k => W_G G (fun e => r_seq k * h e)) atTop
      (nhds (W_G G (fun e => lam * h e))) := by
    let Hmax : ℝ := 1 + ∑ e : Fin G.E, |h e|
    have hHmax : ∀ e, |h e| ≤ Hmax := fun e => by
      have h1 := Finset.single_le_sum (f := fun f => |h f|) (fun _ _ => abs_nonneg _) (mem_univ e)
      linarith
    have hHmax_pos : 0 ≤ Hmax := by
      have : 0 ≤ ∑ e : Fin G.E, |h e| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith
    let B : ℝ := 1 + (lam + 2) * Hmax
    have hB1 : 1 ≤ B := by dsimp only [B]; nlinarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Lconst : ℝ := (G.E : ℝ) * (2 * (G.n : ℝ) * B + 5) ^ (G.n - 1) * (2 * Hmax) + 1
    have hLpos : 0 < Lconst := by positivity
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hr_tend (min 1 (ε / Lconst)) (lt_min one_pos (div_pos hε hLpos))
    refine ⟨K, fun k hk => ?_⟩
    have hrdist : |r_seq k - lam| < min 1 (ε / Lconst) := by
      simpa [Real.dist_eq] using hK k hk
    have hr_pos : 0 < r_seq k := by
      dsimp only [r_seq, p_seq]
      exact div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))) (by positivity)
    have hBh : ∀ e, |lam * h e| ≤ B := fun e => by
      rw [abs_mul, abs_of_pos hlam]
      dsimp only [B]
      nlinarith [hHmax e, abs_nonneg (h e)]
    have hBh' : ∀ e, |r_seq k * h e| ≤ B := fun e => by
      rw [abs_mul, abs_of_pos hr_pos]
      have hrle : r_seq k ≤ lam + 1 := by linarith [(abs_le.mp (hrdist.le.trans (min_le_left _ _))).2]
      dsimp only [B]
      nlinarith [hHmax e, abs_nonneg (h e)]
    have hdiff_e : ∀ e, |r_seq k * h e - lam * h e| ≤ |r_seq k - lam| * Hmax := fun e => by
      have heq : r_seq k * h e - lam * h e = (r_seq k - lam) * h e := by ring
      rw [heq, abs_mul]
      exact mul_le_mul_of_nonneg_left (hHmax e) (abs_nonneg _)
    have hloop : ∀ e, G.IsLoop e → (0 ≤ lam * h e ↔ 0 ≤ r_seq k * h e) := fun e _ => by
      constructor <;> intro h0
      · exact mul_nonneg hr_pos.le (nonneg_of_mul_nonneg_right h0 hlam)
      · exact mul_nonneg hlam.le (nonneg_of_mul_nonneg_right h0 hr_pos)
    have hlip := abs_W_sub_W_le G hB1 (mul_nonneg (abs_nonneg _) hHmax_pos) hBh hBh' hdiff_e hloop
    rw [Real.dist_eq]
    have hlt_eps : |r_seq k - lam| * Lconst < ε :=
      (lt_div_iff₀ hLpos).mp (hrdist.trans_le (min_le_right _ _))
    have hcmp : (G.E : ℝ) * (2 * (G.n : ℝ) * B + 5) ^ (G.n - 1) * (2 * (|r_seq k - lam| * Hmax)) ≤
        |r_seq k - lam| * Lconst := by
      dsimp only [Lconst]
      nlinarith [abs_nonneg (r_seq k - lam)]
    linarith
  have hr_rhs : Tendsto (fun k => r_seq k ^ G.n * W_G G h) atTop (nhds (lam ^ G.n * W_G G h)) :=
    (hr_tend.pow G.n).mul tendsto_const_nhds
  have heq_seq : (fun k => W_G G (fun e => r_seq k * h e)) = (fun k => r_seq k ^ G.n * W_G G h) := by
    funext k
    exact hrat (p_seq k) (k + 1) (le_max_left 1 _) (Nat.succ_pos k)
  rw [heq_seq] at hW_tend
  exact tendsto_nhds_unique hW_tend hr_rhs

/-- Potential translation invariance `W_G(h + D q) = W_G(h)`. -/
theorem W_G_add_diffOp (G : DiffGraph) (h : Fin G.E → ℝ) (q : Fin G.n → ℝ) :
    W_G G (fun e => h e + diffOp G e q) = W_G G h := by
  have hrat (D : ℕ) (hD : 1 ≤ D) (num : Fin G.n → ℤ) :
      W_G G (fun e => h e + diffOp G e (fun i => (num i : ℝ) / (D : ℝ))) = W_G G h := by
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hQeq (M : ℕ) (hM : 1 ≤ M) :
        Q_N G (D * M) (fun e => h e + diffOp G e (fun i => (num i : ℝ) / (D : ℝ))) =
          Q_N G (D * M) h := by
      unfold Q_N
      congr 2
      let shift (z : Fin G.n → ℤ) : Fin G.n → ℤ := fun i => z i + (M : ℤ) * num i
      have hdiff_shift (z : Fin G.n → ℤ) (e : Fin G.E) :
          (diffOpZ G e (shift z) : ℝ) =
            (diffOpZ G e z : ℝ) + ((D * M : ℕ) : ℝ) * diffOp G e (fun i => (num i : ℝ) / (D : ℝ)) := by
        have h1 : ∀ u : Option (Fin G.n),
            ((evalVert (shift z) u : ℤ) : ℝ) =
              ((evalVert z u : ℤ) : ℝ) + ((D * M : ℕ) : ℝ) * evalVert (fun i => (num i : ℝ) / (D : ℝ)) u := by
          intro u; cases u with
          | none => simp [evalVert]
          | some i =>
            simp only [evalVert, shift, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
            field_simp [hDpos.ne']
        unfold diffOpZ diffOp
        rw [Int.cast_sub, Int.cast_sub, h1 (G.dst e), h1 (G.src e)]
        ring
      symm
      apply Finset.card_bij (fun z _ => shift z)
      · intro z hz
        rw [mem_gridSet] at hz ⊢
        intro e
        rw [hdiff_shift, mul_add]
        linarith [hz e]
      · intro z₁ _ z₂ _ heq
        funext i
        have hi := congrFun heq i
        dsimp [shift] at hi
        omega
      · intro w hw
        refine ⟨fun i => w i - (M : ℤ) * num i, ?_, by funext i; dsimp [shift]; omega⟩
        rw [mem_gridSet] at hw ⊢
        intro e
        have hwe := hw e
        have heq_w : shift (fun i => w i - (M : ℤ) * num i) = w := by
          funext i; dsimp [shift]; omega
        have hsh := hdiff_shift (fun i => w i - (M : ℤ) * num i) e
        rw [heq_w] at hsh
        rw [mul_add] at hwe
        linarith
    have hmul_atTop : Tendsto (fun M : ℕ => D * M) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b; exact ⟨b, fun M hM => le_trans hM (Nat.le_mul_of_pos_left M hD)⟩
    have ht1 : Tendsto (fun M : ℕ => Q_N G (D * M) (fun e => h e + diffOp G e (fun i => (num i : ℝ) / (D : ℝ))))
        atTop (nhds (W_G G (fun e => h e + diffOp G e (fun i => (num i : ℝ) / (D : ℝ))))) :=
      (tendsto_Q_N_W_G G _).comp hmul_atTop
    have ht2 : Tendsto (fun M : ℕ => Q_N G (D * M) h) atTop (nhds (W_G G h)) :=
      (tendsto_Q_N_W_G G h).comp hmul_atTop
    exact tendsto_nhds_unique ht1 ((tendsto_congr' (by
      filter_upwards [eventually_ge_atTop 1] with M hM; exact hQeq M hM)).mpr ht2)
  let q_seq (k : ℕ) (i : Fin G.n) : ℝ := (⌊q i * ((k + 1 : ℕ) : ℝ)⌋ : ℝ) / ((k + 1 : ℕ) : ℝ)
  have hq_err (k : ℕ) (i : Fin G.n) : |q_seq k i - q i| ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hfl1 : (⌊q i * ((k + 1 : ℕ) : ℝ)⌋ : ℝ) ≤ q i * ((k + 1 : ℕ) : ℝ) := Int.floor_le _
    have hfl2 : q i * ((k + 1 : ℕ) : ℝ) - 1 < (⌊q i * ((k + 1 : ℕ) : ℝ)⌋ : ℝ) := by
      linarith [Int.lt_floor_add_one (q i * ((k + 1 : ℕ) : ℝ))]
    dsimp only [q_seq]
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, ← neg_div, le_div_iff₀ hkpos]
      have : (-1 / ((k + 1 : ℕ) : ℝ) + q i) * ((k + 1 : ℕ) : ℝ) =
          q i * ((k + 1 : ℕ) : ℝ) - 1 := by field_simp [hkpos.ne']; ring
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hkpos]
      have : (1 / ((k + 1 : ℕ) : ℝ) + q i) * ((k + 1 : ℕ) : ℝ) =
          q i * ((k + 1 : ℕ) : ℝ) + 1 := by field_simp [hkpos.ne']; ring
      linarith
  let B : ℝ := 1 + ∑ e : Fin G.E, (|h e| + |diffOp G e q| + 2)
  have hB1 : 1 ≤ B := by
    have : 0 ≤ ∑ e : Fin G.E, (|h e| + |diffOp G e q| + 2) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    linarith
  have hdiff_q (k : ℕ) (e : Fin G.E) :
      |(h e + diffOp G e (q_seq k)) - (h e + diffOp G e q)| ≤ 2 / ((k + 1 : ℕ) : ℝ) := by
    have h1 : ∀ u : Option (Fin G.n), |evalVert (q_seq k) u - evalVert q u| ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
      intro u; cases u with
      | none => simp only [evalVert, sub_self, abs_zero]; positivity
      | some i => exact hq_err k i
    have heq : (h e + diffOp G e (q_seq k)) - (h e + diffOp G e q) =
        (evalVert (q_seq k) (G.dst e) - evalVert q (G.dst e)) -
        (evalVert (q_seq k) (G.src e) - evalVert q (G.src e)) := by
      unfold diffOp; ring
    rw [heq]
    have htri := abs_sub (evalVert (q_seq k) (G.dst e) - evalVert q (G.dst e))
      (evalVert (q_seq k) (G.src e) - evalVert q (G.src e))
    have h2 : 1 / ((k + 1 : ℕ) : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) = 2 / ((k + 1 : ℕ) : ℝ) := by ring
    linarith [h1 (G.dst e), h1 (G.src e)]
  have hW_const (k : ℕ) : W_G G (fun e => h e + diffOp G e (q_seq k)) = W_G G h :=
    hrat (k + 1) (Nat.succ_pos k) (fun i => ⌊q i * ((k + 1 : ℕ) : ℝ)⌋)
  have hlip_k (k : ℕ) :
      |W_G G h - W_G G (fun e => h e + diffOp G e q)| ≤
        (G.E : ℝ) * (2 * (G.n : ℝ) * B + 5) ^ (G.n - 1) * (2 * (2 / ((k + 1 : ℕ) : ℝ))) := by
    rw [← hW_const k]
    apply abs_W_sub_W_le G hB1 (by positivity)
    · intro e
      have h1 : |h e| + |diffOp G e q| + 2 ≤ ∑ f : Fin G.E, (|h f| + |diffOp G f q| + 2) :=
        Finset.single_le_sum (f := fun f => |h f| + |diffOp G f q| + 2)
          (fun _ _ => by positivity) (mem_univ e)
      linarith [abs_add_le (h e) (diffOp G e q)]
    · intro e
      have h1 : |h e| + |diffOp G e q| + 2 ≤ ∑ f : Fin G.E, (|h f| + |diffOp G f q| + 2) :=
        Finset.single_le_sum (f := fun f => |h f| + |diffOp G f q| + 2)
          (fun _ _ => by positivity) (mem_univ e)
      have h2 := hdiff_q k e
      have h3 : 2 / ((k + 1 : ℕ) : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        linarith
      have h4 : |h e + diffOp G e (q_seq k)| ≤
          |h e + diffOp G e q| + |(h e + diffOp G e (q_seq k)) - (h e + diffOp G e q)| := by
        have := abs_add_le (h e + diffOp G e q)
          ((h e + diffOp G e (q_seq k)) - (h e + diffOp G e q))
        simpa using this
      linarith [abs_add_le (h e) (diffOp G e q)]
    · exact hdiff_q k
    · intro e hl
      rw [diffOp_of_isLoop G hl q, diffOp_of_isLoop G hl (q_seq k)]
  have ht0 : Tendsto
      (fun k : ℕ => (G.E : ℝ) * (2 * (G.n : ℝ) * B + 5) ^ (G.n - 1) * (2 * (2 / ((k + 1 : ℕ) : ℝ))))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun k : ℕ => (2 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa only [mul_zero] using ((h0.const_mul 2).const_mul _)
  have hle0 : |W_G G h - W_G G (fun e => h e + diffOp G e q)| ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ht0 (Eventually.of_forall hlip_k)
  have heq0 : W_G G h - W_G G (fun e => h e + diffOp G e q) = 0 :=
    abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
  linarith

/-- Strict feasibility implies `0 < W_G G h`. -/
theorem W_G_pos_of_strict_feasible (G : DiffGraph) {h : Fin G.E → ℝ}
    (hfeas : ∃ z : Fin G.n → ℝ, ∀ e : Fin G.E, diffOp G e z < h e) :
    0 < W_G G h := by
  classical
  rcases hfeas with ⟨z, hz⟩
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ e : Fin G.E, diffOp G e z + 2 * ε ≤ h e := by
    by_cases hE : G.E = 0
    · refine ⟨1, one_pos, fun e => (Nat.not_lt_zero e.val (hE ▸ e.isLt)).elim⟩
    · have hne : (Finset.univ : Finset (Fin G.E)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hE⟩⟩
      obtain ⟨e₀, _, he₀_min⟩ := Finset.univ.exists_min_image (fun e => h e - diffOp G e z) hne
      let ε := (h e₀ - diffOp G e₀ z) / 2
      refine ⟨ε, by dsimp only [ε]; linarith [hz e₀], fun e => ?_⟩
      have hmin := he₀_min e (mem_univ e)
      dsimp only [ε]
      linarith
  rcases hex_eps with ⟨ε, hε, hmargin⟩
  have hQ_lb (N : ℕ) (hN : 1 ≤ N) :
      ((⌊(N : ℝ) * ε⌋₊ : ℝ) / (N : ℝ)) ^ G.n ≤ Q_N G N h := by
    let Box := Fintype.piFinset (fun i : Fin G.n =>
      Finset.Ico ⌈(N : ℝ) * z i⌉ (⌈(N : ℝ) * z i⌉ + (⌊(N : ℝ) * ε⌋₊ : ℤ)))
    have hBox_card : Box.card = ⌊(N : ℝ) * ε⌋₊ ^ G.n := by
      unfold Box
      rw [Fintype.card_piFinset]
      have hc (i : Fin G.n) :
          (Finset.Ico ⌈(N : ℝ) * z i⌉ (⌈(N : ℝ) * z i⌉ + (⌊(N : ℝ) * ε⌋₊ : ℤ))).card =
            ⌊(N : ℝ) * ε⌋₊ := by
        rw [Int.card_Ico]; omega
      simp [hc]
    have hsub : Box ⊆ gridSet G N h := by
      intro w hw
      rw [mem_gridSet]
      have hw_i : ∀ i : Fin G.n,
          (N : ℝ) * z i ≤ (w i : ℝ) ∧ (w i : ℝ) ≤ (N : ℝ) * z i + (N : ℝ) * ε := by
        intro i
        have hi : ⌈(N : ℝ) * z i⌉ ≤ w i ∧ w i < ⌈(N : ℝ) * z i⌉ + (⌊(N : ℝ) * ε⌋₊ : ℤ) :=
          Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hw i)
        have hlo : (N : ℝ) * z i ≤ (w i : ℝ) :=
          (Int.le_ceil _).trans (by exact_mod_cast hi.1)
        have hhi_int : w i ≤ ⌈(N : ℝ) * z i⌉ + (⌊(N : ℝ) * ε⌋₊ : ℤ) - 1 := by omega
        have hceil_lt : (⌈(N : ℝ) * z i⌉ : ℝ) < (N : ℝ) * z i + 1 := Int.ceil_lt_add_one _
        have hfl_le : (⌊(N : ℝ) * ε⌋₊ : ℝ) ≤ (N : ℝ) * ε := Nat.floor_le (by positivity)
        have hhiR : (w i : ℝ) ≤ (⌈(N : ℝ) * z i⌉ : ℝ) + (⌊(N : ℝ) * ε⌋₊ : ℝ) - 1 := by
          exact_mod_cast hhi_int
        exact ⟨hlo, by linarith⟩
      have hvert : ∀ u : Option (Fin G.n),
          (N : ℝ) * evalVert z u ≤ ((evalVert w u : ℤ) : ℝ) ∧
          ((evalVert w u : ℤ) : ℝ) ≤ (N : ℝ) * evalVert z u + (N : ℝ) * ε := by
        intro u; cases u with
        | none => simp only [evalVert, mul_zero, Int.cast_zero, zero_add]; exact ⟨le_rfl, by positivity⟩
        | some i => exact hw_i i
      intro e
      have hdst := hvert (G.dst e)
      have hsrc := hvert (G.src e)
      have h1 : (diffOpZ G e w : ℝ) ≤ (N : ℝ) * diffOp G e z + (N : ℝ) * ε := by
        unfold diffOpZ diffOp
        rw [Int.cast_sub]
        linarith
      have h2 := mul_le_mul_of_nonneg_left (hmargin e) (Nat.cast_nonneg N)
      have hNε : 0 ≤ (N : ℝ) * ε := by positivity
      linarith
    unfold Q_N
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg N) _)
    have hcard := Finset.card_le_card hsub
    rw [hBox_card] at hcard
    exact_mod_cast hcard
  have ht_lb : Tendsto (fun N : ℕ => ((⌊(N : ℝ) * ε⌋₊ : ℝ) / (N : ℝ)) ^ G.n) atTop (nhds (ε ^ G.n)) := by
    apply Filter.Tendsto.pow
    have hlo : ∀ᶠ N : ℕ in atTop, ε - 1 / (N : ℝ) ≤ (⌊(N : ℝ) * ε⌋₊ : ℝ) / (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [le_div_iff₀ hNpos]
      have h1 : (N : ℝ) * ε - 1 < (⌊(N : ℝ) * ε⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one ((N : ℝ) * ε)]
      have heq : (ε - 1 / (N : ℝ)) * (N : ℝ) = (N : ℝ) * ε - 1 := by field_simp [hNpos.ne']
      linarith
    have hhi : ∀ᶠ N : ℕ in atTop, (⌊(N : ℝ) * ε⌋₊ : ℝ) / (N : ℝ) ≤ ε := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [div_le_iff₀ hNpos]
      have h1 := Nat.floor_le (by positivity : 0 ≤ (N : ℝ) * ε)
      linarith
    have ht1 : Tendsto (fun N : ℕ => ε - 1 / (N : ℝ)) atTop (nhds ε) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := ε)).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht1 tendsto_const_nhds hlo hhi
  have hle : ε ^ G.n ≤ W_G G h :=
    le_of_tendsto_of_tendsto ht_lb (tendsto_Q_N_W_G G h)
      (by filter_upwards [eventually_ge_atTop 1] with N hN; exact hQ_lb N hN)
  exact lt_of_lt_of_le (pow_pos hε G.n) hle

/-! ### Midpoint log-concavity `(2)` for `W_G` -/

/-- Midpoint log-concavity `(2)`: `W_G(h) * W_G(k) ≤ W_G((h + k) / 2)^2`. -/
theorem W_G_midpoint_log_concave (G : DiffGraph) (h k : Fin G.E → ℝ) :
    W_G G h * W_G G k ≤ W_G G (fun e => (h e + k e) / 2) ^ 2 := by
  classical
  by_cases hneg : ∃ e : Fin G.E, G.IsLoop e ∧ (h e < 0 ∨ k e < 0)
  · rcases hneg with ⟨e, hl, hhe | hke⟩
    · rw [W_G_eq_zero_of_neg_loop G hl hhe, zero_mul]; exact sq_nonneg _
    · rw [W_G_eq_zero_of_neg_loop G hl hke, mul_zero]; exact sq_nonneg _
  push Not at hneg
  let m : Fin G.E → ℝ := fun e => (h e + k e) / 2
  let mN (N : ℕ) (e : Fin G.E) : ℝ :=
    if G.IsLoop e then m e else m e + 1 / (N : ℝ)
  have hstep (N : ℕ) (hN : 1 ≤ N) :
      Q_N G N h * Q_N G N k ≤ Q_N G N (mN N) ^ 2 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hrm := rounded_midpoint_nd
      (SU := gridSet G N h) (SW := gridSet G N k) (SD := gridSet G N (mN N))
      (f := fun _ => (1 : ℝ)) (g := fun _ => (1 : ℝ)) (H := fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)
      (by
        intro a ha b hb c hmid
        refine ⟨?_, by norm_num⟩
        rw [mem_gridSet] at ha hb ⊢
        intro e
        by_cases hl : G.IsLoop e
        · rw [diffOpZ_of_isLoop G hl c, Int.cast_zero]
          simp only [mN, hl, ite_true, m]
          have h1 := hneg e hl
          have hm0 : 0 ≤ (h e + k e) / 2 := by linarith [h1.1, h1.2]
          exact mul_nonneg hNpos.le hm0
        · simp only [mN, hl, ite_false, m]
          have hvert_mid (u : Option (Fin G.n)) :
              evalVert a u + evalVert b u - 1 ≤ 2 * evalVert c u ∧
              2 * evalVert c u ≤ evalVert a u + evalVert b u + 1 := by
            cases u with
            | none => simp [evalVert]
            | some i => exact hmid i
          have hdst := hvert_mid (G.dst e)
          have hsrc := hvert_mid (G.src e)
          have h2c : 2 * diffOpZ G e c ≤ diffOpZ G e a + diffOpZ G e b + 2 := by
            unfold diffOpZ; omega
          have h2cR : 2 * (diffOpZ G e c : ℝ) ≤ (diffOpZ G e a : ℝ) + (diffOpZ G e b : ℝ) + 2 := by
            exact_mod_cast h2c
          have hae := ha e
          have hbe := hb e
          have heq : (N : ℝ) * ((h e + k e) / 2 + 1 / (N : ℝ)) =
              ((N : ℝ) * h e + (N : ℝ) * k e + 2) / 2 := by
            field_simp [hNpos.ne']
          rw [heq]
          linarith)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hrm
    unfold Q_N
    rw [div_mul_div_comm, ← sq, div_pow]
    exact div_le_div_of_nonneg_right hrm (sq_nonneg _)
  have hmN_tend : Tendsto (fun N => Q_N G N (mN N)) atTop (nhds (W_G G m)) := by
    let B : ℝ := 2 + ∑ e : Fin G.E, (|h e| + |k e|)
    have hB1 : 1 ≤ B := by
      have : 0 ≤ ∑ e : Fin G.E, (|h e| + |k e|) := Finset.sum_nonneg (fun _ _ => by positivity)
      linarith
    have hBm : ∀ e, |m e| ≤ B := fun e => by
      have h1 := Finset.single_le_sum (f := fun f => |h f| + |k f|) (fun _ _ => by positivity)
        (mem_univ e)
      have h2 : |m e| ≤ (|h e| + |k e|) / 2 := by
        dsimp only [m]
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      linarith [abs_nonneg (h e), abs_nonneg (k e)]
    have hBmN (N : ℕ) (hN : 1 ≤ N) : ∀ e, |mN N e| ≤ B := fun e => by
      by_cases hl : G.IsLoop e
      · simp only [mN, hl, ite_true]; exact hBm e
      · simp only [mN, hl, ite_false]
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have h1N : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hN1
        have h1 := Finset.single_le_sum (f := fun f => |h f| + |k f|) (fun _ _ => by positivity)
          (mem_univ e)
        have h2 : |m e| ≤ (|h e| + |k e|) / 2 := by
          dsimp only [m]
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
        have h3 : |m e + 1 / (N : ℝ)| ≤ |m e| + |1 / (N : ℝ)| := abs_add_le _ _
        have h3' : |1 / (N : ℝ)| = 1 / (N : ℝ) := abs_of_nonneg (by positivity)
        linarith [abs_nonneg (h e), abs_nonneg (k e)]
    let Ctot : ℝ := gridErrConst G B + (G.E : ℝ) * (2 * (G.n : ℝ) * B + 5) ^ (G.n - 1) * 2
    have herr (N : ℕ) (hN : 1 ≤ N) : |Q_N G N (mN N) - W_G G m| ≤ Ctot / (N : ℝ) := by
      have h1 := abs_Q_sub_W_le G hN hB1 (hBmN N hN)
      have h2 := abs_W_sub_W_le G hB1 (by positivity : 0 ≤ 1 / (N : ℝ)) hBm (hBmN N hN)
        (fun e => by
          by_cases hl : G.IsLoop e
          · simp only [mN, hl, ite_true, sub_self, abs_zero]; positivity
          · simp only [mN, hl, ite_false, add_sub_cancel_left]
            rw [abs_of_nonneg (by positivity)])
        (fun e hl => by simp [mN, hl])
      have htri : |Q_N G N (mN N) - W_G G m| ≤
          |Q_N G N (mN N) - W_G G (mN N)| + |W_G G (mN N) - W_G G m| := by
        have := abs_add_le (Q_N G N (mN N) - W_G G (mN N)) (W_G G (mN N) - W_G G m)
        simpa using this
      have heq : gridErrConst G B / (N : ℝ) +
          (G.E : ℝ) * (2 * (G.n : ℝ) * B + 5) ^ (G.n - 1) * (2 * (1 / (N : ℝ))) = Ctot / (N : ℝ) := by
        dsimp only [Ctot]; ring
      linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((|Ctot| + 1) / ε)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hNgt : (|Ctot| + 1) / ε < (N : ℝ) :=
      hN₀.trans_le (by exact_mod_cast (le_trans (le_max_left _ _) hN))
    rw [Real.dist_eq]
    have h1 := herr N hN1
    have h2 : Ctot / (N : ℝ) < ε := by
      rw [div_lt_iff₀ hNpos]
      have h3 := (div_lt_iff₀ hε).mp hNgt
      linarith [le_abs_self Ctot]
    linarith
  exact le_of_tendsto_of_tendsto ((tendsto_Q_N_W_G G h).mul (tendsto_Q_N_W_G G k))
    (hmN_tend.pow 2) (by filter_upwards [eventually_ge_atTop 1] with N hN; exact hstep N hN)

end PosetBalance
