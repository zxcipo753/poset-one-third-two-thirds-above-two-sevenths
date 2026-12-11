module
public import PosetBalance.DiffGraphVolume
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic

@[expose] public section

namespace PosetBalance

open scoped BigOperators
open Finset Filter

section DiffGraphChambers

/-! ### Part 1: Signed walks, simple circuits, and generic chambers -/

instance instDecidableIsLoop (G : DiffGraph) (e : Fin G.E) : Decidable (G.IsLoop e) :=
  inferInstanceAs (Decidable (G.src e = G.dst e))

/-- Source endpoint of an oriented edge `(e, b)` (`true` = forward, `false` = backward). -/
def orientSrc (G : DiffGraph) (s : Fin G.E × Bool) : Option (Fin G.n) :=
  if s.2 then G.src s.1 else G.dst s.1

/-- Target endpoint of an oriented edge `(e, b)`. -/
def orientDst (G : DiffGraph) (s : Fin G.E × Bool) : Option (Fin G.n) :=
  if s.2 then G.dst s.1 else G.src s.1

/-- A signed (undirected) walk from `u` to `v` in `G`. -/
inductive IsSignedWalk (G : DiffGraph) :
    Option (Fin G.n) → Option (Fin G.n) → List (Fin G.E × Bool) → Prop where
  | nil (u : Option (Fin G.n)) : IsSignedWalk G u u []
  | cons {u w : Option (Fin G.n)} {s : Fin G.E × Bool} {p : List (Fin G.E × Bool)} :
      orientSrc G s = u → IsSignedWalk G (orientDst G s) w p → IsSignedWalk G u w (s :: p)

/-- Signed linear form of a walk evaluated on edge bounds `h : Fin G.E → ℝ`. -/
def walkSum {E : ℕ} (w : List (Fin E × Bool)) (h : Fin E → ℝ) : ℝ :=
  (w.map (fun s => if s.2 then h s.1 else -h s.1)).sum

lemma walkSum_nil {E : ℕ} (h : Fin E → ℝ) : walkSum ([] : List (Fin E × Bool)) h = 0 := rfl

lemma walkSum_cons {E : ℕ} (s : Fin E × Bool) (w : List (Fin E × Bool)) (h : Fin E → ℝ) :
    walkSum (s :: w) h = (if s.2 then h s.1 else -h s.1) + walkSum w h := rfl

lemma walkSum_append {E : ℕ} (w₁ w₂ : List (Fin E × Bool)) (h : Fin E → ℝ) :
    walkSum (w₁ ++ w₂) h = walkSum w₁ h + walkSum w₂ h := by
  unfold walkSum; rw [List.map_append, List.sum_append]

lemma walkSum_add {E : ℕ} (w : List (Fin E × Bool)) (h k : Fin E → ℝ) :
    walkSum w (fun e => h e + k e) = walkSum w h + walkSum w k := by
  induction w with
  | nil => simp [walkSum]
  | cons s t ih =>
    simp only [walkSum_cons, ih]
    cases s.2 <;> simp <;> ring

lemma walkSum_smul {E : ℕ} (w : List (Fin E × Bool)) (c : ℝ) (h : Fin E → ℝ) :
    walkSum w (fun e => c * h e) = c * walkSum w h := by
  induction w with
  | nil => simp [walkSum]
  | cons s t ih =>
    simp only [walkSum_cons, ih]
    cases s.2 <;> simp <;> ring

lemma isSignedWalk_append {G : DiffGraph} {u v w : Option (Fin G.n)}
    {p q : List (Fin G.E × Bool)}
    (hp : IsSignedWalk G u v p) (hq : IsSignedWalk G v w q) :
    IsSignedWalk G u w (p ++ q) := by
  induction hp with
  | nil _ => exact hq
  | cons hs _ ih => exact IsSignedWalk.cons hs (ih hq)

lemma walkSum_diffOp {G : DiffGraph} {u v : Option (Fin G.n)} {w : List (Fin G.E × Bool)}
    (hw : IsSignedWalk G u v w) (q : Fin G.n → ℝ) :
    walkSum w (fun e => diffOp G e q) = evalVert q v - evalVert q u := by
  induction hw with
  | nil u => simp [walkSum]
  | @cons u v s p hs hp ih =>
    rw [walkSum_cons, ih]
    rcases s with ⟨e, b⟩
    cases b with
    | true =>
      simp only [orientSrc, orientDst, ite_true] at hs ⊢
      unfold diffOp; rw [hs]; ring
    | false =>
      simp only [orientSrc, orientDst, Bool.false_eq_true, ite_false] at hs ⊢
      unfold diffOp; rw [hs]; ring

/-- A simple signed circuit in `G`: a nonempty closed signed walk using distinct edges and
distinct visited vertices. -/
structure Circuit (G : DiffGraph) where
  base : Option (Fin G.n)
  edges : List (Fin G.E × Bool)
  nonempty : edges ≠ []
  closed : IsSignedWalk G base base edges
  nodupEdges : (edges.map Prod.fst).Nodup
  nodupVerts : (edges.map (orientSrc G)).Nodup

/-- A circuit is *directed* if every edge is traversed forward (`b = true`). -/
def Circuit.IsDirected {G : DiffGraph} (c : Circuit G) : Prop :=
  ∀ s ∈ c.edges, s.2 = true

/-- Linear form of a circuit. -/
def circuitSum (G : DiffGraph) (c : Circuit G) (h : Fin G.E → ℝ) : ℝ :=
  walkSum c.edges h

lemma circuitSum_add (G : DiffGraph) (c : Circuit G) (h k : Fin G.E → ℝ) :
    circuitSum G c (fun e => h e + k e) = circuitSum G c h + circuitSum G c k :=
  walkSum_add c.edges h k

lemma circuitSum_smul (G : DiffGraph) (c : Circuit G) (a : ℝ) (h : Fin G.E → ℝ) :
    circuitSum G c (fun e => a * h e) = a * circuitSum G c h :=
  walkSum_smul c.edges a h

lemma circuitSum_diffOp (G : DiffGraph) (c : Circuit G) (q : Fin G.n → ℝ) :
    circuitSum G c (fun e => diffOp G e q) = 0 := by
  unfold circuitSum
  rw [walkSum_diffOp c.closed q, sub_self]

lemma circuitSum_add_diffOp (G : DiffGraph) (c : Circuit G) (h : Fin G.E → ℝ) (q : Fin G.n → ℝ) :
    circuitSum G c (fun e => h e + diffOp G e q) = circuitSum G c h := by
  rw [circuitSum_add, circuitSum_diffOp, add_zero]

lemma circuit_length_le (G : DiffGraph) (c : Circuit G) : c.edges.length ≤ G.n + 1 := by
  have h1 := c.nodupVerts.length_le_card
  simp only [List.length_map, Fintype.card_option, Fintype.card_fin] at h1
  exact h1

lemma finite_circuit (G : DiffGraph) : Finite (Circuit G) := by
  let T := Option (Fin G.n) × (Σ k : Fin (G.n + 2), Fin k.val → Fin G.E × Bool)
  have hfin : Finite T := inferInstance
  let emb : Circuit G → T := fun c =>
    (c.base, ⟨⟨c.edges.length, Nat.lt_succ_of_le (circuit_length_le G c)⟩, fun i => c.edges.get i⟩)
  refine Finite.of_injective emb ?_
  intro c₁ c₂ heq
  have hb : c₁.base = c₂.base := congrArg Prod.fst heq
  have hs : (⟨⟨c₁.edges.length, Nat.lt_succ_of_le (circuit_length_le G c₁)⟩,
      fun i => c₁.edges.get i⟩ : Σ k : Fin (G.n + 2), Fin k.val → Fin G.E × Bool) =
      ⟨⟨c₂.edges.length, Nat.lt_succ_of_le (circuit_length_le G c₂)⟩,
      fun i => c₂.edges.get i⟩ := congrArg Prod.snd heq
  have hlen : c₁.edges.length = c₂.edges.length :=
    congrArg (fun x => x.1.val) hs
  have hedges : c₁.edges = c₂.edges := by
    apply List.ext_get hlen
    intro i h1 h2
    have hk : (⟨c₁.edges.length, Nat.lt_succ_of_le (circuit_length_le G c₁)⟩ : Fin (G.n + 2)) =
        ⟨c₂.edges.length, Nat.lt_succ_of_le (circuit_length_le G c₂)⟩ := Fin.ext hlen
    have hget : HEq (c₁.edges.get ⟨i, h1⟩) (c₂.edges.get ⟨i, h2⟩) := by
      have h2' := (Sigma.ext_iff.mp hs).2
      have hcast : ∀ (k₁ k₂ : Fin (G.n + 2)) (f₁ : Fin k₁.val → Fin G.E × Bool)
          (f₂ : Fin k₂.val → Fin G.E × Bool),
          k₁ = k₂ → HEq f₁ f₂ → ∀ (m : ℕ) (hm1 : m < k₁.val) (hm2 : m < k₂.val),
          f₁ ⟨m, hm1⟩ = f₂ ⟨m, hm2⟩ := by
        intro k₁ k₂ f₁ f₂ hkeq hfeq m hm1 hm2
        subst hkeq; cases hfeq; rfl
      exact heq_of_eq (hcast _ _ _ _ hk h2' i h1 h2)
    exact eq_of_heq hget
  cases c₁; cases c₂; simp only [Circuit.mk.injEq] at *
  exact ⟨hb, hedges⟩

instance instFiniteCircuit (G : DiffGraph) : Finite (Circuit G) := finite_circuit G

/-- `g` is generic in `G` if every simple circuit has nonzero signed sum on `g`. -/
def IsGeneric (G : DiffGraph) (g : Fin G.E → ℝ) : Prop :=
  ∀ c : Circuit G, circuitSum G c g ≠ 0

/-- `h` lies in the open chamber of `g` if every simple circuit has the same strict sign on `g`
and `h`. -/
def InChamber (G : DiffGraph) (g h : Fin G.E → ℝ) : Prop :=
  ∀ c : Circuit G, 0 < circuitSum G c g * circuitSum G c h

/-- A generic chamber is feasible if every simple directed circuit has strictly positive sum. -/
def IsFeasibleChamber (G : DiffGraph) (g : Fin G.E → ℝ) : Prop :=
  ∀ c : Circuit G, c.IsDirected → 0 < circuitSum G c g

lemma inChamber_self {G : DiffGraph} {g : Fin G.E → ℝ} (hg : IsGeneric G g) :
    InChamber G g g := fun c => mul_self_pos.mpr (hg c)

lemma inChamber_isGeneric {G : DiffGraph} {g h : Fin G.E → ℝ} (hh : InChamber G g h) :
    IsGeneric G h := by
  intro c h0
  have := hh c
  rw [h0, mul_zero] at this
  exact lt_irrefl 0 this

lemma inChamber_iff_of_mem {G : DiffGraph} {g h k : Fin G.E → ℝ} (hh : InChamber G g h) :
    InChamber G h k ↔ InChamber G g k := by
  constructor
  · intro hk c
    have h1 := hh c
    have h2 := hk c
    have h3 : 0 < (circuitSum G c g * circuitSum G c h) * (circuitSum G c h * circuitSum G c k) :=
      mul_pos h1 h2
    have h4 : (circuitSum G c g * circuitSum G c h) * (circuitSum G c h * circuitSum G c k) =
        (circuitSum G c h) ^ 2 * (circuitSum G c g * circuitSum G c k) := by ring
    rw [h4] at h3
    have hsq : 0 < (circuitSum G c h) ^ 2 := sq_pos_of_ne_zero (inChamber_isGeneric hh c)
    exact pos_of_mul_pos_right h3 hsq.le
  · intro hk c
    have h1 := hh c
    have h2 := hk c
    have h3 : 0 < (circuitSum G c g * circuitSum G c h) * (circuitSum G c g * circuitSum G c k) :=
      mul_pos h1 h2
    have h4 : (circuitSum G c g * circuitSum G c h) * (circuitSum G c g * circuitSum G c k) =
        (circuitSum G c g) ^ 2 * (circuitSum G c h * circuitSum G c k) := by ring
    rw [h4] at h3
    have hg0 : circuitSum G c g ≠ 0 := fun e => by rw [e, zero_mul] at h1; exact lt_irrefl 0 h1
    exact pos_of_mul_pos_right h3 (sq_pos_of_ne_zero hg0).le

lemma isFeasibleChamber_of_inChamber {G : DiffGraph} {g h : Fin G.E → ℝ}
    (hh : InChamber G g h) :
    IsFeasibleChamber G h ↔ IsFeasibleChamber G g := by
  constructor
  · intro hf c hdir
    have h1 := hh c
    have h2 := hf c hdir
    exact pos_of_mul_pos_left h1 h2.le
  · intro hf c hdir
    have h1 := hh c
    have h2 := hf c hdir
    exact pos_of_mul_pos_right h1 h2.le

lemma inChamber_add_diffOp {G : DiffGraph} {g h : Fin G.E → ℝ} (q : Fin G.n → ℝ) :
    InChamber G g (fun e => h e + diffOp G e q) ↔ InChamber G g h := by
  unfold InChamber
  simp only [circuitSum_add_diffOp]

lemma inChamber_convex_comb {G : DiffGraph} {g h₁ h₂ : Fin G.E → ℝ}
    (h1 : InChamber G g h₁) (h2 : InChamber G g h₂) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    InChamber G g (fun e => a * h₁ e + b * h₂ e) := by
  intro c
  rw [circuitSum_add, circuitSum_smul, circuitSum_smul, mul_add]
  have t1 : circuitSum G c g * (a * circuitSum G c h₁) = a * (circuitSum G c g * circuitSum G c h₁) := by ring
  have t2 : circuitSum G c g * (b * circuitSum G c h₂) = b * (circuitSum G c g * circuitSum G c h₂) := by ring
  rw [t1, t2]
  have p1 := h1 c
  have p2 := h2 c
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_mul, zero_add]; exact mul_pos (by linarith) p2
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1p : 0 < a * (circuitSum G c g * circuitSum G c h₁) := mul_pos hap p1
    have h2nn : 0 ≤ b * (circuitSum G c g * circuitSum G c h₂) := mul_nonneg hb p2.le
    linarith

lemma inChamber_smul {G : DiffGraph} {g h : Fin G.E → ℝ} (hh : InChamber G g h)
    {a : ℝ} (ha : 0 < a) :
    InChamber G g (fun e => a * h e) := by
  intro c
  rw [circuitSum_smul]
  have heq : circuitSum G c g * (a * circuitSum G c h) = a * (circuitSum G c g * circuitSum G c h) := by ring
  rw [heq]
  exact mul_pos ha (hh c)

lemma inChamber_ball {G : DiffGraph} {g h : Fin G.E → ℝ} (hh : InChamber G g h) :
    ∃ δ > 0, ∀ v : Fin G.E → ℝ, (∀ e : Fin G.E, |v e| < δ) →
      InChamber G g (fun e => h e + v e) := by
  classical
  have : Fintype (Circuit G) := Fintype.ofFinite (Circuit G)
  by_cases hne : (Finset.univ : Finset (Circuit G)).Nonempty
  · let margin (c : Circuit G) : ℝ := |circuitSum G c h| / ((G.n + 1 : ℕ) : ℝ)
    have hmargin_pos (c : Circuit G) : 0 < margin c :=
      div_pos (abs_pos.mpr (inChamber_isGeneric hh c)) (by positivity)
    let δ : ℝ := Finset.univ.inf' hne margin
    have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr (fun c _ => hmargin_pos c)
    refine ⟨δ, hδ, fun v hv c => ?_⟩
    have hbound : |circuitSum G c v| < |circuitSum G c h| := by
      have hwalk : ∀ w : List (Fin G.E × Bool), |walkSum w v| ≤ (w.length : ℝ) * δ := by
        intro w
        induction w with
        | nil => simp [walkSum]
        | cons s t ih =>
          rw [walkSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hs : |if s.2 then v s.1 else -v s.1| ≤ δ := by
            cases s.2
            · simp only [Bool.false_eq_true, ite_false, abs_neg]; exact (hv s.1).le
            · simp only [ite_true]; exact (hv s.1).le
          have htri := abs_add_le (if s.2 then v s.1 else -v s.1) (walkSum t v)
          linarith
      have hwalk_strict : |walkSum c.edges v| < (c.edges.length : ℝ) * δ := by
        cases hed : c.edges with
        | nil => exact (c.nonempty hed).elim
        | cons s t =>
          rw [walkSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hs : |if s.2 then v s.1 else -v s.1| < δ := by
            cases s.2
            · simp only [Bool.false_eq_true, ite_false, abs_neg]; exact hv s.1
            · simp only [ite_true]; exact hv s.1
          have htri := abs_add_le (if s.2 then v s.1 else -v s.1) (walkSum t v)
          have ht := hwalk t
          linarith
      have hlen : (c.edges.length : ℝ) ≤ ((G.n + 1 : ℕ) : ℝ) := by
        exact_mod_cast circuit_length_le G c
      have hδ_le : δ ≤ margin c := Finset.inf'_le margin (Finset.mem_univ c)
      have hn1_pos : (0 : ℝ) < ((G.n + 1 : ℕ) : ℝ) := by positivity
      calc
        |circuitSum G c v| = |walkSum c.edges v| := rfl
        _ < (c.edges.length : ℝ) * δ := hwalk_strict
        _ ≤ ((G.n + 1 : ℕ) : ℝ) * δ := mul_le_mul_of_nonneg_right hlen hδ.le
        _ ≤ ((G.n + 1 : ℕ) : ℝ) * margin c := mul_le_mul_of_nonneg_left hδ_le hn1_pos.le
        _ = |circuitSum G c h| := by dsimp only [margin]; field_simp [hn1_pos.ne']
    rw [circuitSum_add, mul_add]
    have hprod : 0 < circuitSum G c g * circuitSum G c h := hh c
    have htri : |circuitSum G c g * circuitSum G c v| < |circuitSum G c g * circuitSum G c h| := by
      rw [abs_mul, abs_mul]
      have hg0 : circuitSum G c g ≠ 0 := fun e => by rw [e, zero_mul] at hprod; exact lt_irrefl 0 hprod
      exact mul_lt_mul_of_pos_left hbound (abs_pos.mpr hg0)
    rw [abs_of_pos hprod] at htri
    linarith [neg_abs_le (circuitSum G c g * circuitSum G c v)]
  · refine ⟨1, zero_lt_one, fun _ _ c => (hne ⟨c, Finset.mem_univ c⟩).elim⟩

/-- Loop edges preserve strict sign across any chamber. -/
lemma loop_sign_eq_of_inChamber {G : DiffGraph} {g h : Fin G.E → ℝ}
    (hh : InChamber G g h) {e : Fin G.E} (hl : G.IsLoop e) :
    0 < g e * h e := by
  let c : Circuit G :=
    { base := G.src e
      edges := [(e, true)]
      nonempty := List.cons_ne_nil _ _
      closed := IsSignedWalk.cons rfl (by
        have hdst : orientDst G (e, true) = G.src e := by simp [orientDst, hl.symm]
        rw [hdst]; exact IsSignedWalk.nil _)
      nodupEdges := by simp
      nodupVerts := by simp }
  have hc := hh c
  simpa [circuitSum, walkSum, c] using hc

lemma loop_nonneg_iff_of_inChamber {G : DiffGraph} {g h₁ h₂ : Fin G.E → ℝ}
    (h1 : InChamber G g h₁) (h2 : InChamber G g h₂) {e : Fin G.E} (hl : G.IsLoop e) :
    0 ≤ h₁ e ↔ 0 ≤ h₂ e := by
  have hs1 := loop_sign_eq_of_inChamber h1 hl
  have hs2 := loop_sign_eq_of_inChamber h2 hl
  have hne1 : h₁ e ≠ 0 := fun e0 => by rw [e0, mul_zero] at hs1; exact lt_irrefl 0 hs1
  have hne2 : h₂ e ≠ 0 := fun e0 => by rw [e0, mul_zero] at hs2; exact lt_irrefl 0 hs2
  constructor <;> intro hnn
  · have hpos1 : 0 < h₁ e := lt_of_le_of_ne hnn hne1.symm
    exact (pos_of_mul_pos_right hs2 (pos_of_mul_pos_left hs1 hpos1.le).le).le
  · have hpos2 : 0 < h₂ e := lt_of_le_of_ne hnn hne2.symm
    exact (pos_of_mul_pos_right hs1 (pos_of_mul_pos_left hs2 hpos2.le).le).le

/-! ### Part 2: Directed-cycle Bellman–Ford strict-feasibility dichotomy on chambers -/

private def dirPathSum {E : ℕ} (p : List (Fin E)) (h : Fin E → ℝ) : ℝ :=
  (p.map h).sum

private lemma dirPathSum_append {E : ℕ} (p q : List (Fin E)) (h : Fin E → ℝ) :
    dirPathSum (p ++ q) h = dirPathSum p h + dirPathSum q h := by
  unfold dirPathSum; rw [List.map_append, List.sum_append]

private lemma dirPath_to_signedWalk {G : DiffGraph} {u v : Option (Fin G.n)} {p : List (Fin G.E)}
    (hp : IsDirPath G.src G.dst u v p) :
    IsSignedWalk G u v (p.map (fun e => (e, true))) := by
  induction hp with
  | nil u => exact IsSignedWalk.nil u
  | cons hs _ ih => exact IsSignedWalk.cons hs ih

private lemma walkSum_map_true {E : ℕ} (p : List (Fin E)) (h : Fin E → ℝ) :
    walkSum (p.map (fun e => (e, true))) h = dirPathSum p h := by
  induction p with
  | nil => rfl
  | cons e t ih =>
    rw [List.map_cons, walkSum_cons, ih]
    rfl

private lemma dirPath_split {G : DiffGraph} {u v : Option (Fin G.n)} {p : List (Fin G.E)}
    (hp : IsDirPath G.src G.dst u v p) (k : ℕ) (hk : k ≤ p.length) :
    ∃ w : Option (Fin G.n),
      IsDirPath G.src G.dst u w (p.take k) ∧ IsDirPath G.src G.dst w v (p.drop k) := by
  induction hp generalizing k with
  | nil u => exact ⟨u, by simp [IsDirPath.nil], by simp [IsDirPath.nil]⟩
  | cons hs _ ih =>
    cases k with
    | zero => exact ⟨_, IsDirPath.nil _, IsDirPath.cons hs ‹_›⟩
    | succ k =>
      obtain ⟨w, h1, h2⟩ := ih k (Nat.le_of_succ_le_succ hk)
      exact ⟨w, IsDirPath.cons hs h1, h2⟩

private lemma dirPath_append {G : DiffGraph} {u v w : Option (Fin G.n)} {p q : List (Fin G.E)}
    (hp : IsDirPath G.src G.dst u v p) (hq : IsDirPath G.src G.dst v w q) :
    IsDirPath G.src G.dst u w (p ++ q) := by
  induction hp with
  | nil _ => exact hq
  | cons hs _ ih => exact IsDirPath.cons hs (ih hq)

private lemma dirPath_src_of_take {G : DiffGraph} {u v w : Option (Fin G.n)}
    {p : List (Fin G.E)} (_hp : IsDirPath G.src G.dst u v p) {k : ℕ} (hk : k < p.length)
    (hw : IsDirPath G.src G.dst w v (p.drop k)) :
    G.src (p.get ⟨k, hk⟩) = w := by
  have hdrop : p.drop k = p.get ⟨k, hk⟩ :: p.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [hdrop] at hw
  cases hw with
  | cons hs _ => exact hs

private lemma dirPath_src_nodup_edges_nodup {G : DiffGraph} {p : List (Fin G.E)}
    (h : (p.map G.src).Nodup) : p.Nodup :=
  List.Nodup.of_map G.src h

/-- Any nonempty directed cycle with all simple directed circuits having `h'-sum ≥ 0` has
`dirPathSum p h' ≥ 0` (proven by strong induction on cycle length). -/
private lemma dirCycle_nonneg_of_simple_nonneg (G : DiffGraph) (h' : Fin G.E → ℝ)
    (hsimple : ∀ c : Circuit G, c.IsDirected → 0 ≤ circuitSum G c h') :
    ∀ {u : Option (Fin G.n)} {p : List (Fin G.E)},
      IsDirPath G.src G.dst u u p → 0 ≤ dirPathSum p h' := by
  intro u p hp
  obtain ⟨L, hL⟩ : ∃ L : ℕ, p.length = L := ⟨_, rfl⟩
  induction L using Nat.strong_induction_on generalizing u p with
  | h L ih =>
    cases p with
    | nil => simp [dirPathSum]
    | cons e t =>
      by_cases hnd : ((e :: t).map G.src).Nodup
      · let c : Circuit G :=
          { base := u
            edges := (e :: t).map (fun f => (f, true))
            nonempty := by simp
            closed := dirPath_to_signedWalk hp
            nodupEdges := by
              rw [List.map_map]
              simpa [Function.comp_def] using dirPath_src_nodup_edges_nodup hnd
            nodupVerts := by
              rw [List.map_map]
              simpa [Function.comp_def, orientSrc] using hnd }
        have hdir : c.IsDirected := by
          intro s hs
          rcases List.mem_map.mp hs with ⟨_, _, rfl⟩
          rfl
        have hcs := hsimple c hdir
        unfold circuitSum at hcs
        rwa [walkSum_map_true] at hcs
      · -- Some vertex repeats in `(e :: t).map G.src`; split into two shorter cycles!
        have hex : ∃ i j : Fin (e :: t).length, i < j ∧
            G.src ((e :: t).get i) = G.src ((e :: t).get j) := by
          by_contra hno
          push Not at hno
          apply hnd
          rw [List.nodup_iff_injective_get]
          intro i j hij
          have hi : i.val < (e :: t).length := by simpa using i.isLt
          have hj : j.val < (e :: t).length := by simpa using j.isLt
          have hsrc : G.src ((e :: t).get ⟨i.val, hi⟩) = G.src ((e :: t).get ⟨j.val, hj⟩) := by
            simpa only [List.get_eq_getElem, List.getElem_map] using hij
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hno ⟨i.val, hi⟩ ⟨j.val, hj⟩ hlt hsrc
          · exact hno ⟨j.val, hj⟩ ⟨i.val, hi⟩ hgt hsrc.symm
        rcases hex with ⟨i, j, hij, heq⟩
        obtain ⟨w₁, htake_i, hdrop_i⟩ := dirPath_split hp i.val i.isLt.le
        obtain ⟨w₂, htake_j, hdrop_j⟩ := dirPath_split hp j.val j.isLt.le
        have hw1 : G.src ((e :: t).get i) = w₁ := dirPath_src_of_take hp i.isLt hdrop_i
        have hw2 : G.src ((e :: t).get j) = w₂ := dirPath_src_of_take hp j.isLt hdrop_j
        have hw12 : w₁ = w₂ := hw1.symm.trans (heq.trans hw2)
        have hij_le : i.val ≤ j.val := Nat.le_of_lt hij
        -- Middle cycle: `(e :: t).drop i |>.take (j - i)` from `w₁` to `w₂ = w₁`
        obtain ⟨wmid, hmid, hrem⟩ := dirPath_split hdrop_i (j.val - i.val) (by
          rw [List.length_drop]; have := j.isLt; omega)
        have hrem_eq : ((e :: t).drop i.val).drop (j.val - i.val) = (e :: t).drop j.val := by
          rw [List.drop_drop]; congr 1; omega
        have hwmid_eq : wmid = w₂ := by
          rw [hrem_eq] at hrem
          have h1 := dirPath_src_of_take hp j.isLt hrem
          exact h1.symm.trans hw2
        have hcyc1 : IsDirPath G.src G.dst w₁ w₁ (((e :: t).drop i.val).take (j.val - i.val)) := by
          rw [hwmid_eq, ← hw12] at hmid; exact hmid
        have hcyc2 : IsDirPath G.src G.dst u u ((e :: t).take i.val ++ (e :: t).drop j.val) :=
          dirPath_append htake_i (hw12 ▸ hdrop_j)
        have hlen1 : (((e :: t).drop i.val).take (j.val - i.val)).length < L := by
          have hi := i.isLt; have hj := j.isLt; have hij' : i.val < j.val := hij
          rw [List.length_take, List.length_drop]
          omega
        have hlen2 : ((e :: t).take i.val ++ (e :: t).drop j.val).length < L := by
          have hi := i.isLt; have hj := j.isLt; have hij' : i.val < j.val := hij
          rw [List.length_append, List.length_take, List.length_drop]
          omega
        have hsum1 := ih _ hlen1 hcyc1 rfl
        have hsum2 := ih _ hlen2 hcyc2 rfl
        have hdecomp : e :: t = (e :: t).take i.val ++
            (((e :: t).drop i.val).take (j.val - i.val) ++ (e :: t).drop j.val) := by
          rw [← hrem_eq, List.take_append_drop, List.take_append_drop]
        have hsum_eq : dirPathSum (e :: t) h' =
            dirPathSum (((e :: t).drop i.val).take (j.val - i.val)) h' +
            dirPathSum ((e :: t).take i.val ++ (e :: t).drop j.val) h' := by
          conv_lhs => rw [hdecomp]
          rw [dirPathSum_append, dirPathSum_append, dirPathSum_append]
          ring
        linarith

/-- If a generic chamber is **infeasible**, then `W_G G h = 0` for every `h` in the chamber. -/
theorem W_G_eq_zero_of_infeasible {G : DiffGraph} {g h : Fin G.E → ℝ}
    (hh : InChamber G g h) (hinf : ¬ IsFeasibleChamber G g) :
    W_G G h = 0 := by
  have hinf_h : ¬ IsFeasibleChamber G h := mt (isFeasibleChamber_of_inChamber hh).mp hinf
  unfold IsFeasibleChamber at hinf_h
  push Not at hinf_h
  rcases hinf_h with ⟨c, hdir, hle⟩
  have hlt : circuitSum G c h < 0 := lt_of_le_of_ne hle (inChamber_isGeneric hh c)
  have hQ0 : ∀ N : ℕ, 1 ≤ N → Q_N G N h = 0 := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hempty : gridSet G N h = ∅ := by
      ext z
      simp only [Finset.notMem_empty, iff_false]
      intro hz
      rw [mem_gridSet] at hz
      have hsum_le : walkSum c.edges (fun e => (diffOpZ G e z : ℝ)) ≤
          walkSum c.edges (fun e => (N : ℝ) * h e) := by
        have hstep : ∀ w : List (Fin G.E × Bool), (∀ s ∈ w, s.2 = true) →
            walkSum w (fun e => (diffOpZ G e z : ℝ)) ≤ walkSum w (fun e => (N : ℝ) * h e) := by
          intro w hw
          induction w with
          | nil => simp [walkSum]
          | cons s t ih =>
            have hs : s.2 = true := hw s (List.mem_cons_self ..)
            have ht : ∀ s' ∈ t, s'.2 = true := fun s' hs' => hw s' (List.mem_cons_of_mem _ hs')
            simp only [walkSum_cons, hs, ite_true]
            linarith [hz s.1, ih ht]
        exact hstep c.edges hdir
      have hlhs : walkSum c.edges (fun e => (diffOpZ G e z : ℝ)) = 0 := by
        have heq : (fun e => (diffOpZ G e z : ℝ)) = (fun e => diffOp G e (fun i => (z i : ℝ))) :=
          funext (fun e => diffOpZ_cast G e z)
        rw [heq]
        exact circuitSum_diffOp G c _
      have hrhs : walkSum c.edges (fun e => (N : ℝ) * h e) = (N : ℝ) * circuitSum G c h :=
        walkSum_smul c.edges (N : ℝ) h
      rw [hlhs, hrhs] at hsum_le
      nlinarith
    unfold Q_N
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  have ht0 : Tendsto (fun N => Q_N G N h) atTop (nhds 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop 1] with N hN; exact (hQ0 N hN).symm)
  exact tendsto_nhds_unique (tendsto_Q_N_W_G G h) ht0

/-- **Bellman–Ford strict feasibility on feasible chambers**: if `IsFeasibleChamber G g` and
`InChamber G g h`, then there exists a strictly feasible potential `z` (`∀ e, diffOp G e z < h e`). -/
theorem exists_strict_feasible_of_feasible {G : DiffGraph} {g h : Fin G.E → ℝ}
    (hh : InChamber G g h) (hfeas : IsFeasibleChamber G g) :
    ∃ z : Fin G.n → ℝ, ∀ e : Fin G.E, diffOp G e z < h e := by
  classical
  have hfeas_h : IsFeasibleChamber G h := (isFeasibleChamber_of_inChamber hh).mpr hfeas
  have : Fintype (Circuit G) := Fintype.ofFinite (Circuit G)
  let DirCircs := Finset.univ.filter (fun c : Circuit G => c.IsDirected)
  have hex_delta : ∃ δ : ℝ, 0 < δ ∧
      ∀ c : Circuit G, c.IsDirected → 0 ≤ circuitSum G c (fun e => h e - δ) := by
    by_cases hne : DirCircs.Nonempty
    · let val (c : Circuit G) : ℝ := circuitSum G c h / (c.edges.length : ℝ)
      have hval_pos (c : Circuit G) (hc : c ∈ DirCircs) : 0 < val c := by
        have hdir : c.IsDirected := (Finset.mem_filter.mp hc).2
        have hlen : 0 < c.edges.length := List.length_pos_of_ne_nil c.nonempty
        exact div_pos (hfeas_h c hdir) (by exact_mod_cast hlen)
      let δ : ℝ := DirCircs.inf' hne val
      have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr hval_pos
      refine ⟨δ, hδ, fun c hdir => ?_⟩
      have hmem : c ∈ DirCircs := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hdir⟩
      have hle : δ ≤ val c := Finset.inf'_le val hmem
      have hlen_pos : (0 : ℝ) < (c.edges.length : ℝ) := by
        exact_mod_cast List.length_pos_of_ne_nil c.nonempty
      have hsub_eq : circuitSum G c (fun e => h e - δ) =
          circuitSum G c h - (c.edges.length : ℝ) * δ := by
        have hstep : ∀ w : List (Fin G.E × Bool), (∀ s ∈ w, s.2 = true) →
            walkSum w (fun e => h e - δ) = walkSum w h - (w.length : ℝ) * δ := by
          intro w hw
          induction w with
          | nil => simp [walkSum]
          | cons s t ih =>
            have hs := hw s (List.mem_cons_self ..)
            have ht : ∀ s' ∈ t, s'.2 = true := fun s' hs' => hw s' (List.mem_cons_of_mem _ hs')
            simp only [walkSum_cons, hs, ite_true, List.length_cons, Nat.cast_add, Nat.cast_one, ih ht]
            ring
        exact hstep c.edges hdir
      rw [hsub_eq]
      have hmul := (le_div_iff₀ hlen_pos).mp hle
      linarith
    · refine ⟨1, zero_lt_one, fun c hdir => ?_⟩
      exact (hne ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hdir⟩⟩).elim
  rcases hex_delta with ⟨δ, hδ, hnonneg_simple⟩
  let h' : Fin G.E → ℝ := fun e => h e - δ
  have hcyc_nn : ∀ {u : Option (Fin G.n)} {p : List (Fin G.E)},
      IsDirPath G.src G.dst u u p → 0 ≤ dirPathSum p h' :=
    dirCycle_nonneg_of_simple_nonneg G h' hnonneg_simple
  -- Define shortest-path potential `d u` over all directed paths `none ⇝ u` of length `≤ G.n`
  let ShortPaths (u : Option (Fin G.n)) :=
    {p : Σ k : Fin (G.n + 1), Fin k.val → Fin G.E //
      IsDirPath G.src G.dst none u (List.ofFn p.2)}
  have hShort_ne (u : Option (Fin G.n)) : Nonempty (ShortPaths u) := by
    obtain ⟨p, hp⟩ := G.strongConn none u
    obtain ⟨q, hq, hqlen⟩ := exists_short_dirPath hp
    refine ⟨⟨⟨⟨q.length, Nat.lt_succ_of_le hqlen⟩, fun i => q.get i⟩, ?_⟩⟩
    simpa [List.ofFn_get] using hq
  have (u : Option (Fin G.n)) : Fintype (ShortPaths u) := inferInstance
  let dist (u : Option (Fin G.n)) : ℝ :=
    (Finset.univ : Finset (ShortPaths u)).inf' (Finset.univ_nonempty_iff.mpr (hShort_ne u))
      (fun p => dirPathSum (List.ofFn p.1.2) h')
  have hdist_le (u : Option (Fin G.n)) (p : List (Fin G.E)) (hp : IsDirPath G.src G.dst none u p) :
      dist u ≤ dirPathSum p h' := by
    obtain ⟨L, hL⟩ : ∃ L : ℕ, p.length = L := ⟨_, rfl⟩
    induction L using Nat.strong_induction_on generalizing p with
    | h L ih =>
      by_cases hle : L ≤ G.n
      · let sp : ShortPaths u := ⟨⟨⟨p.length, Nat.lt_succ_of_le (hL.trans_le hle)⟩,
          fun i => p.get i⟩, by simpa [List.ofFn_get] using hp⟩
        have hinf := Finset.inf'_le (fun q : ShortPaths u => dirPathSum (List.ofFn q.1.2) h')
          (Finset.mem_univ sp)
        simpa [sp, List.ofFn_get] using hinf
      · -- Path has length > G.n, so some vertex repeats; remove the nonnegative cycle!
        have hgt : G.n + 1 < L + 1 := by omega
        have hvert : ∀ k : Fin (L + 1), ∃ w : Option (Fin G.n),
            IsDirPath G.src G.dst none w (p.take k.val) ∧ IsDirPath G.src G.dst w u (p.drop k.val) :=
          fun k => dirPath_split hp k.val (by omega)
        choose vert hvert using hvert
        have hcard : Fintype.card (Option (Fin G.n)) < Fintype.card (Fin (L + 1)) := by
          simp only [Fintype.card_option, Fintype.card_fin]; exact hgt
        obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt vert hcard
        wlog hlt : i < j generalizing i j
        · exact this j i hij.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
        obtain ⟨wmid, hmid, hrem⟩ := dirPath_split (hvert i).2 (j.val - i.val) (by
          rw [List.length_drop, hL]; have := j.isLt; omega)
        have hrem_eq : (p.drop i.val).drop (j.val - i.val) = p.drop j.val := by
          rw [List.drop_drop]; congr 1; omega
        -- Check `wmid = vert j` (or if `j = L`, `p.drop j = []` so `wmid = u = vert j`)
        have hwmid : wmid = vert j := by
          rw [hrem_eq] at hrem
          by_cases hjL : j.val < p.length
          · have h1 := dirPath_src_of_take hp hjL hrem
            have h2 := dirPath_src_of_take hp hjL (hvert j).2
            exact h1.symm.trans h2
          · have hdrop0 : p.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
            rw [hdrop0] at hrem
            have h2 := (hvert j).2
            rw [hdrop0] at h2
            cases hrem; cases h2; rfl
        have hcyc : IsDirPath G.src G.dst (vert i) (vert i) ((p.drop i.val).take (j.val - i.val)) := by
          rw [hwmid, ← heq] at hmid; exact hmid
        have hcyc_ge : 0 ≤ dirPathSum ((p.drop i.val).take (j.val - i.val)) h' := hcyc_nn hcyc
        let q := p.take i.val ++ p.drop j.val
        have hq : IsDirPath G.src G.dst none u q := dirPath_append (hvert i).1 (heq ▸ (hvert j).2)
        have hqlen : q.length < L := by
          dsimp only [q]
          rw [List.length_append, List.length_take, List.length_drop, hL]
          have hi := i.isLt; have hj := j.isLt; have hij' : i.val < j.val := hlt
          omega
        have hdecomp : p = p.take i.val ++ ((p.drop i.val).take (j.val - i.val) ++ p.drop j.val) := by
          rw [← hrem_eq, List.take_append_drop, List.take_append_drop]
        have hsum_eq : dirPathSum p h' =
            dirPathSum q h' + dirPathSum ((p.drop i.val).take (j.val - i.val)) h' := by
          conv_lhs => rw [hdecomp]
          dsimp only [q]
          rw [dirPathSum_append, dirPathSum_append, dirPathSum_append]
          ring
        linarith [ih q.length hqlen q hq rfl]
  have hdist_none : dist none = 0 := by
    apply le_antisymm
    · exact (hdist_le none [] (IsDirPath.nil none)).trans_eq (by simp [dirPathSum])
    · rw [Finset.le_inf'_iff]
      intro sp _
      exact hcyc_nn sp.2
  have hdist_edge (e : Fin G.E) : dist (G.dst e) ≤ dist (G.src e) + h' e := by
    obtain ⟨sp, _, hsp_eq⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty_iff.mpr (hShort_ne (G.src e)))
      (fun p : ShortPaths (G.src e) => dirPathSum (List.ofFn p.1.2) h')
    have hpath : IsDirPath G.src G.dst none (G.dst e) (List.ofFn sp.1.2 ++ [e]) :=
      dirPath_append sp.2 (IsDirPath.cons rfl (IsDirPath.nil _))
    have hle := hdist_le (G.dst e) _ hpath
    rw [dirPathSum_append, ← hsp_eq] at hle
    have h1 : dirPathSum [e] h' = h' e := by simp [dirPathSum]
    rwa [h1] at hle
  refine ⟨fun i => dist (some i), fun e => ?_⟩
  have hev : ∀ u : Option (Fin G.n), evalVert (fun i => dist (some i)) u = dist u := by
    intro u; cases u with
    | none => exact hdist_none.symm
    | some i => rfl
  unfold diffOp
  rw [hev (G.dst e), hev (G.src e)]
  have h1 := hdist_edge e
  dsimp only [h'] at h1
  linarith

/-- Every feasible chamber has strictly positive `W_G G h`. -/
theorem W_G_pos_of_feasible {G : DiffGraph} {g h : Fin G.E → ℝ}
    (hh : InChamber G g h) (hfeas : IsFeasibleChamber G g) :
    0 < W_G G h :=
  W_G_pos_of_strict_feasible G (exists_strict_feasible_of_feasible hh hfeas)

/-! ### Part 3: Nonloop edge contraction `contract G e`, parameter map `contractParam`, and circuit lifting -/

lemma pos_n_of_nonloop {G : DiffGraph} {e : Fin G.E} (hnl : ¬ G.IsLoop e) : 0 < G.n := by
  by_contra h0
  have hn0 : G.n = 0 := by omega
  apply hnl
  unfold DiffGraph.IsLoop
  cases hs : G.src e with
  | none =>
    cases hd : G.dst e with
    | none => rfl
    | some j => exact (Nat.not_lt_zero j.val (hn0 ▸ j.isLt)).elim
  | some i => exact (Nat.not_lt_zero i.val (hn0 ▸ i.isLt)).elim

lemma pos_E_of_edge {G : DiffGraph} (e : Fin G.E) : 0 < G.E :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) e.isLt

/-- Helper avoiding dependent-match generalization on `G.src e, G.dst e`. -/
def elimVertAux {n : ℕ} : (s d : Option (Fin n)) → s ≠ d → Fin n
  | _, some j, _ => j
  | some i, none, _ => i
  | none, none, h => (h rfl).elim

def mergeTargetAux {n : ℕ} : Option (Fin n) → Option (Fin n) → Option (Fin n)
  | s, some _ => s
  | _, none => none

/-- The free vertex eliminated when contracting a nonloop edge `e`. -/
def elimVert (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) : Fin G.n :=
  elimVertAux (G.src e) (G.dst e) hnl

/-- The surviving vertex into which `some (elimVert G e hnl)` is merged. -/
def mergeTarget (G : DiffGraph) (e : Fin G.E) (_hnl : ¬ G.IsLoop e) : Option (Fin G.n) :=
  mergeTargetAux (G.src e) (G.dst e)

lemma elimVert_cases (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) :
    (G.dst e = some (elimVert G e hnl) ∧ mergeTarget G e hnl = G.src e) ∨
    (G.dst e = none ∧ G.src e = some (elimVert G e hnl) ∧ mergeTarget G e hnl = none) := by
  unfold elimVert mergeTarget
  have haux : ∀ (s d : Option (Fin G.n)) (h : s ≠ d),
      (d = some (elimVertAux s d h) ∧ mergeTargetAux s d = s) ∨
      (d = none ∧ s = some (elimVertAux s d h) ∧ mergeTargetAux s d = none) := by
    intro s d h
    cases d with
    | some j => left; exact ⟨rfl, rfl⟩
    | none =>
      cases s with
      | some i => right; exact ⟨rfl, rfl, rfl⟩
      | none => exact (h rfl).elim
  exact haux (G.src e) (G.dst e) hnl

lemma mergeTarget_ne_elimVert (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) :
    mergeTarget G e hnl ≠ some (elimVert G e hnl) := by
  rcases elimVert_cases G e hnl with ⟨hd, hm⟩ | ⟨_, _, hm⟩
  · rw [hm, ← hd]; exact hnl
  · rw [hm]; simp

/-- Injection `Fin (G.n - 1) → Fin G.n` skipping `elimVert G e hnl`. -/
def liftFree (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) (i : Fin (G.n - 1)) : Fin G.n :=
  let hn := Nat.sub_add_cancel (pos_n_of_nonloop hnl)
  let k₀ : Fin ((G.n - 1) + 1) := (elimVert G e hnl).cast hn.symm
  (k₀.succAbove i).cast hn

lemma liftFree_ne_elimVert (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) (i : Fin (G.n - 1)) :
    liftFree G e hnl i ≠ elimVert G e hnl := by
  intro h
  unfold liftFree at h
  have h' : ((elimVert G e hnl).cast (Nat.sub_add_cancel (pos_n_of_nonloop hnl)).symm).succAbove i =
      (elimVert G e hnl).cast (Nat.sub_add_cancel (pos_n_of_nonloop hnl)).symm := by
    apply Fin.ext
    simpa using congrArg Fin.val h
  exact Fin.succAbove_ne _ i h'

lemma liftFree_injective (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) :
    Function.Injective (liftFree G e hnl) := by
  intro i₁ i₂ h
  unfold liftFree at h
  have h' : ((elimVert G e hnl).cast (Nat.sub_add_cancel (pos_n_of_nonloop hnl)).symm).succAbove i₁ =
      ((elimVert G e hnl).cast (Nat.sub_add_cancel (pos_n_of_nonloop hnl)).symm).succAbove i₂ :=
    Fin.ext (by simpa using congrArg Fin.val h)
  exact Fin.succAbove_right_injective h'

/-- Cleanly construct `projFree'` via `Fin.exists_succAbove_eq`. -/
noncomputable def projFree' (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e)
    (v : Fin G.n) (hv : v ≠ elimVert G e hnl) : Fin (G.n - 1) :=
  let hn := Nat.sub_add_cancel (pos_n_of_nonloop hnl)
  let k₀ : Fin ((G.n - 1) + 1) := (elimVert G e hnl).cast hn.symm
  let v' : Fin ((G.n - 1) + 1) := v.cast hn.symm
  Classical.choose (Fin.exists_succAbove_eq (x := v') (y := k₀)
    (fun h => hv (Fin.ext (by simpa [v', k₀] using congrArg Fin.val h))))

lemma liftFree_projFree' (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e)
    (v : Fin G.n) (hv : v ≠ elimVert G e hnl) :
    liftFree G e hnl (projFree' G e hnl v hv) = v := by
  unfold liftFree projFree'
  have hspec := Classical.choose_spec (Fin.exists_succAbove_eq
    (x := v.cast (Nat.sub_add_cancel (pos_n_of_nonloop hnl)).symm)
    (y := (elimVert G e hnl).cast (Nat.sub_add_cancel (pos_n_of_nonloop hnl)).symm)
    (fun h => hv (Fin.ext (by simpa using congrArg Fin.val h))))
  apply Fin.ext
  simpa using congrArg Fin.val hspec

lemma projFree'_liftFree (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) (i : Fin (G.n - 1)) :
    projFree' G e hnl (liftFree G e hnl i) (liftFree_ne_elimVert G e hnl i) = i :=
  liftFree_injective G e hnl (liftFree_projFree' G e hnl _ _)

/-- Helper for `projVert` on vertices distinct from `some (elimVert G e hnl)`. -/
noncomputable def projVertNonElim (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) :
    (m : Option (Fin G.n)) → m ≠ some (elimVert G e hnl) → Option (Fin (G.n - 1))
  | none, _ => none
  | some u, hm => some (projFree' G e hnl u (fun h => hm (by rw [h])))

/-- Vertex projection `Option (Fin G.n) → Option (Fin (G.n - 1))` merging `G.src e` and `G.dst e`. -/
noncomputable def projVert (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) :
    Option (Fin G.n) → Option (Fin (G.n - 1))
  | none => none
  | some v =>
    if hv : v = elimVert G e hnl then
      projVertNonElim G e hnl (mergeTarget G e hnl) (mergeTarget_ne_elimVert G e hnl)
    else
      some (projFree' G e hnl v hv)

/-- Right inverse `Option (Fin (G.n - 1)) → Option (Fin G.n)` of `projVert`. -/
def liftVert (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) :
    Option (Fin (G.n - 1)) → Option (Fin G.n)
  | none => none
  | some i => some (liftFree G e hnl i)

lemma projVert_none (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) :
    projVert G e hnl none = none := rfl

lemma projVert_liftVert (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e)
    (w : Option (Fin (G.n - 1))) :
    projVert G e hnl (liftVert G e hnl w) = w := by
  cases w with
  | none => rfl
  | some i =>
    simp only [liftVert, projVert, liftFree_ne_elimVert, dite_false, projFree'_liftFree]

lemma projVert_eq_projVertNonElim (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e)
    (m : Option (Fin G.n)) (hm : m ≠ some (elimVert G e hnl)) :
    projVertNonElim G e hnl m hm = projVert G e hnl m := by
  cases m with
  | none => rfl
  | some u =>
    have hu : u ≠ elimVert G e hnl := fun h => hm (by rw [h])
    simp [projVertNonElim, projVert, hu]

lemma projVert_elimVert (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) :
    projVert G e hnl (some (elimVert G e hnl)) = projVert G e hnl (mergeTarget G e hnl) := by
  simp only [projVert, dite_true]
  exact projVert_eq_projVertNonElim G e hnl (mergeTarget G e hnl) (mergeTarget_ne_elimVert G e hnl)

lemma projVert_src_eq_dst (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) :
    projVert G e hnl (G.src e) = projVert G e hnl (G.dst e) := by
  have he := projVert_elimVert G e hnl
  rcases elimVert_cases G e hnl with ⟨hd, hm⟩ | ⟨hd, hs, hm⟩
  · rw [← hd, hm] at he; exact he.symm
  · rw [← hs, hm, ← hd] at he; exact he

lemma projVert_eq_iff (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e)
    (u v : Option (Fin G.n)) :
    projVert G e hnl u = projVert G e hnl v ↔
      u = v ∨ (u = G.src e ∧ v = G.dst e) ∨ (u = G.dst e ∧ v = G.src e) := by
  have hp_elim := projVert_elimVert G e hnl
  have hpair : (some (elimVert G e hnl) = G.dst e ∧ mergeTarget G e hnl = G.src e) ∨
      (some (elimVert G e hnl) = G.src e ∧ mergeTarget G e hnl = G.dst e) := by
    rcases elimVert_cases G e hnl with ⟨hd, hm⟩ | ⟨hd, hs, hm⟩
    · left; exact ⟨hd.symm, hm⟩
    · right; exact ⟨hs.symm, hm.trans hd.symm⟩
  have hrepr (x : Option (Fin G.n)) :
      ∃ x', x' ≠ some (elimVert G e hnl) ∧
        (x' = x ∨ (x = some (elimVert G e hnl) ∧ x' = mergeTarget G e hnl)) ∧
        projVert G e hnl x = projVert G e hnl x' := by
    by_cases hx : x = some (elimVert G e hnl)
    · exact ⟨mergeTarget G e hnl, mergeTarget_ne_elimVert G e hnl, Or.inr ⟨hx, rfl⟩,
        hx ▸ hp_elim⟩
    · exact ⟨x, hx, Or.inl rfl, rfl⟩
  have hinj_nonelim {x y : Option (Fin G.n)}
      (hx : x ≠ some (elimVert G e hnl)) (hy : y ≠ some (elimVert G e hnl))
      (heq : projVert G e hnl x = projVert G e hnl y) : x = y := by
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some b =>
        have hb : b ≠ elimVert G e hnl := fun h => hy (by rw [h])
        simp [projVert, hb] at heq
    | some a =>
      have ha : a ≠ elimVert G e hnl := fun h => hx (by rw [h])
      cases y with
      | none => simp [projVert, ha] at heq
      | some b =>
        have hb : b ≠ elimVert G e hnl := fun h => hy (by rw [h])
        simp only [projVert, ha, hb, dite_false, Option.some.injEq] at heq
        have h1 := congrArg (liftFree G e hnl) heq
        rw [liftFree_projFree', liftFree_projFree'] at h1
        rw [h1]
  constructor
  · intro heq
    obtain ⟨u', hu'ne, hu'rel, hu'p⟩ := hrepr u
    obtain ⟨v', hv'ne, hv'rel, hv'p⟩ := hrepr v
    have huv' : u' = v' := hinj_nonelim hu'ne hv'ne (hu'p.symm.trans (heq.trans hv'p))
    rcases hu'rel with rfl | ⟨rfl, rfl⟩ <;> rcases hv'rel with rfl | ⟨rfl, rfl⟩
    · exact Or.inl huv'
    · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; left; exact ⟨huv'.trans h2, h1⟩
      · right; right; exact ⟨huv'.trans h2, h1⟩
    · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; right; exact ⟨h1, huv'.symm.trans h2⟩
      · right; left; exact ⟨h1, huv'.symm.trans h2⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact projVert_src_eq_dst G e hnl
    · exact (projVert_src_eq_dst G e hnl).symm

/-- Edge inclusion `Fin (G.E - 1) → Fin G.E` skipping `e`. -/
def liftEdge (G : DiffGraph) (e : Fin G.E) (f' : Fin (G.E - 1)) : Fin G.E :=
  let hE := Nat.sub_add_cancel (pos_E_of_edge e)
  let e₀ : Fin ((G.E - 1) + 1) := e.cast hE.symm
  (e₀.succAbove f').cast hE

lemma liftEdge_ne (G : DiffGraph) (e : Fin G.E) (f' : Fin (G.E - 1)) :
    liftEdge G e f' ≠ e := by
  intro h
  unfold liftEdge at h
  have h' : (e.cast (Nat.sub_add_cancel (pos_E_of_edge e)).symm).succAbove f' =
      e.cast (Nat.sub_add_cancel (pos_E_of_edge e)).symm :=
    Fin.ext (by simpa using congrArg Fin.val h)
  exact Fin.succAbove_ne _ f' h'

lemma liftEdge_injective (G : DiffGraph) (e : Fin G.E) : Function.Injective (liftEdge G e) := by
  intro f₁ f₂ h
  unfold liftEdge at h
  have h' : (e.cast (Nat.sub_add_cancel (pos_E_of_edge e)).symm).succAbove f₁ =
      (e.cast (Nat.sub_add_cancel (pos_E_of_edge e)).symm).succAbove f₂ :=
    Fin.ext (by simpa using congrArg Fin.val h)
  exact Fin.succAbove_right_injective h'

lemma exists_liftEdge_eq (G : DiffGraph) (e f : Fin G.E) (hf : f ≠ e) :
    ∃ f' : Fin (G.E - 1), liftEdge G e f' = f := by
  let hE := Nat.sub_add_cancel (pos_E_of_edge e)
  obtain ⟨f', hf'⟩ := Fin.exists_succAbove_eq
    (x := f.cast hE.symm) (y := e.cast hE.symm)
    (fun h => hf (Fin.ext (by simpa using congrArg Fin.val h)))
  exact ⟨f', Fin.ext (by simpa [liftEdge] using congrArg Fin.val hf')⟩

/-- Contract a nonloop edge `e` in `G`, yielding a strongly connected `DiffGraph` with
`n - 1` free vertices and `E - 1` edges. -/
noncomputable def contract (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) : DiffGraph where
  n := G.n - 1
  E := G.E - 1
  src f' := projVert G e hnl (G.src (liftEdge G e f'))
  dst f' := projVert G e hnl (G.dst (liftEdge G e f'))
  strongConn u' v' := by
    obtain ⟨p, hp⟩ := G.strongConn (liftVert G e hnl u') (liftVert G e hnl v')
    have hproj : ∀ {a b : Option (Fin G.n)} {q : List (Fin G.E)},
        IsDirPath G.src G.dst a b q →
        ∃ q' : List (Fin (G.E - 1)),
          IsDirPath (fun f' => projVert G e hnl (G.src (liftEdge G e f')))
            (fun f' => projVert G e hnl (G.dst (liftEdge G e f')))
            (projVert G e hnl a) (projVert G e hnl b) q' := by
      intro a b q hq
      induction hq with
      | nil u => exact ⟨[], IsDirPath.nil _⟩
      | @cons u w f r hsrc hr ih =>
        obtain ⟨r', hr'⟩ := ih
        by_cases hfe : f = e
        · subst hfe
          rw [← hsrc]
          exact ⟨r', (projVert_src_eq_dst G f hnl) ▸ hr'⟩
        · obtain ⟨f', hf'⟩ := exists_liftEdge_eq G e f hfe
          refine ⟨f' :: r', IsDirPath.cons ?_ ?_⟩
          · rw [hf', hsrc]
          · rw [hf']; exact hr'
    obtain ⟨p', hp'⟩ := hproj hp
    rw [projVert_liftVert, projVert_liftVert] at hp'
    exact ⟨p', hp'⟩

/-- Linear parameter contraction map `F_e : ℝ^E → ℝ^{E-1}` (equation `(3)`). -/
def contractParam (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) (h : Fin G.E → ℝ) :
    Fin (contract G e hnl).E → ℝ :=
  fun f' =>
    let f := liftEdge G e f'
    h f - ((if G.dst f = G.dst e then (1 : ℝ) else 0) -
           (if G.src f = G.dst e then (1 : ℝ) else 0)) * h e

lemma contractParam_add (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) (h k : Fin G.E → ℝ) :
    contractParam G e hnl (fun f => h f + k f) =
      fun f' => contractParam G e hnl h f' + contractParam G e hnl k f' := by
  funext f'; unfold contractParam; dsimp only; ring

lemma contractParam_smul (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) (a : ℝ) (h : Fin G.E → ℝ) :
    contractParam G e hnl (fun f => a * h f) = fun f' => a * contractParam G e hnl h f' := by
  funext f'; unfold contractParam; dsimp only; ring

lemma contractParam_linear (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e) :
    ∃ (L : (Fin G.E → ℝ) →ₗ[ℝ] (Fin (contract G e hnl).E → ℝ)), ∀ h, L h = contractParam G e hnl h := by
  refine ⟨{ toFun := contractParam G e hnl
            map_add' := fun h k => contractParam_add G e hnl h k
            map_smul' := fun a h => contractParam_smul G e hnl a h }, fun _ => rfl⟩

/-- Walk telescoping identity for `contractParam` along any signed walk in `G` avoiding `e`. -/
private lemma walkSum_contractParam {G : DiffGraph} {e : Fin G.E} (hnl : ¬ G.IsLoop e)
    {u v : Option (Fin G.n)} {w' : List (Fin (contract G e hnl).E × Bool)}
    (hw : IsSignedWalk G u v (w'.map (fun s => (liftEdge G e s.1, s.2))))
    (h : Fin G.E → ℝ) :
    walkSum w' (contractParam G e hnl h) =
      walkSum (w'.map (fun s => (liftEdge G e s.1, s.2))) h -
        ((if v = G.dst e then (1 : ℝ) else 0) - (if u = G.dst e then (1 : ℝ) else 0)) * h e := by
  induction w' generalizing u with
  | nil =>
    cases hw
    simp [walkSum]
  | cons s t ih =>
    cases hw with
    | cons hs hrest =>
      have iht := ih hrest
      rw [walkSum_cons, List.map_cons, walkSum_cons, iht]
      rcases s with ⟨f', b⟩
      cases b with
      | true =>
        simp only [orientSrc, orientDst, ite_true] at hs ⊢
        unfold contractParam; dsimp only
        rw [hs]; ring
      | false =>
        simp only [orientSrc, orientDst, Bool.false_eq_true, ite_false] at hs ⊢
        unfold contractParam; dsimp only
        rw [hs]; ring

/-- Cyclic rotation helper on simple circuits: if `w_0` appears at index `k`, rotating `edges`
by `k` preserves the circuit invariants and `walkSum`. -/
private lemma circuit_rotate {G : DiffGraph} (c : Circuit G) (k : ℕ) (hk : k < c.edges.length) :
    ∃ c' : Circuit G,
      c'.base = orientSrc G (c.edges.get ⟨k, hk⟩) ∧
      c'.edges = c.edges.drop k ++ c.edges.take k ∧
      (∀ h, circuitSum G c' h = circuitSum G c h) := by
  have hsplit : ∀ {u v : Option (Fin G.n)} {w : List (Fin G.E × Bool)},
      IsSignedWalk G u v w → ∀ m ≤ w.length,
        ∃ z, IsSignedWalk G u z (w.take m) ∧ IsSignedWalk G z v (w.drop m) := by
    intro u v w hw m hm
    induction hw generalizing m with
    | nil u => exact ⟨u, by simp [IsSignedWalk.nil], by simp [IsSignedWalk.nil]⟩
    | cons hs hrest ih =>
      cases m with
      | zero => exact ⟨_, IsSignedWalk.nil _, IsSignedWalk.cons hs hrest⟩
      | succ m =>
        obtain ⟨z, h1, h2⟩ := ih m (Nat.le_of_succ_le_succ hm)
        exact ⟨z, IsSignedWalk.cons hs h1, h2⟩
  obtain ⟨z, htake, hdrop⟩ := hsplit c.closed k hk.le
  have hz : z = orientSrc G (c.edges.get ⟨k, hk⟩) := by
    have hd : c.edges.drop k = c.edges.get ⟨k, hk⟩ :: c.edges.drop (k + 1) :=
      List.drop_eq_getElem_cons hk
    rw [hd] at hdrop
    cases hdrop with
    | cons hs _ => exact hs.symm
  have hperm : (c.edges.drop k ++ c.edges.take k).Perm c.edges :=
    (List.perm_append_comm).trans (by rw [List.take_append_drop])
  let c' : Circuit G :=
    { base := z
      edges := c.edges.drop k ++ c.edges.take k
      nonempty := by
        intro h0
        have hlen := congrArg List.length h0
        simp only [List.length_append, List.length_drop, List.length_take, List.length_nil] at hlen
        omega
      closed := isSignedWalk_append hdrop htake
      nodupEdges := (hperm.map Prod.fst).nodup_iff.mpr c.nodupEdges
      nodupVerts := (hperm.map (orientSrc G)).nodup_iff.mpr c.nodupVerts }
  refine ⟨c', hz, rfl, fun h => ?_⟩
  unfold circuitSum
  rw [walkSum_append, add_comm, ← walkSum_append, List.take_append_drop]

private lemma isSignedWalk_nil_eq {G : DiffGraph} {u v : Option (Fin G.n)}
    (h : IsSignedWalk G u v []) : u = v := by
  cases h; rfl

private lemma isSignedWalk_cons_src {G : DiffGraph} {u v : Option (Fin G.n)}
    {s : Fin G.E × Bool} {t : List (Fin G.E × Bool)}
    (h : IsSignedWalk G u v (s :: t)) : orientSrc G s = u := by
  cases h with
  | cons hs _ => exact hs

/-- **Circuit lifting under contraction**: for every simple circuit `c'` of `contract G e hnl`,
there exists a simple circuit `c` of `G` such that `circuitSum (contract G e hnl) c' (contractParam G e hnl h) = circuitSum G c h`
for ALL `h : Fin G.E → ℝ`! -/
theorem exists_lifted_circuit (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e)
    (c' : Circuit (contract G e hnl)) :
    ∃ c : Circuit G, ∀ h : Fin G.E → ℝ,
      circuitSum (contract G e hnl) c' (contractParam G e hnl h) = circuitSum G c h := by
  let G' := contract G e hnl
  let m : Option (Fin G'.n) := projVert G e hnl (G.src e)
  -- Helper: lift a walk `w'` in `G'` whose internal vertices avoid `m`!
  have hlift_walk : ∀ {a' b' : Option (Fin G'.n)} {w' : List (Fin G'.E × Bool)},
      IsSignedWalk G' a' b' w' →
      (∀ s ∈ w'.tail, orientSrc G' s ≠ m) →
      w' ≠ [] →
      ∃ u v : Option (Fin G.n),
        projVert G e hnl u = a' ∧ projVert G e hnl v = b' ∧
        IsSignedWalk G u v (w'.map (fun s => (liftEdge G e s.1, s.2))) := by
    intro a' b' w' hw' hnotm hne
    induction w' generalizing a' with
    | nil => exact (hne rfl).elim
    | cons s t ih =>
      have hcons : orientSrc G' s = a' ∧ IsSignedWalk G' (orientDst G' s) b' t := by
        cases hw' with | cons hs hrest => exact ⟨hs, hrest⟩
      rcases hcons with ⟨hs, hrest⟩
      let sG : Fin G.E × Bool := (liftEdge G e s.1, s.2)
      have hpsrc : projVert G e hnl (orientSrc G sG) = orientSrc G' s := by
        rcases s with ⟨f', b⟩; cases b <;> rfl
      have hpdst : projVert G e hnl (orientDst G sG) = orientDst G' s := by
        rcases s with ⟨f', b⟩; cases b <;> rfl
      cases t with
      | nil =>
        have hbeq : orientDst G' s = b' := isSignedWalk_nil_eq hrest
        exact ⟨orientSrc G sG, orientDst G sG, hpsrc.trans hs, hpdst.trans hbeq,
          IsSignedWalk.cons rfl (IsSignedWalk.nil _)⟩
      | cons s₂ t₂ =>
        have hnotm_tail : ∀ x ∈ t₂, orientSrc G' x ≠ m := fun x hx =>
          hnotm x (List.mem_cons_of_mem _ hx)
        obtain ⟨u₂, v₂, hu2, hv2, hwalk2⟩ := ih hrest hnotm_tail (List.cons_ne_nil _ _)
        have hne_m : orientDst G' s ≠ m := by
          have hs2 : orientSrc G' s₂ = orientDst G' s := by
            cases hrest with | cons h => exact h
          rw [← hs2]
          exact hnotm s₂ (List.mem_cons_self ..)
        have hproj_eq : projVert G e hnl (orientDst G sG) = projVert G e hnl u₂ :=
          hpdst.trans hu2.symm
        have hdst_eq_u2 : orientDst G sG = u₂ := by
          rcases (projVert_eq_iff G e hnl _ _).mp hproj_eq with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · exfalso; apply hne_m; rw [← hpdst, h1]
          · exfalso; apply hne_m; rw [← hpdst, h1, ← projVert_src_eq_dst G e hnl]
        refine ⟨orientSrc G sG, v₂, hpsrc.trans hs, hv2,
          IsSignedWalk.cons rfl (hdst_eq_u2 ▸ hwalk2)⟩
  -- Rotate `c'` so that if `m` appears among its visited vertices, it is at index `0`!
  obtain ⟨c₁, hc1_notm, hc1_sum⟩ : ∃ c₁ : Circuit G',
      (∀ s ∈ c₁.edges.tail, orientSrc G' s ≠ m) ∧
      (∀ h, circuitSum G' c₁ h = circuitSum G' c' h) := by
    by_cases hm : m ∈ c'.edges.map (orientSrc G')
    · obtain ⟨k, hget⟩ := List.mem_iff_get.mp hm
      have hk' : k.val < c'.edges.length := by simpa using k.isLt
      obtain ⟨c₁, hc1_base, hc1_edges, hc1_sum⟩ := circuit_rotate c' k.val hk'
      refine ⟨c₁, ?_, hc1_sum⟩
      intro s hs
      have hnd := c₁.nodupVerts
      obtain ⟨s₀, t₀, hed⟩ := List.exists_cons_of_ne_nil c₁.nonempty
      rw [hed] at hnd hs
      simp only [List.tail_cons] at hs
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hs0_m : orientSrc G' s₀ = m := by
        have hbase : orientSrc G' s₀ = c₁.base := by
          have hcl := c₁.closed; rw [hed] at hcl; cases hcl with | cons h => exact h
        rw [hbase, hc1_base]
        simpa [List.get_eq_getElem] using hget
      intro hsm
      exact hnd.1 (hs0_m.symm ▸ hsm ▸ List.mem_map_of_mem hs)
    · refine ⟨c', fun s hs hsm => hm (List.mem_map_of_mem (List.mem_of_mem_tail hs) |> fun h => hsm ▸ h),
        fun _ => rfl⟩
  obtain ⟨u, v, hu, hv, hwalk⟩ := hlift_walk c₁.closed hc1_notm c₁.nonempty
  let liftedEdges : List (Fin G.E × Bool) := c₁.edges.map (fun s => (liftEdge G e s.1, s.2))
  have hnd_edges : (liftedEdges.map Prod.fst).Nodup := by
    have hmap : liftedEdges.map Prod.fst =
        (c₁.edges.map Prod.fst).map (fun f' : Fin G'.E => liftEdge G e f') := by
      dsimp only [liftedEdges]
      rw [List.map_map, List.map_map]
      rfl
    rw [hmap]
    exact c₁.nodupEdges.map (fun _ _ h => liftEdge_injective G e h)
  have hnd_verts : (liftedEdges.map (orientSrc G)).Nodup := by
    have hproj_map : (liftedEdges.map (orientSrc G)).map (projVert G e hnl) =
        c₁.edges.map (orientSrc G') := by
      dsimp only [liftedEdges]
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro s _
      rcases s with ⟨f', b⟩; cases b <;> rfl
    exact List.Nodup.of_map (projVert G e hnl) (hproj_map ▸ c₁.nodupVerts)
  have he_not_mem : e ∉ liftedEdges.map Prod.fst := by
    intro hmem
    dsimp only [liftedEdges] at hmem
    rw [List.map_map] at hmem
    rcases List.mem_map.mp hmem with ⟨s, _, hs⟩
    exact liftEdge_ne G e s.1 hs
  -- Helper: any vertex in `liftedEdges.tail.map (orientSrc G)` does NOT project to `m`, hence is neither `src e` nor `dst e`!
  have htail_ne_endpoints : ∀ x ∈ liftedEdges.tail.map (orientSrc G),
      x ≠ G.src e ∧ x ≠ G.dst e := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨sG, hsG, rfl⟩
    dsimp only [liftedEdges] at hsG
    rw [← List.map_tail] at hsG
    rcases List.mem_map.mp hsG with ⟨s, hs, rfl⟩
    have hne_m := hc1_notm s hs
    have hpsrc : projVert G e hnl (orientSrc G (liftEdge G e s.1, s.2)) = orientSrc G' s := by
      rcases s with ⟨f', b⟩; cases b <;> rfl
    constructor
    · intro h1; apply hne_m; rw [← hpsrc, h1]
    · intro h1; apply hne_m; rw [← hpsrc, h1, ← projVert_src_eq_dst G e hnl]
  have huv_proj : projVert G e hnl u = projVert G e hnl v := hu.trans hv.symm
  rcases (projVert_eq_iff G e hnl u v).mp huv_proj with huv | ⟨hu_src, hv_dst⟩ | ⟨hu_dst, hv_src⟩
  · -- Case 1: `u = v`, lifted walk is already closed!
    subst huv
    let c : Circuit G :=
      { base := u
        edges := liftedEdges
        nonempty := by simp [liftedEdges, c₁.nonempty]
        closed := hwalk
        nodupEdges := hnd_edges
        nodupVerts := hnd_verts }
    refine ⟨c, fun h => ?_⟩
    rw [← hc1_sum]
    unfold circuitSum
    rw [walkSum_contractParam hnl hwalk h]
    simp [c, liftedEdges]
    rfl
  · -- Case 2: `u = G.src e`, `v = G.dst e`, append `(e, false)`!
    subst hu_src; subst hv_dst
    have hclosed : IsSignedWalk G (G.src e) (G.src e) (liftedEdges ++ [(e, false)]) :=
      isSignedWalk_append hwalk (IsSignedWalk.cons rfl (IsSignedWalk.nil _))
    have hdst_not_mem : G.dst e ∉ liftedEdges.map (orientSrc G) := by
      have hne_l : liftedEdges ≠ [] := by simp [liftedEdges, c₁.nonempty]
      obtain ⟨s₀, t₀, hed⟩ := List.exists_cons_of_ne_nil hne_l
      have hs0 : orientSrc G s₀ = G.src e := by
        have hw : IsSignedWalk G (G.src e) (G.dst e) liftedEdges := hwalk
        rw [hed] at hw
        exact isSignedWalk_cons_src hw
      rw [hed]
      simp only [List.map_cons, List.mem_cons, not_or]
      refine ⟨Ne.symm (hs0 ▸ hnl), ?_⟩
      intro hmem
      have hmem_tail : G.dst e ∈ liftedEdges.tail.map (orientSrc G) := by
        rw [hed]; exact hmem
      exact (htail_ne_endpoints _ hmem_tail).2 rfl
    let c : Circuit G :=
      { base := G.src e
        edges := liftedEdges ++ [(e, false)]
        nonempty := by simp
        closed := hclosed
        nodupEdges := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hnd_edges, by simp, fun x hx y hy => ?_⟩
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
          subst hy; intro h; exact he_not_mem (h ▸ hx)
        nodupVerts := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hnd_verts, by simp, fun x hx y hy => ?_⟩
          simp only [List.map_cons, List.map_nil, List.mem_singleton, orientSrc,
            Bool.false_eq_true, ite_false] at hy
          subst hy; intro h; exact hdst_not_mem (h ▸ hx) }
    refine ⟨c, fun h => ?_⟩
    rw [← hc1_sum]
    unfold circuitSum
    rw [walkSum_contractParam hnl hwalk h]
    dsimp only [c]
    rw [walkSum_append, walkSum_cons, walkSum_nil]
    have hne : G.src e ≠ G.dst e := hnl
    simp only [hne, ite_false, ite_true, Bool.false_eq_true, add_zero, sub_zero, one_mul, liftedEdges]
    ring
  · -- Case 3: `u = G.dst e`, `v = G.src e`, append `(e, true)`!
    subst hu_dst; subst hv_src
    have hclosed : IsSignedWalk G (G.dst e) (G.dst e) (liftedEdges ++ [(e, true)]) :=
      isSignedWalk_append hwalk (IsSignedWalk.cons rfl (IsSignedWalk.nil _))
    have hsrc_not_mem : G.src e ∉ liftedEdges.map (orientSrc G) := by
      have hne_l : liftedEdges ≠ [] := by simp [liftedEdges, c₁.nonempty]
      obtain ⟨s₀, t₀, hed⟩ := List.exists_cons_of_ne_nil hne_l
      have hs0 : orientSrc G s₀ = G.dst e := by
        have hw : IsSignedWalk G (G.dst e) (G.src e) liftedEdges := hwalk
        rw [hed] at hw
        exact isSignedWalk_cons_src hw
      rw [hed]
      simp only [List.map_cons, List.mem_cons, not_or]
      refine ⟨hs0 ▸ hnl, ?_⟩
      intro hmem
      have hmem_tail : G.src e ∈ liftedEdges.tail.map (orientSrc G) := by
        rw [hed]; exact hmem
      exact (htail_ne_endpoints _ hmem_tail).1 rfl
    let c : Circuit G :=
      { base := G.dst e
        edges := liftedEdges ++ [(e, true)]
        nonempty := by simp
        closed := hclosed
        nodupEdges := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hnd_edges, by simp, fun x hx y hy => ?_⟩
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
          subst hy; intro h; exact he_not_mem (h ▸ hx)
        nodupVerts := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hnd_verts, by simp, fun x hx y hy => ?_⟩
          simp only [List.map_cons, List.map_nil, List.mem_singleton, orientSrc, ite_true] at hy
          subst hy; intro h; exact hsrc_not_mem (h ▸ hx) }
    refine ⟨c, fun h => ?_⟩
    rw [← hc1_sum]
    unfold circuitSum
    rw [walkSum_contractParam hnl hwalk h]
    dsimp only [c]
    rw [walkSum_append, walkSum_cons, walkSum_nil]
    have hne : G.src e ≠ G.dst e := hnl
    simp only [hne, ite_false, ite_true, add_zero, zero_sub, neg_mul, one_mul, sub_neg_eq_add, liftedEdges]
    rfl

/-- Contracting a generic sample preserves genericity. -/
theorem isGeneric_contract (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e)
    {g : Fin G.E → ℝ} (hg : IsGeneric G g) :
    IsGeneric (contract G e hnl) (contractParam G e hnl g) := by
  intro c'
  obtain ⟨c, hc⟩ := exists_lifted_circuit G e hnl c'
  rw [hc g]
  exact hg c

/-- Contraction maps the open chamber of `g` into the open chamber of `contractParam G e hnl g`. -/
theorem inChamber_contract (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e)
    {g h : Fin G.E → ℝ} (hh : InChamber G g h) :
    InChamber (contract G e hnl) (contractParam G e hnl g) (contractParam G e hnl h) := by
  intro c'
  obtain ⟨c, hc⟩ := exists_lifted_circuit G e hnl c'
  rw [hc g, hc h]
  exact hh c

/-! ### Part 4: Exact grid-slice bijection `(5)` and directional derivatives of `W_G` -/

private noncomputable def uncontractZ (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e)
    (k : ℤ) (z' : Fin (contract G e hnl).n → ℤ) : Fin G.n → ℤ :=
  fun v =>
    evalVert z' (projVert G e hnl (some v)) +
    (if some v = G.dst e then k else 0) -
    (if (none : Option (Fin G.n)) = G.dst e then k else 0)

private def contractZ (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e)
    (k : ℤ) (z : Fin G.n → ℤ) : Fin (contract G e hnl).n → ℤ :=
  fun i =>
    z (liftFree G e hnl i) -
    (if some (liftFree G e hnl i) = G.dst e then k else 0) +
    (if (none : Option (Fin G.n)) = G.dst e then k else 0)

private lemma evalVert_uncontractZ (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e)
    (k : ℤ) (z' : Fin (contract G e hnl).n → ℤ) (u : Option (Fin G.n)) :
    evalVert (uncontractZ G e hnl k z') u =
      evalVert z' (projVert G e hnl u) +
      (if u = G.dst e then k else 0) -
      (if (none : Option (Fin G.n)) = G.dst e then k else 0) := by
  cases u with
  | none => simp [evalVert, projVert_none]
  | some v => rfl

private lemma diffOpZ_uncontractZ_e (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e)
    (k : ℤ) (z' : Fin (contract G e hnl).n → ℤ) :
    diffOpZ G e (uncontractZ G e hnl k z') = k := by
  unfold diffOpZ
  rw [evalVert_uncontractZ, evalVert_uncontractZ, projVert_src_eq_dst G e hnl]
  have hne : G.src e ≠ G.dst e := hnl
  simp [hne]

private lemma diffOpZ_uncontractZ_lift (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e)
    (k : ℤ) (z' : Fin (contract G e hnl).n → ℤ) (f' : Fin (contract G e hnl).E) :
    diffOpZ G (liftEdge G e f') (uncontractZ G e hnl k z') =
      diffOpZ (contract G e hnl) f' z' +
      ((if G.dst (liftEdge G e f') = G.dst e then k else 0) -
       (if G.src (liftEdge G e f') = G.dst e then k else 0)) := by
  unfold diffOpZ
  rw [evalVert_uncontractZ, evalVert_uncontractZ]
  have hdst : projVert G e hnl (G.dst (liftEdge G e f')) = (contract G e hnl).dst f' := rfl
  have hsrc : projVert G e hnl (G.src (liftEdge G e f')) = (contract G e hnl).src f' := rfl
  rw [hdst, hsrc]
  omega

private lemma contractZ_uncontractZ (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e)
    (k : ℤ) (z' : Fin (contract G e hnl).n → ℤ) :
    contractZ G e hnl k (uncontractZ G e hnl k z') = z' := by
  funext i
  unfold contractZ uncontractZ
  have hp : projVert G e hnl (some (liftFree G e hnl i)) = some i :=
    projVert_liftVert G e hnl (some i)
  rw [hp]
  simp only [evalVert]
  omega

private lemma uncontractZ_contractZ (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e)
    (k : ℤ) (z : Fin G.n → ℤ) (hk : diffOpZ G e z = k) :
    uncontractZ G e hnl k (contractZ G e hnl k z) = z := by
  funext v
  unfold uncontractZ
  by_cases hv : v = elimVert G e hnl
  · subst hv
    rw [projVert_elimVert G e hnl]
    rcases elimVert_cases G e hnl with ⟨hdst, hmt⟩ | ⟨hdst, hsrc, hmt⟩
    · rw [hmt]
      cases hsrc : G.src e with
      | none =>
        rw [projVert_none]
        simp only [evalVert]
        unfold diffOpZ at hk
        rw [hdst, hsrc] at hk
        simp only [evalVert, sub_zero] at hk
        simp [hdst, hk]
      | some i =>
        have hi : i ≠ elimVert G e hnl := fun h => hnl (hsrc.trans (h ▸ hdst.symm))
        have hp : projVert G e hnl (some i) = some (projFree' G e hnl i hi) := by
          simp [projVert, hi]
        rw [hp]
        simp only [evalVert]
        unfold contractZ
        rw [liftFree_projFree']
        unfold diffOpZ at hk
        rw [hdst, hsrc] at hk
        simp only [evalVert] at hk
        have hne_i : (some i : Option (Fin G.n)) ≠ some (elimVert G e hnl) :=
          fun h => hi (Option.some.inj h)
        simp only [hdst, hne_i, ite_true, ite_false, reduceCtorEq]
        omega
    · rw [hmt, projVert_none]
      simp only [evalVert]
      unfold diffOpZ at hk
      rw [hdst, hsrc] at hk
      simp only [evalVert, zero_sub] at hk
      simp only [hdst, reduceCtorEq, ite_false, ite_true]
      omega
  · have hp : projVert G e hnl (some v) = some (projFree' G e hnl v hv) := by
      simp [projVert, hv]
    rw [hp]
    simp only [evalVert]
    unfold contractZ
    rw [liftFree_projFree']
    omega

/-- Exact grid-slice count identity `(5)` for a single nonloop edge `e` and positive increment `s > 0`. -/
lemma Q_N_sub_eq_sum_contract (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e)
    (N : ℕ) (hN : 1 ≤ N) (h : Fin G.E → ℝ) {s : ℝ} (hs : 0 < s) :
    Q_N G N (fun f => if f = e then h e + s else h f) - Q_N G N h =
      (1 / (N : ℝ)) * ∑ k ∈ Finset.Ioc ⌊(N : ℝ) * h e⌋ ⌊(N : ℝ) * (h e + s)⌋,
        Q_N (contract G e hnl) N (contractParam G e hnl (Function.update h e ((k : ℝ) / (N : ℝ)))) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let h' : Fin G.E → ℝ := fun f => if f = e then h e + s else h f
  have hsub : gridSet G N h ⊆ gridSet G N h' := by
    intro z hz
    rw [mem_gridSet] at hz ⊢
    intro f
    by_cases hfe : f = e
    · subst hfe; simp only [h', ite_true]; nlinarith [hz f]
    · simp only [h', hfe, ite_false]; exact hz f
  let Diff := gridSet G N h' \ gridSet G N h
  have hcard_diff : (gridSet G N h').card = (gridSet G N h).card + Diff.card := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    dsimp only [Diff]; omega
  have hmaps : ∀ z ∈ Diff, diffOpZ G e z ∈ Finset.Ioc ⌊(N : ℝ) * h e⌋ ⌊(N : ℝ) * (h e + s)⌋ := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨h1, h2⟩
    rw [mem_gridSet] at h1 h2
    push Not at h2
    rcases h2 with ⟨f, hf⟩
    have hfe : f = e := by
      by_contra hne
      have := h1 f; simp [h', hne] at this; linarith
    subst hfe
    have he1 := h1 f; simp only [h', ite_true] at he1
    exact Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr hf, Int.le_floor.mpr he1⟩
  have hfiber (k : ℤ) (hk : k ∈ Finset.Ioc ⌊(N : ℝ) * h e⌋ ⌊(N : ℝ) * (h e + s)⌋) :
      (Diff.filter (fun z => diffOpZ G e z = k)).card =
        (gridSet (contract G e hnl) N
          (contractParam G e hnl (Function.update h e ((k : ℝ) / (N : ℝ))))).card := by
    have hkl : (N : ℝ) * h e < (k : ℝ) := Int.floor_lt.mp (Finset.mem_Ioc.mp hk).1
    have hkr : (k : ℝ) ≤ (N : ℝ) * (h e + s) := Int.le_floor.mp (Finset.mem_Ioc.mp hk).2
    symm
    apply Finset.card_bij (fun z' _ => uncontractZ G e hnl k z')
    · intro z' hz'
      rw [mem_gridSet] at hz'
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, diffOpZ_uncontractZ_e G e hnl k z'⟩
      · rw [mem_gridSet]
        intro f
        by_cases hfe : f = e
        · subst hfe
          rw [diffOpZ_uncontractZ_e]; simpa [h'] using hkr
        · obtain ⟨f', rfl⟩ := exists_liftEdge_eq G e f hfe
          have h1 := hz' f'
          have h2 := diffOpZ_uncontractZ_lift G e hnl k z' f'
          have hne_f : liftEdge G e f' ≠ e := liftEdge_ne G e f'
          simp only [h', hne_f, ite_false]
          unfold contractParam at h1
          simp only [Function.update_self, Function.update_of_ne hne_f] at h1
          have hcast : (diffOpZ G (liftEdge G e f') (uncontractZ G e hnl k z') : ℝ) =
              (diffOpZ (contract G e hnl) f' z' : ℝ) +
              ((if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
               (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)) * (k : ℝ) := by
            rw [h2]; push_cast; split_ifs <;> ring
          have hrhs : (N : ℝ) * (h (liftEdge G e f') -
              ((if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
               (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)) * ((k : ℝ) / (N : ℝ))) =
              (N : ℝ) * h (liftEdge G e f') -
              ((if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
               (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)) * (k : ℝ) := by
            field_simp [hNpos.ne']
          rw [hrhs] at h1
          linarith
      · intro hmem
        rw [mem_gridSet] at hmem
        have := hmem e
        rw [diffOpZ_uncontractZ_e] at this
        linarith
    · intro z₁ _ z₂ _ heq
      have h1 := congrArg (contractZ G e hnl k) heq
      rwa [contractZ_uncontractZ, contractZ_uncontractZ] at h1
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hD, hkeq⟩
      have hz1 := (Finset.mem_sdiff.mp hD).1
      rw [mem_gridSet] at hz1
      refine ⟨contractZ G e hnl k z, ?_, uncontractZ_contractZ G e hnl k z hkeq⟩
      rw [mem_gridSet]
      intro f'
      have h1 := hz1 (liftEdge G e f')
      have hne_f : liftEdge G e f' ≠ e := liftEdge_ne G e f'
      simp only [h', hne_f, ite_false] at h1
      have h2 := diffOpZ_uncontractZ_lift G e hnl k (contractZ G e hnl k z) f'
      rw [uncontractZ_contractZ G e hnl k z hkeq] at h2
      unfold contractParam
      simp only [Function.update_self, Function.update_of_ne hne_f]
      have hcast : (diffOpZ G (liftEdge G e f') z : ℝ) =
          (diffOpZ (contract G e hnl) f' (contractZ G e hnl k z) : ℝ) +
          ((if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
           (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)) * (k : ℝ) := by
        rw [h2]; push_cast; split_ifs <;> ring
      have hrhs : (N : ℝ) * (h (liftEdge G e f') -
          ((if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
           (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)) * ((k : ℝ) / (N : ℝ))) =
          (N : ℝ) * h (liftEdge G e f') -
          ((if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
           (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)) * (k : ℝ) := by
        field_simp [hNpos.ne']
      rw [hrhs]
      linarith
  have hDiff_card : Diff.card =
      ∑ k ∈ Finset.Ioc ⌊(N : ℝ) * h e⌋ ⌊(N : ℝ) * (h e + s)⌋,
        (gridSet (contract G e hnl) N
          (contractParam G e hnl (Function.update h e ((k : ℝ) / (N : ℝ))))).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact Finset.sum_congr rfl hfiber
  have hpow : (N : ℝ) ^ G.n = (N : ℝ) * (N : ℝ) ^ (G.n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (pos_n_of_nonloop hnl)]
  unfold Q_N
  change ((gridSet G N h').card : ℝ) / (N : ℝ) ^ G.n - ((gridSet G N h).card : ℝ) / (N : ℝ) ^ G.n = _
  rw [← sub_div, hcard_diff, Nat.cast_add, add_sub_cancel_left, hDiff_card, Nat.cast_sum,
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  change ((gridSet (contract G e hnl) N _).card : ℝ) / (N : ℝ) ^ G.n =
    (1 / (N : ℝ)) * (((gridSet (contract G e hnl) N _).card : ℝ) / (N : ℝ) ^ (G.n - 1))
  rw [hpow]
  field_simp [hNpos.ne', (pow_pos hNpos (G.n - 1)).ne']

/-- Uniform Lipschitz bound for `W_{G/e} ∘ F_e` on a box inside a chamber. -/
private lemma abs_W_G_contract_sub_le (G : DiffGraph) (e : Fin G.E) (hnl : ¬ G.IsLoop e)
    {g h₁ h₂ : Fin G.E → ℝ} (hh₁ : InChamber G g h₁) (hh₂ : InChamber G g h₂)
    {B₀ d : ℝ} (hB₀ : 1 ≤ B₀) (hd : 0 ≤ d)
    (h1B : ∀ f, |h₁ f| ≤ B₀) (h2B : ∀ f, |h₂ f| ≤ B₀)
    (hdiff : ∀ f, |h₁ f - h₂ f| ≤ d) :
    |W_G (contract G e hnl) (contractParam G e hnl h₁) -
      W_G (contract G e hnl) (contractParam G e hnl h₂)| ≤
      (G.E : ℝ) * (2 * (G.n : ℝ) * (3 * B₀) + 5) ^ G.n * 4 * d := by
  let G' := contract G e hnl
  let B : ℝ := 3 * B₀
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith
  have hFh1 := inChamber_contract G e hnl hh₁
  have hFh2 := inChamber_contract G e hnl hh₂
  have hFbd (q : Fin G.E → ℝ) (hq : ∀ f, |q f| ≤ B₀) :
      ∀ f' : Fin G'.E, |contractParam G e hnl q f'| ≤ B := fun f' => by
    unfold contractParam
    have hcoeff : |(if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
        (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    have htri := abs_sub (q (liftEdge G e f'))
      (((if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
        (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)) * q e)
    have hmul : |((if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
        (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)) * q e| ≤ B₀ := by
      rw [abs_mul]; nlinarith [abs_nonneg (q e), hq e]
    have hf := hq (liftEdge G e f')
    dsimp only [B]; linarith
  have hlip := abs_W_sub_W_le G' hB1 (by positivity : 0 ≤ 2 * d)
    (hFbd h₂ h2B) (hFbd h₁ h1B)
    (fun f' => by
      unfold contractParam
      have heq : (h₁ (liftEdge G e f') -
          ((if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
           (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)) * h₁ e) -
          (h₂ (liftEdge G e f') -
          ((if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
           (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)) * h₂ e) =
          (h₁ (liftEdge G e f') - h₂ (liftEdge G e f')) -
          ((if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
           (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)) * (h₁ e - h₂ e) := by ring
      rw [heq]
      have hcoeff : |(if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
          (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      have htri := abs_sub (h₁ (liftEdge G e f') - h₂ (liftEdge G e f'))
        (((if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
          (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)) * (h₁ e - h₂ e))
      have hmul : |((if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
          (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)) * (h₁ e - h₂ e)| ≤ d := by
        rw [abs_mul]; nlinarith [abs_nonneg (h₁ e - h₂ e), hdiff e]
      linarith [hdiff (liftEdge G e f')])
    (fun f' hloop => loop_nonneg_iff_of_inChamber hFh2 hFh1 hloop)
  have hE_le : (G'.E : ℝ) ≤ (G.E : ℝ) := by exact_mod_cast Nat.sub_le G.E 1
  have hn_le : (G'.n : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast Nat.sub_le G.n 1
  have hbase_le : 2 * (G'.n : ℝ) * B + 5 ≤ 2 * (G.n : ℝ) * B + 5 := by nlinarith
  have hbase_ge1 : (1 : ℝ) ≤ 2 * (G.n : ℝ) * B + 5 := by nlinarith
  have hpow_le : (2 * (G'.n : ℝ) * B + 5) ^ (G'.n - 1) ≤ (2 * (G.n : ℝ) * B + 5) ^ G.n := by
    calc
      (2 * (G'.n : ℝ) * B + 5) ^ (G'.n - 1)
          ≤ (2 * (G.n : ℝ) * B + 5) ^ (G'.n - 1) := pow_le_pow_left₀ (by positivity) hbase_le _
      _ ≤ (2 * (G.n : ℝ) * B + 5) ^ G.n := pow_le_pow_right₀ hbase_ge1 (by dsimp only [G', contract]; omega)
  have h1 : (G'.E : ℝ) * (2 * (G'.n : ℝ) * B + 5) ^ (G'.n - 1) ≤
      (G.E : ℝ) * (2 * (G.n : ℝ) * B + 5) ^ G.n :=
    mul_le_mul hE_le hpow_le (by positivity) (by positivity)
  have hcomp : (G'.E : ℝ) * (2 * (G'.n : ℝ) * B + 5) ^ (G'.n - 1) * (2 * (2 * d)) ≤
      (G.E : ℝ) * (2 * (G.n : ℝ) * (3 * B₀) + 5) ^ G.n * 4 * d := by
    change _ ≤ (G.E : ℝ) * (2 * (G.n : ℝ) * B + 5) ^ G.n * 4 * d
    nlinarith
  exact hlip.trans hcomp

/-- Quadratic error bound for a single coordinate increment along a nonloop edge inside a chamber. -/
lemma W_G_coord_step_bound (G : DiffGraph) {g : Fin G.E → ℝ} (_hg : IsGeneric G g)
    {h₀ : Fin G.E → ℝ} (hh₀ : InChamber G g h₀) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ (h : Fin G.E → ℝ), (∀ f, |h f - h₀ f| < δ) →
      ∀ (e : Fin G.E) (t : ℝ), |t| < δ →
        |W_G G (fun f => if f = e then h e + t else h f) - W_G G h -
          t * (if hnl : ¬ G.IsLoop e then W_G (contract G e hnl) (contractParam G e hnl h) else 0)| ≤
          C * t ^ 2 := by
  classical
  obtain ⟨δ₀, hδ₀, hball⟩ := inChamber_ball hh₀
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := by positivity
  have hδ_def : δ = δ₀ / 2 := rfl
  let B₀ : ℝ := 1 + ∑ f : Fin G.E, (|h₀ f| + δ₀)
  have hB₀_def : B₀ = 1 + ∑ f : Fin G.E, (|h₀ f| + δ₀) := rfl
  let B : ℝ := 3 * B₀
  have hB₀1 : 1 ≤ B₀ := by
    have : 0 ≤ ∑ f : Fin G.E, (|h₀ f| + δ₀) := Finset.sum_nonneg (fun _ _ => by positivity)
    linarith [hB₀_def]
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith
  -- Lipschitz constant for every contracted graph `G/e` on parameters bounded by `B`
  let Lc : ℝ := (G.E : ℝ) * (2 * (G.n : ℝ) * B + 5) ^ G.n * 4
  have hLc_nn : 0 ≤ Lc := by positivity
  refine ⟨δ, hδ, 2 * Lc, by linarith, fun h hh e t ht => ?_⟩
  have h_inC : InChamber G g h := by
    have hdiff : ∀ f, |h f - h₀ f| < δ₀ := fun f => by linarith [hh f, hδ_def]
    simpa only [add_sub_cancel] using hball (fun f => h f - h₀ f) hdiff
  have h_end_inC : InChamber G g (fun f => if f = e then h e + t else h f) := by
    have hdiff : ∀ f, |(if f = e then h e + t else h f) - h₀ f| < δ₀ := by
      intro f
      by_cases hfe : f = e
      · subst hfe; simp only [ite_true]
        have htri : |h f + t - h₀ f| ≤ |h f - h₀ f| + |t| := by
          have := abs_add_le (h f - h₀ f) t; simpa [sub_add_eq_add_sub] using this
        linarith [hh f, ht, hδ_def]
      · simp only [hfe, ite_false]; linarith [hh f, hδ_def]
    simpa only [add_sub_cancel] using hball (fun f => (if f = e then h e + t else h f) - h₀ f) hdiff
  have h_bd : ∀ f, |h f| ≤ B₀ := fun f => by
    have h1 := Finset.single_le_sum (f := fun j => |h₀ j| + δ₀) (fun _ _ => by positivity) (Finset.mem_univ f)
    have htri : |h f| ≤ |h₀ f| + |h f - h₀ f| := by
      have := abs_add_le (h₀ f) (h f - h₀ f); simpa using this
    linarith [hh f, hδ_def, hB₀_def]
  by_cases hnl : ¬ G.IsLoop e
  · rw [dite_eq_left_of_eq_true (eq_true hnl)]
    -- Helper: for any `h₁` in the δ₀-ball and `s > 0` with `h₁ + s b_e` in the δ₀-ball, prove `≤ Lc * s^2`
    have hpos_step : ∀ (h₁ : Fin G.E → ℝ) (s : ℝ), 0 < s →
        InChamber G g h₁ → InChamber G g (fun f => if f = e then h₁ e + s else h₁ f) →
        (∀ f, |h₁ f| ≤ B₀) → (∀ f, |(if f = e then h₁ e + s else h₁ f)| ≤ B₀) →
        |W_G G (fun f => if f = e then h₁ e + s else h₁ f) - W_G G h₁ -
          s * W_G (contract G e hnl) (contractParam G e hnl h₁)| ≤ Lc * s ^ 2 := by
      intro h₁ s hs h1C h2C h1B h2B
      let G' := contract G e hnl
      have hF_bd (r : ℝ) (hr1 : h₁ e ≤ r) (hr2 : r ≤ h₁ e + s) :
          ∀ f' : Fin G'.E, |contractParam G e hnl (Function.update h₁ e r) f'| ≤ B := by
        intro f'
        unfold contractParam
        simp only [Function.update_self, Function.update_of_ne (liftEdge_ne G e f')]
        have hr_abs : |r| ≤ B₀ := by
          have ha := abs_le.mp (h1B e)
          have hb := abs_le.mp (by simpa using h2B e : |h₁ e + s| ≤ B₀)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have htri := abs_sub (h₁ (liftEdge G e f'))
          (((if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
            (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)) * r)
        have hcoeff : |(if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
            (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)| ≤ 1 := by
          split_ifs <;> norm_num
        have hmul : |((if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
            (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)) * r| ≤ B₀ := by
          rw [abs_mul]; nlinarith [abs_nonneg r]
        have hf := h1B (liftEdge G e f')
        dsimp only [B]; linarith
      have hF_lip (r : ℝ) (hr1 : h₁ e ≤ r) (hr2 : r ≤ h₁ e + s) :
          |W_G G' (contractParam G e hnl (Function.update h₁ e r)) - W_G G' (contractParam G e hnl h₁)| ≤
            Lc * s := by
        have hr_inC : InChamber G g (Function.update h₁ e r) := by
          let α : ℝ := (r - h₁ e) / s
          have hα0 : 0 ≤ α := div_nonneg (by linarith) hs.le
          have hα1 : 0 ≤ 1 - α := by
            have : α ≤ 1 := (div_le_one hs).mpr (by linarith); linarith
          have hcomb := inChamber_convex_comb h1C h2C hα1 hα0 (by linarith)
          have heq : (fun f => (1 - α) * h₁ f + α * (if f = e then h₁ e + s else h₁ f)) =
              Function.update h₁ e r := by
            funext f
            by_cases hfe : f = e
            · subst hfe; simp only [ite_true, Function.update_self, α]
              field_simp [hs.ne']; ring
            · simp only [hfe, ite_false, Function.update_of_ne hfe]; ring
          rwa [heq] at hcomb
        have hF1 := inChamber_contract G e hnl h1C
        have hFr := inChamber_contract G e hnl hr_inC
        have hlip := abs_W_sub_W_le G' hB1 hs.le
          (by simpa [Function.update_eq_self] using hF_bd (h₁ e) le_rfl (by linarith))
          (hF_bd r hr1 hr2)
          (fun f' => by
            unfold contractParam
            simp only [Function.update_self, Function.update_of_ne (liftEdge_ne G e f')]
            have heq : (h₁ (liftEdge G e f') - ((if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
                (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)) * r) -
                (h₁ (liftEdge G e f') - ((if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
                (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)) * h₁ e) =
                -((if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
                  (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)) * (r - h₁ e) := by ring
            rw [heq, abs_mul, abs_neg]
            have hcoeff : |(if G.dst (liftEdge G e f') = G.dst e then (1 : ℝ) else 0) -
                (if G.src (liftEdge G e f') = G.dst e then (1 : ℝ) else 0)| ≤ 1 := by
              split_ifs <;> norm_num
            have hrs : |r - h₁ e| ≤ s := by rw [abs_of_nonneg (by linarith)]; linarith
            nlinarith [abs_nonneg (r - h₁ e)])
          (fun f' hloop => loop_nonneg_iff_of_inChamber hF1 hFr hloop)
        -- Compare `(G'.E) * (2 * G'.n * B + 5)^(G'.n - 1) * (2 * s)` with `Lc * s`
        have hE_le : (G'.E : ℝ) ≤ (G.E : ℝ) := by exact_mod_cast Nat.sub_le G.E 1
        have hn_le : (G'.n : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast Nat.sub_le G.n 1
        have hbase_le : 2 * (G'.n : ℝ) * B + 5 ≤ 2 * (G.n : ℝ) * B + 5 := by nlinarith
        have hbase_ge1 : (1 : ℝ) ≤ 2 * (G.n : ℝ) * B + 5 := by nlinarith
        have hpow_le : (2 * (G'.n : ℝ) * B + 5) ^ (G'.n - 1) ≤ (2 * (G.n : ℝ) * B + 5) ^ G.n := by
          calc
            (2 * (G'.n : ℝ) * B + 5) ^ (G'.n - 1)
                ≤ (2 * (G.n : ℝ) * B + 5) ^ (G'.n - 1) := pow_le_pow_left₀ (by positivity) hbase_le _
            _ ≤ (2 * (G.n : ℝ) * B + 5) ^ G.n := pow_le_pow_right₀ hbase_ge1 (by dsimp only [G', contract]; omega)
        have hcomp : (G'.E : ℝ) * (2 * (G'.n : ℝ) * B + 5) ^ (G'.n - 1) * (2 * s) ≤ Lc * s := by
          dsimp only [Lc]
          have h1 : (G'.E : ℝ) * (2 * (G'.n : ℝ) * B + 5) ^ (G'.n - 1) ≤
              (G.E : ℝ) * (2 * (G.n : ℝ) * B + 5) ^ G.n :=
            mul_le_mul hE_le hpow_le (by positivity) (by positivity)
          nlinarith
        exact hlip.trans hcomp
      -- Pass to the limit `N → ∞` in `(5)`!
      let W₀ : ℝ := W_G G' (contractParam G e hnl h₁)
      have hN_bound (N : ℕ) (hN : 1 ≤ N) :
          |Q_N G N (fun f => if f = e then h₁ e + s else h₁ f) - Q_N G N h₁ -
            (((Finset.Ioc ⌊(N : ℝ) * h₁ e⌋ ⌊(N : ℝ) * (h₁ e + s)⌋).card : ℝ) / (N : ℝ)) * W₀| ≤
            (((Finset.Ioc ⌊(N : ℝ) * h₁ e⌋ ⌊(N : ℝ) * (h₁ e + s)⌋).card : ℝ) / (N : ℝ)) *
              (gridErrConst G' B / (N : ℝ) + Lc * s) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        rw [Q_N_sub_eq_sum_contract G e hnl N hN h₁ hs]
        have hrew : (1 / (N : ℝ)) * (∑ k ∈ Finset.Ioc ⌊(N : ℝ) * h₁ e⌋ ⌊(N : ℝ) * (h₁ e + s)⌋,
            Q_N G' N (contractParam G e hnl (Function.update h₁ e ((k : ℝ) / (N : ℝ))))) -
            (((Finset.Ioc ⌊(N : ℝ) * h₁ e⌋ ⌊(N : ℝ) * (h₁ e + s)⌋).card : ℝ) / (N : ℝ)) * W₀ =
            (1 / (N : ℝ)) * ∑ k ∈ Finset.Ioc ⌊(N : ℝ) * h₁ e⌋ ⌊(N : ℝ) * (h₁ e + s)⌋,
              (Q_N G' N (contractParam G e hnl (Function.update h₁ e ((k : ℝ) / (N : ℝ)))) - W₀) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
        rw [hrew, abs_mul, abs_of_pos (div_pos one_pos hNpos)]
        have hsum_le : |∑ k ∈ Finset.Ioc ⌊(N : ℝ) * h₁ e⌋ ⌊(N : ℝ) * (h₁ e + s)⌋,
            (Q_N G' N (contractParam G e hnl (Function.update h₁ e ((k : ℝ) / (N : ℝ)))) - W₀)| ≤
            ((Finset.Ioc ⌊(N : ℝ) * h₁ e⌋ ⌊(N : ℝ) * (h₁ e + s)⌋).card : ℝ) *
              (gridErrConst G' B / (N : ℝ) + Lc * s) := by
          calc
            _ ≤ ∑ k ∈ Finset.Ioc ⌊(N : ℝ) * h₁ e⌋ ⌊(N : ℝ) * (h₁ e + s)⌋,
                |Q_N G' N (contractParam G e hnl (Function.update h₁ e ((k : ℝ) / (N : ℝ)))) - W₀| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.Ioc ⌊(N : ℝ) * h₁ e⌋ ⌊(N : ℝ) * (h₁ e + s)⌋,
                (gridErrConst G' B / (N : ℝ) + Lc * s) := by
              refine Finset.sum_le_sum (fun k hk => ?_)
              have hr1 : h₁ e ≤ (k : ℝ) / (N : ℝ) :=
                (le_div_iff₀ hNpos).mpr (by linarith [Int.floor_lt.mp (Finset.mem_Ioc.mp hk).1])
              have hr2 : (k : ℝ) / (N : ℝ) ≤ h₁ e + s :=
                (div_le_iff₀ hNpos).mpr (by linarith [Int.le_floor.mp (Finset.mem_Ioc.mp hk).2])
              have hq := abs_Q_sub_W_le G' hN hB1 (hF_bd ((k : ℝ) / (N : ℝ)) hr1 hr2)
              have hl := hF_lip ((k : ℝ) / (N : ℝ)) hr1 hr2
              have htri := abs_add_le
                (Q_N G' N (contractParam G e hnl (Function.update h₁ e ((k : ℝ) / (N : ℝ)))) -
                  W_G G' (contractParam G e hnl (Function.update h₁ e ((k : ℝ) / (N : ℝ)))))
                (W_G G' (contractParam G e hnl (Function.update h₁ e ((k : ℝ) / (N : ℝ)))) - W₀)
              rw [sub_add_sub_cancel] at htri
              dsimp only [W₀] at htri ⊢
              linarith
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        calc
          1 / (N : ℝ) * _ ≤ 1 / (N : ℝ) * (((Finset.Ioc ⌊(N : ℝ) * h₁ e⌋ ⌊(N : ℝ) * (h₁ e + s)⌋).card : ℝ) *
              (gridErrConst G' B / (N : ℝ) + Lc * s)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = _ := by ring
      have hcard_tend : Tendsto
          (fun N : ℕ => ((Finset.Ioc ⌊(N : ℝ) * h₁ e⌋ ⌊(N : ℝ) * (h₁ e + s)⌋).card : ℝ) / (N : ℝ))
          atTop (nhds s) := by
        have hlo : ∀ᶠ N : ℕ in atTop, s - 1 / (N : ℝ) ≤
            ((Finset.Ioc ⌊(N : ℝ) * h₁ e⌋ ⌊(N : ℝ) * (h₁ e + s)⌋).card : ℝ) / (N : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
          have hle_fl : ⌊(N : ℝ) * h₁ e⌋ ≤ ⌊(N : ℝ) * (h₁ e + s)⌋ :=
            Int.floor_mono (by nlinarith)
          have hcard : ((Finset.Ioc ⌊(N : ℝ) * h₁ e⌋ ⌊(N : ℝ) * (h₁ e + s)⌋).card : ℝ) =
              (⌊(N : ℝ) * (h₁ e + s)⌋ : ℝ) - (⌊(N : ℝ) * h₁ e⌋ : ℝ) := by
            rw [Int.card_Ioc]
            have : ((⌊(N : ℝ) * (h₁ e + s)⌋ - ⌊(N : ℝ) * h₁ e⌋).toNat : ℤ) =
                ⌊(N : ℝ) * (h₁ e + s)⌋ - ⌊(N : ℝ) * h₁ e⌋ := Int.toNat_of_nonneg (by omega)
            exact_mod_cast this
          rw [hcard, le_div_iff₀ hNpos]
          have h1 : (N : ℝ) * (h₁ e + s) - 1 < (⌊(N : ℝ) * (h₁ e + s)⌋ : ℝ) := by
            linarith [Int.lt_floor_add_one ((N : ℝ) * (h₁ e + s))]
          have h2 : (⌊(N : ℝ) * h₁ e⌋ : ℝ) ≤ (N : ℝ) * h₁ e := Int.floor_le _
          have heq : (s - 1 / (N : ℝ)) * (N : ℝ) = (N : ℝ) * s - 1 := by field_simp [hNpos.ne']
          linarith
        have hhi : ∀ᶠ N : ℕ in atTop,
            ((Finset.Ioc ⌊(N : ℝ) * h₁ e⌋ ⌊(N : ℝ) * (h₁ e + s)⌋).card : ℝ) / (N : ℝ) ≤
              s + 1 / (N : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
          have hle_fl : ⌊(N : ℝ) * h₁ e⌋ ≤ ⌊(N : ℝ) * (h₁ e + s)⌋ :=
            Int.floor_mono (by nlinarith)
          have hcard : ((Finset.Ioc ⌊(N : ℝ) * h₁ e⌋ ⌊(N : ℝ) * (h₁ e + s)⌋).card : ℝ) =
              (⌊(N : ℝ) * (h₁ e + s)⌋ : ℝ) - (⌊(N : ℝ) * h₁ e⌋ : ℝ) := by
            rw [Int.card_Ioc]
            have : ((⌊(N : ℝ) * (h₁ e + s)⌋ - ⌊(N : ℝ) * h₁ e⌋).toNat : ℤ) =
                ⌊(N : ℝ) * (h₁ e + s)⌋ - ⌊(N : ℝ) * h₁ e⌋ := Int.toNat_of_nonneg (by omega)
            exact_mod_cast this
          rw [hcard, div_le_iff₀ hNpos]
          have h1 : (⌊(N : ℝ) * (h₁ e + s)⌋ : ℝ) ≤ (N : ℝ) * (h₁ e + s) := Int.floor_le _
          have h2 : (N : ℝ) * h₁ e - 1 < (⌊(N : ℝ) * h₁ e⌋ : ℝ) := by
            linarith [Int.lt_floor_add_one ((N : ℝ) * h₁ e)]
          have heq : (s + 1 / (N : ℝ)) * (N : ℝ) = (N : ℝ) * s + 1 := by field_simp [hNpos.ne']
          linarith
        have ht1 : Tendsto (fun N : ℕ => s - 1 / (N : ℝ)) atTop (nhds s) := by
          simpa only [sub_zero] using (tendsto_const_nhds (x := s)).sub
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        have ht2 : Tendsto (fun N : ℕ => s + 1 / (N : ℝ)) atTop (nhds s) := by
          simpa only [add_zero] using (tendsto_const_nhds (x := s)).add
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht1 ht2 hlo hhi
      have hlhs_tend : Tendsto (fun N : ℕ =>
          |Q_N G N (fun f => if f = e then h₁ e + s else h₁ f) - Q_N G N h₁ -
            (((Finset.Ioc ⌊(N : ℝ) * h₁ e⌋ ⌊(N : ℝ) * (h₁ e + s)⌋).card : ℝ) / (N : ℝ)) * W₀|)
          atTop (nhds |W_G G (fun f => if f = e then h₁ e + s else h₁ f) - W_G G h₁ - s * W₀|) :=
        (((tendsto_Q_N_W_G G _).sub (tendsto_Q_N_W_G G h₁)).sub (hcard_tend.mul_const W₀)).abs
      have hrhs_tend : Tendsto (fun N : ℕ =>
          (((Finset.Ioc ⌊(N : ℝ) * h₁ e⌋ ⌊(N : ℝ) * (h₁ e + s)⌋).card : ℝ) / (N : ℝ)) *
            (gridErrConst G' B / (N : ℝ) + Lc * s))
          atTop (nhds (s * (0 + Lc * s))) :=
        hcard_tend.mul ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds)
      have hlim := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
        (by filter_upwards [eventually_ge_atTop 1] with N hN; exact hN_bound N hN)
      have hrhs_eq : s * (0 + Lc * s) = Lc * s ^ 2 := by ring
      rw [hrhs_eq] at hlim
      exact hlim
    have h_end_bd : ∀ f, |(if f = e then h e + t else h f)| ≤ B₀ := fun f => by
      by_cases hfe : f = e
      · subst hfe; simp only [ite_true]
        have h1 := Finset.single_le_sum (f := fun j => |h₀ j| + δ₀) (fun _ _ => by positivity) (Finset.mem_univ f)
        have htri : |h f + t| ≤ |h₀ f| + |h f - h₀ f| + |t| := by
          have h2 := abs_add_le (h₀ f) ((h f - h₀ f) + t)
          have h3 := abs_add_le (h f - h₀ f) t
          have heq : h₀ f + ((h f - h₀ f) + t) = h f + t := by ring
          rw [heq] at h2; linarith
        linarith [hh f, ht, hδ_def, hB₀_def]
      · simp only [hfe, ite_false]; exact h_bd f
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · -- Negative `t < 0`: apply `hpos_step` at `h₁ = h + t b_e` with `s = -t > 0`
      let h₁ : Fin G.E → ℝ := fun f => if f = e then h e + t else h f
      have h1_plus : (fun f => if f = e then h₁ e + (-t) else h₁ f) = h := by
        funext f; dsimp only [h₁]
        by_cases hfe : f = e
        · subst hfe; simp
        · simp [hfe]
      have h1_plus_bd : ∀ f, |(if f = e then h₁ e + (-t) else h₁ f)| ≤ B₀ := fun f => by
        have hf_eq : (if f = e then h₁ e + (-t) else h₁ f) = h f := congrFun h1_plus f
        rw [hf_eq]; exact h_bd f
      have hstep := hpos_step h₁ (-t) (by linarith) h_end_inC (h1_plus ▸ h_inC) h_end_bd h1_plus_bd
      rw [h1_plus] at hstep
      -- Compare `W_G G' (F h₁)` and `W_G G' (F h)` via Lipschitz bound `≤ Lc * (-t)`!
      let G' := contract G e hnl
      have hF_diff : |W_G G' (contractParam G e hnl h₁) - W_G G' (contractParam G e hnl h)| ≤ Lc * (-t) := by
        refine abs_W_G_contract_sub_le G e hnl h_end_inC h_inC hB₀1 (by linarith) h_end_bd h_bd (fun f => ?_)
        by_cases hfe : f = e
        · subst hfe; simp only [ite_true, add_sub_cancel_left, abs_of_neg hlt, le_refl]
        · simp only [hfe, ite_false, sub_self, abs_zero]; linarith
      have hdecomp : W_G G h₁ - W_G G h - t * W_G G' (contractParam G e hnl h) =
          -(W_G G h - W_G G h₁ - (-t) * W_G G' (contractParam G e hnl h₁)) +
          t * (W_G G' (contractParam G e hnl h₁) - W_G G' (contractParam G e hnl h)) := by ring
      change |W_G G h₁ - W_G G h - t * W_G G' (contractParam G e hnl h)| ≤ _
      rw [hdecomp]
      have htri := abs_add_le (-(W_G G h - W_G G h₁ - (-t) * W_G G' (contractParam G e hnl h₁)))
        (t * (W_G G' (contractParam G e hnl h₁) - W_G G' (contractParam G e hnl h)))
      rw [abs_neg, abs_mul, abs_of_neg hlt] at htri
      have hmul : (-t) * |W_G G' (contractParam G e hnl h₁) - W_G G' (contractParam G e hnl h)| ≤
          Lc * t ^ 2 := by nlinarith
      have hsq : (-t) ^ 2 = t ^ 2 := by ring
      rw [hsq] at hstep
      linarith
    · -- `t = 0`: trivial!
      have heq : (fun f => if f = e then h e + 0 else h f) = h := by
        funext f
        by_cases hfe : f = e
        · subst hfe; simp
        · simp [hfe]
      rw [heq]; simp
    · -- `t > 0`: direct from `hpos_step`!
      have h1 := hpos_step h t hgt h_inC h_end_inC h_bd h_end_bd
      nlinarith [sq_nonneg t]
  · -- Loop edge `e`: `W_G` is locally constant in coordinate `e`!
    rw [dite_eq_right_of_eq_false (eq_false hnl), mul_zero, sub_zero]
    push Not at hnl
    have hsign := loop_sign_eq_of_inChamber h_inC hnl
    have hsign2 := loop_sign_eq_of_inChamber h_end_inC hnl
    have hW_eq : W_G G (fun f => if f = e then h e + t else h f) = W_G G h := by
      by_cases hpos : 0 < h e
      · have hgpos : 0 < g e := pos_of_mul_pos_left hsign hpos.le
        have hpos2 : 0 < h e + t := pos_of_mul_pos_right (by simpa using hsign2) hgpos.le
        have hQeq (N : ℕ) : Q_N G N (fun f => if f = e then h e + t else h f) = Q_N G N h := by
          unfold Q_N; congr 3
          ext z; simp only [mem_gridSet]
          constructor <;> intro hz f
          · by_cases hfe : f = e
            · subst hfe; rw [diffOpZ_of_isLoop G hnl z, Int.cast_zero]; positivity
            · simpa [hfe] using hz f
          · by_cases hfe : f = e
            · subst hfe; rw [diffOpZ_of_isLoop G hnl z, Int.cast_zero]; simp only [ite_true]; positivity
            · simp only [hfe, ite_false]; exact hz f
        exact tendsto_nhds_unique (tendsto_Q_N_W_G G _)
          ((tendsto_Q_N_W_G G h).congr (fun N => (hQeq N).symm))
      · have hne0 : h e ≠ 0 := fun e0 => by rw [e0, mul_zero] at hsign; exact lt_irrefl 0 hsign
        have hneg : h e < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne0
        have hgneg : g e < 0 := by nlinarith
        have hneg2 : h e + t < 0 := by
          have : 0 < g e * (h e + t) := by simpa using hsign2
          nlinarith
        rw [W_G_eq_zero_of_neg_loop G hnl hneg,
          W_G_eq_zero_of_neg_loop G hnl (by simpa using hneg2)]
    rw [hW_eq, sub_self, abs_zero]
    positivity

private def dirPrefix {E : ℕ} (h v : Fin E → ℝ) (k : ℕ) (t : ℝ) (f : Fin E) : ℝ :=
  h f + if f.val < k then t * v f else 0

private lemma W_G_dir_quad_bound (G : DiffGraph) {g h : Fin G.E → ℝ}
    (hh : InChamber G g h) (v : Fin G.E → ℝ) :
    ∃ ε > 0, ∃ M ≥ 0, ∀ t : ℝ, |t| < ε →
      |W_G G (fun f => h f + t * v f) - W_G G h -
        t * (∑ e : Fin G.E,
          if hnl : ¬ G.IsLoop e then v e * W_G (contract G e hnl) (contractParam G e hnl h) else 0)| ≤
        M * t ^ 2 := by
  classical
  have hg : IsGeneric G g := by
    intro c hc; have := hh c; rw [hc, zero_mul] at this; exact lt_irrefl 0 this
  obtain ⟨δ₁, hδ₁, hball⟩ := inChamber_ball hh
  obtain ⟨δ₂, hδ₂, C, hC, hstep⟩ := W_G_coord_step_bound G hg hh
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let Vmax : ℝ := 1 + ∑ f : Fin G.E, |v f|
  have hVmax_def : Vmax = 1 + ∑ f : Fin G.E, |v f| := rfl
  have hVmax : 1 ≤ Vmax := by
    have : 0 ≤ ∑ f : Fin G.E, |v f| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith [hVmax_def]
  have hv_le (f : Fin G.E) : |v f| ≤ Vmax := by
    have h1 := Finset.single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ f)
    linarith [hVmax_def]
  let B₀ : ℝ := 1 + ∑ f : Fin G.E, (|h f| + δ)
  have hB₀_def : B₀ = 1 + ∑ f : Fin G.E, (|h f| + δ) := rfl
  have hB₀1 : 1 ≤ B₀ := by
    have : 0 ≤ ∑ f : Fin G.E, (|h f| + δ) := Finset.sum_nonneg (fun _ _ => by positivity)
    linarith [hB₀_def]
  let Lc : ℝ := (G.E : ℝ) * (2 * (G.n : ℝ) * (3 * B₀) + 5) ^ G.n * 4
  have hLc_nn : 0 ≤ Lc := by positivity
  let ε : ℝ := δ / (2 * Vmax)
  have hε : 0 < ε := by positivity
  have hεV : ε * Vmax = δ / 2 := by dsimp only [ε]; field_simp [(by linarith : Vmax ≠ 0)]
  have hPref_near (k : ℕ) (t : ℝ) (ht : |t| < ε) (f : Fin G.E) : |dirPrefix h v k t f - h f| < δ := by
    unfold dirPrefix
    rw [add_sub_cancel_left]
    split_ifs
    · rw [abs_mul]
      have h1 : |t| * |v f| < ε * Vmax :=
        (mul_le_mul_of_nonneg_left (hv_le f) (abs_nonneg t)).trans_lt
          (mul_lt_mul_of_pos_right ht (by linarith))
      linarith [hεV]
    · rwa [abs_zero]
  have hPref_diff_le (k : ℕ) (t : ℝ) (f : Fin G.E) : |dirPrefix h v k t f - h f| ≤ |t| * Vmax := by
    unfold dirPrefix
    rw [add_sub_cancel_left]
    split_ifs
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_le f) (abs_nonneg t)
    · rw [abs_zero]; positivity
  refine ⟨ε, hε, (G.E : ℝ) * (C * Vmax ^ 2 + Lc * Vmax ^ 2), by positivity, fun t ht => ?_⟩
  have htel : W_G G (dirPrefix h v G.E t) - W_G G (dirPrefix h v 0 t) =
      ∑ k ∈ Finset.range G.E, (W_G G (dirPrefix h v (k + 1) t) - W_G G (dirPrefix h v k t)) := by
    have hgen : ∀ m : ℕ, W_G G (dirPrefix h v m t) - W_G G (dirPrefix h v 0 t) =
        ∑ k ∈ Finset.range m, (W_G G (dirPrefix h v (k + 1) t) - W_G G (dirPrefix h v k t)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
    exact hgen G.E
  have hPref0 : dirPrefix h v 0 t = h := by funext f; simp [dirPrefix]
  have hPrefE : dirPrefix h v G.E t = fun f => h f + t * v f := by
    funext f; simp [dirPrefix, f.isLt]
  rw [hPref0, hPrefE] at htel
  rw [htel, Finset.mul_sum]
  let termD (k : ℕ) : ℝ :=
    if hk : k < G.E then
      t * (if hnl : ¬ G.IsLoop ⟨k, hk⟩ then
        v ⟨k, hk⟩ * W_G (contract G ⟨k, hk⟩ hnl) (contractParam G ⟨k, hk⟩ hnl h) else 0)
    else 0
  have hsum_fin : (∑ e : Fin G.E, t * (if hnl : ¬ G.IsLoop e then
        v e * W_G (contract G e hnl) (contractParam G e hnl h) else 0)) =
      ∑ k ∈ Finset.range G.E, termD k := by
    symm
    rw [← Fin.sum_univ_eq_sum_range termD]
    refine Finset.sum_congr rfl (fun e _ => by simp [termD, e.isLt])
  rw [hsum_fin, ← Finset.sum_sub_distrib]
  have hterm_le : ∀ k ∈ Finset.range G.E,
      |(W_G G (dirPrefix h v (k + 1) t) - W_G G (dirPrefix h v k t)) - termD k| ≤
        (C * Vmax ^ 2 + Lc * Vmax ^ 2) * t ^ 2 := by
    intro k hk
    have hklt : k < G.E := Finset.mem_range.mp hk
    let e : Fin G.E := ⟨k, hklt⟩
    have hD_eq : termD k = t * (if hnl : ¬ G.IsLoop e then
        v e * W_G (contract G e hnl) (contractParam G e hnl h) else 0) := by
      simp [termD, hklt, e]
    rw [hD_eq]
    have hstep_eq : dirPrefix h v (k + 1) t =
        fun f => if f = e then dirPrefix h v k t e + t * v e else dirPrefix h v k t f := by
      funext f
      unfold dirPrefix
      by_cases hfe : f = e
      · subst hfe; simp [e]
      · have hne : f.val ≠ k := fun h => hfe (Fin.ext h)
        have hiff : f.val < k + 1 ↔ f.val < k := by omega
        simp [hfe, hiff]
    rw [hstep_eq]
    have htv : |t * v e| < δ := by
      rw [abs_mul]
      have h1 : |t| * |v e| < ε * Vmax :=
        (mul_le_mul_of_nonneg_left (hv_le e) (abs_nonneg t)).trans_lt
          (mul_lt_mul_of_pos_right ht (by linarith))
      linarith [hεV]
    have hst := hstep (dirPrefix h v k t)
      (fun f => lt_of_lt_of_le (hPref_near k t ht f) (min_le_right _ _))
      e (t * v e) (lt_of_lt_of_le htv (min_le_right _ _))
    have h1 : C * (t * v e) ^ 2 ≤ C * Vmax ^ 2 * t ^ 2 := by
      have hsq : (v e) ^ 2 ≤ Vmax ^ 2 := by
        rw [← sq_abs (v e)]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_le e) 2
      have heq : C * (t * v e) ^ 2 = C * (v e) ^ 2 * t ^ 2 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC) (sq_nonneg t)
    by_cases hnl : ¬ G.IsLoop e
    · rw [dite_eq_left_of_eq_true (eq_true hnl)] at hst
      rw [dite_eq_left_of_eq_true (eq_true hnl)]
      let G' := contract G e hnl
      have hC_pref : InChamber G g (dirPrefix h v k t) := by
        have h1' := hball (fun f => dirPrefix h v k t f - h f)
          (fun f => lt_of_lt_of_le (hPref_near k t ht f) (min_le_left _ _))
        simpa only [add_sub_cancel] using h1'
      have hbd_h : ∀ f, |h f| ≤ B₀ := fun f => by
        have h1' := Finset.single_le_sum (f := fun j => |h j| + δ) (fun _ _ => by positivity) (Finset.mem_univ f)
        linarith [hB₀_def]
      have hbd_p : ∀ f, |dirPrefix h v k t f| ≤ B₀ := fun f => by
        have h1' := Finset.single_le_sum (f := fun j => |h j| + δ) (fun _ _ => by positivity) (Finset.mem_univ f)
        have htri : |dirPrefix h v k t f| ≤ |h f| + |dirPrefix h v k t f - h f| := by
          have := abs_add_le (h f) (dirPrefix h v k t f - h f); simpa using this
        linarith [hPref_near k t ht f, hB₀_def]
      have hW_diff : |W_G G' (contractParam G e hnl (dirPrefix h v k t)) -
          W_G G' (contractParam G e hnl h)| ≤ Lc * (|t| * Vmax) :=
        abs_W_G_contract_sub_le G e hnl hC_pref hh hB₀1 (by positivity) hbd_p hbd_h (hPref_diff_le k t)
      have htri : |W_G G (fun f => if f = e then dirPrefix h v k t e + t * v e else dirPrefix h v k t f) -
          W_G G (dirPrefix h v k t) - t * (v e * W_G G' (contractParam G e hnl h))| ≤
          |W_G G (fun f => if f = e then dirPrefix h v k t e + t * v e else dirPrefix h v k t f) -
            W_G G (dirPrefix h v k t) - t * v e * W_G G' (contractParam G e hnl (dirPrefix h v k t))| +
          |t * v e| * |W_G G' (contractParam G e hnl (dirPrefix h v k t)) -
            W_G G' (contractParam G e hnl h)| := by
        have heq : W_G G (fun f => if f = e then dirPrefix h v k t e + t * v e else dirPrefix h v k t f) -
            W_G G (dirPrefix h v k t) - t * (v e * W_G G' (contractParam G e hnl h)) =
            (W_G G (fun f => if f = e then dirPrefix h v k t e + t * v e else dirPrefix h v k t f) -
              W_G G (dirPrefix h v k t) - t * v e * W_G G' (contractParam G e hnl (dirPrefix h v k t))) +
            (t * v e) * (W_G G' (contractParam G e hnl (dirPrefix h v k t)) -
              W_G G' (contractParam G e hnl h)) := by ring
        rw [heq]
        have := abs_add_le
          (W_G G (fun f => if f = e then dirPrefix h v k t e + t * v e else dirPrefix h v k t f) -
            W_G G (dirPrefix h v k t) - t * v e * W_G G' (contractParam G e hnl (dirPrefix h v k t)))
          ((t * v e) * (W_G G' (contractParam G e hnl (dirPrefix h v k t)) -
            W_G G' (contractParam G e hnl h)))
        rwa [abs_mul] at this
      have h2 : |t * v e| * (Lc * (|t| * Vmax)) ≤ Lc * Vmax ^ 2 * t ^ 2 := by
        have hve : |t * v e| ≤ |t| * Vmax := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_le e) (abs_nonneg t)
        have heq : (|t| * Vmax) * (Lc * (|t| * Vmax)) = Lc * Vmax ^ 2 * t ^ 2 := by
          have hsq : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
          calc
            (|t| * Vmax) * (Lc * (|t| * Vmax)) = Lc * Vmax ^ 2 * (|t| * |t|) := by ring
            _ = Lc * Vmax ^ 2 * t ^ 2 := by rw [hsq]
        rw [← heq]
        exact mul_le_mul_of_nonneg_right hve (by positivity)
      have h3 : |t * v e| * |W_G G' (contractParam G e hnl (dirPrefix h v k t)) -
          W_G G' (contractParam G e hnl h)| ≤ |t * v e| * (Lc * (|t| * Vmax)) :=
        mul_le_mul_of_nonneg_left hW_diff (abs_nonneg _)
      linarith [htri, hst, h1, h2, h3]
    · rw [dite_eq_right_of_eq_false (eq_false hnl)] at hst
      rw [dite_eq_right_of_eq_false (eq_false hnl)]
      simp only [mul_zero, sub_zero] at hst ⊢
      have h2 : 0 ≤ Lc * Vmax ^ 2 * t ^ 2 :=
        mul_nonneg (mul_nonneg hLc_nn (sq_nonneg Vmax)) (sq_nonneg t)
      linarith [hst, h1, h2]
  have habs := Finset.abs_sum_le_sum_abs
    (fun k => (W_G G (dirPrefix h v (k + 1) t) - W_G G (dirPrefix h v k t)) - termD k)
    (Finset.range G.E)
  have hsum_le := Finset.sum_le_sum hterm_le
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
  have hmul_eq : (G.E : ℝ) * ((C * Vmax ^ 2 + Lc * Vmax ^ 2) * t ^ 2) =
      (G.E : ℝ) * (C * Vmax ^ 2 + Lc * Vmax ^ 2) * t ^ 2 := by ring
  linarith [habs, hsum_le, hmul_eq]

/-- **Directional derivative of `W_G` inside a chamber**:
for every `h ∈ InChamber G g` and every direction `v : Fin G.E → ℝ`,
`d/dt|_{t=0} W_G(h + t • v) = ∑_{e nonloop} v e * W_{G/e}(F_e h)`. -/
theorem hasDerivAt_W_G_dir (G : DiffGraph) {g h : Fin G.E → ℝ}
    (hh : InChamber G g h) (v : Fin G.E → ℝ) :
    HasDerivAt (fun t : ℝ => W_G G (fun f => h f + t * v f))
      (∑ e : Fin G.E,
        if hnl : ¬ G.IsLoop e then v e * W_G (contract G e hnl) (contractParam G e hnl h) else 0) 0 := by
  classical
  obtain ⟨ε, hε, M, hM_nn, hquad⟩ := W_G_dir_quad_bound G hh v
  rw [hasDerivAt_iff_tendsto_slope]
  rw [Metric.tendsto_nhds]
  intro η hη
  let ρ : ℝ := min ε (η / (M + 1))
  have hρ : 0 < ρ := lt_min hε (div_pos hη (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨ρ, hρ, fun t ht hne => ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hne
  rw [Real.dist_eq, sub_zero] at ht
  have ht_eps : |t| < ε := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_eta : |t| < η / (M + 1) := lt_of_lt_of_le ht (min_le_right _ _)
  have hq := hquad t ht_eps
  rw [Real.dist_eq]
  have hsimp : (fun f => h f + (0 : ℝ) * v f) = h := by funext f; simp
  simp only [slope_def_field, sub_zero, hsimp]
  set D : ℝ := ∑ e : Fin G.E,
    (if hnl : ¬ G.IsLoop e then v e * W_G (contract G e hnl) (contractParam G e hnl h) else 0)
  have heq : (W_G G (fun f => h f + t * v f) - W_G G h) / t - D =
      (W_G G (fun f => h f + t * v f) - W_G G h - t * D) / t := by
    field_simp [hne]
  rw [heq, abs_div]
  have htpos : 0 < |t| := abs_pos.mpr hne
  calc
    |W_G G (fun f => h f + t * v f) - W_G G h - t * D| / |t|
        ≤ (M * t ^ 2) / |t| := div_le_div_of_nonneg_right hq htpos.le
    _ = M * |t| := by rw [← sq_abs t]; field_simp [htpos.ne']
    _ < (M + 1) * (η / (M + 1)) := by nlinarith
    _ = η := by field_simp [(by linarith : M + 1 ≠ 0)]

end DiffGraphChambers

end PosetBalance
