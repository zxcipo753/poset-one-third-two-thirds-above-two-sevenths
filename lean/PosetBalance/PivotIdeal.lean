module
public import PosetBalance.PosetBasics
public import PosetBalance.FKG
public import PosetBalance.NumericCert

@[expose] public section

namespace PosetBalance

open Finset
open scoped BigOperators

variable {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]

def BeforeFeasible (y : P) (I : Finset P) : Prop :=
  IsIdeal I ∧ (∀ t, t < y → t ∈ I) ∧ ∀ t ∈ I, ¬ y ≤ t

noncomputable def feasibleBefore (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    (y : P) : Finset (Finset P) := by
  classical
  exact univ.filter (BeforeFeasible y)

@[simp] theorem mem_feasibleBefore {y : P} {I : Finset P} :
    I ∈ feasibleBefore P y ↔ BeforeFeasible y I := by classical simp [feasibleBefore]

omit [Fintype P] in
theorem IsIdeal.union {I J : Finset P} (h : IsIdeal I) (g : IsIdeal J) : IsIdeal (I ∪ J) := by
  intro _ _ hy hxy
  rcases mem_union.mp hy with hi | hj
  · exact mem_union_left _ (h hi hxy)
  · exact mem_union_right _ (g hj hxy)

omit [Fintype P] in
theorem IsIdeal.inter {I J : Finset P} (h : IsIdeal I) (g : IsIdeal J) : IsIdeal (I ∩ J) := by
  intro _ _ hy hxy
  exact mem_inter.mpr ⟨h (mem_inter.mp hy).1 hxy, g (mem_inter.mp hy).2 hxy⟩

theorem feasibleBefore_closed (y : P) (I : Finset P) (hi : I ∈ feasibleBefore P y)
    (J : Finset P) (hj : J ∈ feasibleBefore P y) :
    I ∪ J ∈ feasibleBefore P y ∧ I ∩ J ∈ feasibleBefore P y := by
  obtain ⟨i₁,i₂,i₃⟩ := mem_feasibleBefore.mp hi
  obtain ⟨j₁,j₂,j₃⟩ := mem_feasibleBefore.mp hj
  simp only [mem_feasibleBefore]
  exact ⟨⟨i₁.union j₁, fun t h => mem_union_left _ (i₂ t h), fun t ht =>
    (mem_union.mp ht).elim (i₃ t) (j₃ t)⟩,
    ⟨i₁.inter j₁, fun t h => mem_inter.mpr ⟨i₂ t h,j₂ t h⟩, fun t ht => i₃ t (mem_inter.mp ht).1⟩⟩

def prefixBefore (L : LinearExt P) (y : P) : Finset P := univ.filter (fun t => rankOf L t < rankOf L y)

@[simp] theorem mem_prefixBefore (L : LinearExt P) (y t : P) :
    t ∈ prefixBefore L y ↔ rankOf L t < rankOf L y := by simp [prefixBefore]

theorem prefix_feasible (L : LinearExt P) (y : P) : prefixBefore L y ∈ feasibleBefore P y := by
  apply mem_feasibleBefore.mpr
  exact ⟨fun _ _ ht h => (mem_prefixBefore ..).2 (lt_of_le_of_lt
    (show rankOf L _ ≤ rankOf L _ from L.mono _ _ h) ((mem_prefixBefore ..).1 ht)),
    fun _ h => (mem_prefixBefore ..).2 (rankOf_strictMono L h),
    fun _ ht h => ((mem_prefixBefore ..).1 ht).not_ge (L.mono _ _ h)⟩

def afterSet (y : P) (I : Finset P) : Finset P := univ \ insert y I

omit [PartialOrder P] in
@[simp] theorem mem_afterSet {y z : P} {I : Finset P} : z ∈ afterSet y I ↔ z ≠ y ∧ z ∉ I := by
  simp [afterSet]

omit [Fintype P] [DecidableEq P] in
theorem BeforeFeasible.pivot_notMem {y : P} {I : Finset P} (h : BeforeFeasible y I) : y ∉ I :=
  fun hy => h.2.2 y hy le_rfl

theorem before_after_card {y : P} {I : Finset P} (h : BeforeFeasible y I) :
    I.card + 1 + (afterSet y I).card = Fintype.card P := by
  have hle := card_le_card (subset_univ (insert y I))
  simp only [card_univ, card_insert_of_notMem h.pivot_notMem] at hle
  rw [afterSet, card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem h.pivot_notMem]
  omega

section Pivot
variable {y : P} {I : Finset P}

abbrev SetExt (I : Finset P) := LinearExt {z : P // z ∈ I}

noncomputable def restrictSet (L : LinearExt P) (I : Finset P) : SetExt I :=
  L.restrict Subtype.val Subtype.val_injective (fun _ _ h => h)

theorem restrictSet_before (L : LinearExt P) (I : Finset P) (a b : {t // t ∈ I}) :
    rankOf (restrictSet L I) a < rankOf (restrictSet L I) b ↔ rankOf L a.val < rankOf L b.val :=
  LinearExt.restrict_before L Subtype.val Subtype.val_injective (fun _ _ h => h) a b

def pivotKey (y : P) (I : Finset P) (A : SetExt I) (B : SetExt (afterSet y I)) (t : P) : ℕ :=
  if ht : t ∈ I then rankOf A ⟨t,ht⟩ else if e : t = y then I.card
  else I.card + 1 + rankOf B ⟨t,mem_afterSet.mpr ⟨e,ht⟩⟩

omit [Fintype P] in
theorem rank_set_lt (A : SetExt I) (t : {z // z ∈ I}) : rankOf A t < I.card := by
  simpa only [Fintype.card_coe] using rankOf_lt_card A t

omit [Fintype P] in
theorem card_setExt (S : Finset P) {ft : Fintype (SetExt S)} :
    @Fintype.card (SetExt S) ft = extCountSet P S :=
  congrArg (fun inst : Fintype (SetExt S) => @Fintype.card _ inst)
    (Subsingleton.elim ft (LinearExt.fintype ↥S))

noncomputable def pivotJoin (h : BeforeFeasible y I) (A : SetExt I) (B : SetExt (afterSet y I)) :
    LinearExt P := by
  have hc := before_after_card h
  refine LinearExt.ofRanks (pivotKey y I A B) ?_ ?_ ?_
  · intro z
    unfold pivotKey
    split
    · exact lt_of_lt_of_le (rank_set_lt _ _) (by omega)
    · split
      · omega
      · have := rank_set_lt B ⟨z,by apply mem_afterSet.mpr; constructor <;> assumption⟩
        omega
  · intro s t e
    by_cases hs : s ∈ I <;> by_cases ht : t ∈ I
    · simp only [pivotKey,hs,ht,↓reduceDIte] at e
      exact congrArg Subtype.val (rankOf_injective A e)
    · have lt := rank_set_lt A ⟨s,hs⟩
      simp only [pivotKey,hs,ht,↓reduceDIte] at e
      split at e <;> omega
    · have lt := rank_set_lt A ⟨t,ht⟩
      simp only [pivotKey,hs,ht,↓reduceDIte] at e
      split at e <;> omega
    · simp only [pivotKey,hs,ht,↓reduceDIte] at e
      by_cases es : s = y
      · by_cases et : t = y
        · exact es.trans et.symm
        · simp only [es,et,↓reduceDIte] at e
          omega
      · by_cases et : t = y
        · simp only [es,et,↓reduceDIte] at e
          omega
        · simp only [es,et,↓reduceDIte] at e
          exact congrArg Subtype.val (rankOf_injective B (Nat.add_left_cancel e))
  · intro s t hst
    by_cases ht : t ∈ I
    · have hs := h.1 ht hst.le
      simp only [pivotKey,hs,ht,↓reduceDIte]
      exact rankOf_strictMono A (show (⟨s,hs⟩ : {z // z ∈ I}) < ⟨t,ht⟩ from hst)
    by_cases hs : s ∈ I
    · have lt := rank_set_lt A ⟨s,hs⟩
      simp only [pivotKey,hs,ht,↓reduceDIte]
      split <;> omega
    have et : t ≠ y := by rintro rfl; exact hs (h.2.1 s hst)
    simp only [pivotKey,hs,ht,et,↓reduceDIte]
    split
    · omega
    · next es => exact Nat.add_lt_add_left (rankOf_strictMono B
        (show (⟨s,mem_afterSet.mpr ⟨es,hs⟩⟩ : {z // z ∈ afterSet y I}) <
          ⟨t,mem_afterSet.mpr ⟨et,ht⟩⟩ from hst)) _

@[simp] theorem pivotJoin_rank (h : BeforeFeasible y I) (A : SetExt I) (B : SetExt (afterSet y I))
    (t : P) : rankOf (pivotJoin h A B) t = pivotKey y I A B t := rfl

theorem pivotJoin_prefix (h : BeforeFeasible y I) (A : SetExt I) (B : SetExt (afterSet y I)) :
    prefixBefore (pivotJoin h A B) y = I := by
  ext t
  by_cases ht : t ∈ I
  · simp [ht, pivotKey, h.pivot_notMem, rank_set_lt]
  · by_cases he : t = y
    · subst t
      simp [h.pivot_notMem]
    · simp [ht, he, pivotKey, h.pivot_notMem]
      omega

theorem rank_restrict_left {L : LinearExt P} (h : prefixBefore L y = I) (t : {z // z ∈ I}) :
    rankOf (restrictSet L I) t = rankOf L t := by
  have ht : rankOf L t.val < rankOf L y := (mem_prefixBefore ..).1 (h.symm ▸ t.property)
  refine (rankOf_eq_card_before (restrictSet L I) t).trans (Eq.trans ?_ (rankOf_eq_card_before L t.val).symm)
  apply Finset.card_bij (fun a _ => a.val)
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (restrictSet_before ..).1 (mem_filter.mp ha).2⟩
  · exact fun _ _ _ _ => Subtype.ext
  · intro a ha
    have hl := (mem_filter.mp ha).2
    have ham : a ∈ I := h ▸ (mem_prefixBefore ..).2 (hl.trans ht)
    exact ⟨⟨a,ham⟩, mem_filter.mpr ⟨mem_univ _,(restrictSet_before ..).2 hl⟩, rfl⟩

theorem rank_prefix_pivot {L : LinearExt P} (h : prefixBefore L y = I) : rankOf L y = I.card := by
  exact (rankOf_eq_card_before L y).trans (congrArg Finset.card h)

theorem rank_restrict_right {L : LinearExt P} (h : prefixBefore L y = I)
    (t : {z // z ∈ afterSet y I}) :
    I.card + 1 + rankOf (restrictSet L (afterSet y I)) t = rankOf L t.val := by
  have hbefore (z : P) : z ∈ I ↔ rankOf L z < rankOf L y := h ▸ mem_prefixBefore L y z
  have after (z : P) : z ∈ afterSet y I ↔ rankOf L y < rankOf L z := by
    rw [mem_afterSet, hbefore]
    exact ⟨fun ⟨hne,hn⟩ => lt_of_le_of_ne (le_of_not_gt hn) ((rankOf_injective L).ne hne.symm),
      fun hlt => ⟨fun e => hlt.ne (congrArg (rankOf L) e.symm),hlt.asymm⟩⟩
  have hlt := (after _).1 t.property
  have hc : (univ.filter (fun z => rankOf L z < rankOf L t.val)).card =
      (insert y I).card + (univ.filter (fun z => z ∈ afterSet y I ∧ rankOf L z < rankOf L t.val)).card := by
    rw [← card_union_of_disjoint (show Disjoint (insert y I)
      (univ.filter (fun z => z ∈ afterSet y I ∧ rankOf L z < rankOf L t.val)) from by
        rw [Finset.disjoint_left]; intro z hz hz'; exact (mem_sdiff.mp (mem_filter.mp hz').2.1).2 hz)]
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_insert, hbefore, after,
      ← (rankOf_injective L).eq_iff]
    omega
  rw [card_insert_of_notMem (mem_feasibleBefore.mp (h ▸ prefix_feasible L y)).pivot_notMem] at hc
  refine Eq.trans ?_ (rankOf_eq_card_before L t.val).symm
  rw [hc]
  apply congrArg (fun k : ℕ => I.card + 1 + k)
  refine (rankOf_eq_card_before (restrictSet L (afterSet y I)) t).trans ?_
  apply Finset.card_bij (fun a _ => a.val)
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,a.property,(restrictSet_before ..).1 (mem_filter.mp ha).2⟩
  · exact fun _ _ _ _ => Subtype.ext
  · intro a ha
    obtain ⟨ht',hl⟩ := (mem_filter.mp ha).2
    exact ⟨⟨a,ht'⟩, mem_filter.mpr ⟨mem_univ _,(restrictSet_before ..).2 hl⟩,rfl⟩

noncomputable def pivotFactor (h : I ∈ feasibleBefore P y) :
    {L : LinearExt P // prefixBefore L y = I} ≃ SetExt I × SetExt (afterSet y I) where
  toFun L := (restrictSet L.1 I, restrictSet L.1 (afterSet y I))
  invFun E := ⟨pivotJoin (mem_feasibleBefore.mp h) E.1 E.2, pivotJoin_prefix ..⟩
  left_inv L := by
    apply Subtype.ext
    apply LinearExt.ext_rank
    intro z
    simp only [pivotJoin_rank, pivotKey]
    split
    · exact rank_restrict_left L.2 _
    · split
      · next e => subst z; exact (rank_prefix_pivot L.2).symm
      · exact rank_restrict_right L.2 _
  right_inv E := by
    apply Prod.ext
    all_goals
      apply LinearExt.ext_before
      intro a b
      rw [restrictSet_before]
    · simp [pivotKey, a.property, b.property]
    · obtain ⟨a₁,a₂⟩ := mem_afterSet.mp a.property
      obtain ⟨b₁,b₂⟩ := mem_afterSet.mp b.property
      simp [pivotKey, a₁, a₂, b₁, b₂]

noncomputable def pivotWeight (y : P) (I : Finset P) : ℝ :=
  (extCountSet P I : ℝ) * extCountSet P (afterSet y I)

theorem prefix_probability (h : I ∈ feasibleBefore P y) :
    probEvent P (fun L => prefixBefore L y = I) = pivotWeight y I / extCount P := by
  unfold probEvent pivotWeight
  rw [← Fintype.card_subtype, Fintype.card_congr (pivotFactor h), Fintype.card_prod, Nat.cast_mul,
    card_setExt I, card_setExt (afterSet y I)]

end Pivot

theorem lastProb_antitone (facts : ClassicalOrderPolytopeFacts) {I J : Finset P}
    (hi : IsIdeal I) (hj : IsIdeal J) (hij : I ⊆ J) {t : P} (ht : t ∈ I) :
    lastProb P J t (hij ht) ≤ lastProb P I t ht := by
  have hm := facts.ideal_last_mono P I J hi hj hij t ht
  have hpos : (0 : ℝ) < I.card := by exact_mod_cast card_pos.mpr ⟨t,ht⟩
  have hle : (I.card : ℝ) ≤ J.card := by exact_mod_cast card_le_card hij
  exact (mul_le_mul_iff_right₀ hpos).mp ((mul_le_mul_of_nonneg_right hle
    (probEvent_nonneg _ _)).trans hm)

section RemoveLast
variable {I : Finset P} {t : P} (ht : t ∈ I)

def appendKey (A : SetExt (I.erase t)) (z : {u : P // u ∈ I}) : ℕ :=
  if e : z.val = t then I.card - 1 else rankOf A ⟨z.val, mem_erase.mpr ⟨e,z.property⟩⟩

omit [Fintype P] in
theorem erase_last_factor (hmax : ∀ z ∈ I, t ≤ z → z = t) :
    ∃ e : {L : SetExt I // rankOf L ⟨t,ht⟩ = I.card - 1} ≃ SetExt (I.erase t),
      ∀ (A : SetExt (I.erase t)) (z : {u // u ∈ I.erase t}),
        rankOf (e.symm A).val ⟨z.val,(mem_erase.mp z.property).2⟩ = rankOf A z := by
  let embed (z : {u : P // u ∈ I.erase t}) : {u : P // u ∈ I} :=
    ⟨z.val,(mem_erase.mp z.property).2⟩
  have einj : Function.Injective embed := fun _ _ h =>
    Subtype.ext (congrArg (fun z : {u : P // u ∈ I} => z.val) h)
  have emono : StrictMono embed := fun _ _ h => h
  have hcard := card_erase_add_one ht
  let append (A : SetExt (I.erase t)) : SetExt I := by
    refine LinearExt.ofRanks (appendKey A) ?_ ?_ ?_
    · intro z
      rw [Fintype.card_coe]
      unfold appendKey
      split
      · omega
      · next hz =>
        exact (rank_set_lt A ⟨z.val,mem_erase.mpr ⟨hz,z.property⟩⟩).trans_le (by omega)
    · intro a b e
      apply Subtype.ext
      by_cases ha : a.val = t
      · by_cases hb : b.val = t
        · exact ha.trans hb.symm
        · have small := rank_set_lt A ⟨b.val,mem_erase.mpr ⟨hb,b.property⟩⟩
          simp only [appendKey,ha,hb,↓reduceDIte] at e
          omega
      · by_cases hb : b.val = t
        · have small := rank_set_lt A ⟨a.val,mem_erase.mpr ⟨ha,a.property⟩⟩
          simp only [appendKey,ha,hb,↓reduceDIte] at e
          omega
        · simp only [appendKey,ha,hb,↓reduceDIte] at e
          exact congrArg (fun z : {u : P // u ∈ I.erase t} => z.val) (rankOf_injective A e)
    · intro a b hab
      have hs : a.val ≠ t := by
        intro he
        exact hab.ne (Subtype.ext (he.trans (hmax b.val b.property (he ▸ hab.le)).symm))
      unfold appendKey
      simp only [hs, ↓reduceDIte]
      split
      · have := rank_set_lt A ⟨a.val,mem_erase.mpr ⟨hs,a.property⟩⟩
        omega
      · exact rankOf_strictMono A (show (⟨a.val,_⟩ : {z // z ∈ I.erase t}) < ⟨b.val,_⟩ from hab)
  have hr (A : SetExt (I.erase t)) (z : {u : P // u ∈ I}) : rankOf (append A) z = appendKey A z := rfl
  refine ⟨⟨fun L => L.1.restrict embed einj emono,
    fun A => ⟨append A, by simp [hr, appendKey]⟩, ?_, ?_⟩, ?_⟩
  · intro L
    apply Subtype.ext
    apply LinearExt.ext_before
    intro a b
    change appendKey (L.val.restrict embed einj emono) a < appendKey (L.val.restrict embed einj emono) b ↔
      rankOf L.val a < rankOf L.val b
    have hb (z : {u : P // u ∈ I}) (hz : z.val ≠ t) : rankOf L.1 z < I.card - 1 := by
      have hn : rankOf L.1 z ≠ rankOf L.1 ⟨t,ht⟩ := fun e => hz (congrArg Subtype.val (rankOf_injective _ e))
      have := rank_set_lt L.1 z
      have := L.2
      omega
    have small (z : {u : P // u ∈ I}) (hz : z.val ≠ t) :
        rankOf (L.1.restrict embed einj emono) ⟨z.val,mem_erase.mpr ⟨hz,z.2⟩⟩ < I.card-1 := by
      have he := rank_set_lt (L.1.restrict embed einj emono) ⟨z.val,mem_erase.mpr ⟨hz,z.2⟩⟩
      omega
    have last (z : {u : P // u ∈ I}) (hz : z.val = t) : rankOf L.1 z = I.card-1 :=
      (congrArg (rankOf L.1) (Subtype.ext hz : z = ⟨t,ht⟩)).trans L.2
    by_cases ha : a.val = t <;> by_cases hc : b.val = t
    · simp [appendKey,ha,hc,last a ha,last b hc]
    · exact iff_of_false (by simpa [appendKey,ha,hc] using (small b hc).not_gt)
        (by rw [last a ha]; exact (hb b hc).not_gt)
    · exact iff_of_true (by simpa [appendKey,ha,hc] using small a ha)
        (by rw [last b hc]; exact hb a ha)
    · simp only [appendKey,ha,hc,↓reduceDIte]
      exact LinearExt.restrict_before L.val embed einj emono
        ⟨a.val,mem_erase.mpr ⟨ha,a.property⟩⟩ ⟨b.val,mem_erase.mpr ⟨hc,b.property⟩⟩
  · intro A
    apply LinearExt.ext_before
    intro a b
    refine (LinearExt.restrict_before (append A) embed einj emono a b).trans ?_
    rw [hr,hr]
    simp [appendKey, embed, (mem_erase.mp a.property).1, (mem_erase.mp b.property).1]

  · intro A z
    simp [hr,appendKey,(mem_erase.mp z.property).1]

omit [Fintype P] in
theorem lastProb_eq_ratio (hmax : ∀ z ∈ I, t ≤ z → z = t) :
    lastProb P I t ht = (extCountSet P (I.erase t) : ℝ) / extCountSet P I := by
  unfold lastProb probEvent
  rw [← Fintype.card_subtype, Fintype.card_congr (erase_last_factor ht hmax).choose]
  exact congrArg (fun k : ℕ => (k : ℝ) / extCountSet P I) (card_setExt (I.erase t))

end RemoveLast

theorem ideal_extCount_logSupermodular (facts : ClassicalOrderPolytopeFacts) (I J : Finset P)
    (hi : IsIdeal I) (hj : IsIdeal J) :
    extCountSet P I * extCountSet P J ≤ extCountSet P (I ∪ J) * extCountSet P (I ∩ J) := by
  classical
  generalize hn : (I \ J).card = n
  induction n using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases (I \ J).eq_empty_or_nonempty with hempty | hne
    · have hsub := sdiff_eq_empty_iff_subset.mp hempty
      rw [union_eq_right.mpr hsub, inter_eq_left.mpr hsub, mul_comm]
    · obtain ⟨t,ht⟩ := Finset.exists_maximal hne
      obtain ⟨hti,htj⟩ := mem_sdiff.mp ht.1
      have maximal (z : P) (hz : z ∈ I ∪ J) (htz : t ≤ z) : z = t := by
        have hzj : z ∉ J := fun hh => htj (hj hh htz)
        exact le_antisymm (ht.2 (mem_sdiff.mpr ⟨(mem_union.mp hz).resolve_right hzj,hzj⟩) htz) htz
      have mI (z : P) (hz : z ∈ I) := maximal z (mem_union_left J hz)
      have hi' : IsIdeal (I.erase t) := by
        intro s z hz hsz
        obtain ⟨hz',hzI⟩ := mem_erase.mp hz
        exact mem_erase.mpr ⟨fun e => hz' (mI z hzI (e ▸ hsz)), hi hzI hsz⟩
      have se : I.erase t \ J = (I \ J).erase t := by ext; simp [and_assoc]
      have hu : I.erase t ∪ J = (I ∪ J).erase t := by ext; simp; grind
      have hint : I.erase t ∩ J = I ∩ J := by ext; simp; grind
      have smaller : (I.erase t \ J).card < n := by
        rw [se]; have := card_erase_add_one ht.1; omega
      have H := ih _ smaller (I.erase t) hi' rfl
      rw [hu,hint] at H
      have mono := lastProb_antitone facts hi (hi.union hj) (subset_union_left : I ⊆ I ∪ J) hti
      rw [lastProb_eq_ratio _ maximal, lastProb_eq_ratio _ mI] at mono
      have pos (S : Finset P) : (0 : ℝ) < extCountSet P S := by exact_mod_cast extCount_pos {z // z ∈ S}
      have cross := (div_le_div_iff₀ (pos _) (pos _)).mp mono
      have crossN : extCountSet P ((I ∪ J).erase t) * extCountSet P I ≤
          extCountSet P (I.erase t) * extCountSet P (I ∪ J) := by exact_mod_cast cross
      have pp : 0 < extCountSet P (I.erase t) := extCount_pos _
      refine Nat.le_of_mul_le_mul_left ?_ pp
      calc
        _ = (extCountSet P (I.erase t) * extCountSet P J) * extCountSet P I := by ring
        _ ≤ (extCountSet P ((I ∪ J).erase t) * extCountSet P (I ∩ J)) * extCountSet P I :=
          Nat.mul_le_mul_right _ H
        _ = (extCountSet P ((I ∪ J).erase t) * extCountSet P I) * extCountSet P (I ∩ J) := by ring
        _ ≤ (extCountSet P (I.erase t) * extCountSet P (I ∪ J)) * extCountSet P (I ∩ J) :=
          Nat.mul_le_mul_right _ crossN
        _ = _ := by ring

theorem afterSet_dual_ideal {y : P} {I : Finset P} (hi : BeforeFeasible y I) :
    IsIdeal (P := Pᵒᵈ) (afterSet y I) := by
  intro s t ht hts
  obtain ⟨hty,hti⟩ := mem_afterSet.mp ht
  apply mem_afterSet.mpr
  exact ⟨fun he => hti (hi.2.1 _ (lt_of_le_of_ne (he ▸ hts) hty)), fun hs => hti (hi.1 hs hts)⟩

omit [PartialOrder P] in
theorem afterSet_inter (y : P) (I J : Finset P) :
    afterSet y I ∪ afterSet y J = afterSet y (I ∩ J) := by
  apply Finset.ext
  intro z
  simp only [mem_union,mem_afterSet,mem_inter]
  tauto

omit [PartialOrder P] in
theorem afterSet_union (y : P) (I J : Finset P) :
    afterSet y I ∩ afterSet y J = afterSet y (I ∪ J) := by
  apply Finset.ext
  intro z
  simp only [mem_inter,mem_afterSet,mem_union]
  tauto

theorem pivotWeight_logSupermodular (facts : ClassicalOrderPolytopeFacts) {y : P} {I J : Finset P}
    (hi : I ∈ feasibleBefore P y) (hj : J ∈ feasibleBefore P y) :
    pivotWeight y I * pivotWeight y J ≤ pivotWeight y (I ∪ J) * pivotWeight y (I ∩ J) := by
  have f := ideal_extCount_logSupermodular facts I J
    (mem_feasibleBefore.mp hi).1 (mem_feasibleBefore.mp hj).1
  have g := ideal_extCount_logSupermodular (P := Pᵒᵈ) facts (afterSet y I) (afterSet y J)
    (afterSet_dual_ideal (mem_feasibleBefore.mp hi)) (afterSet_dual_ideal (mem_feasibleBefore.mp hj))
  have dual (S : Finset P) : extCountSet Pᵒᵈ S = extCountSet P S := by
    unfold extCountSet extCount
    refine Fintype.card_congr ?_
    exact (LinearExt.dual (P := ↥S)).symm
  have suffix : extCountSet P (afterSet y I) * extCountSet P (afterSet y J) ≤
      extCountSet P (afterSet y (I ∩ J)) * extCountSet P (afterSet y (I ∪ J)) := calc
    _ = extCountSet Pᵒᵈ (afterSet y I) * extCountSet Pᵒᵈ (afterSet y J) :=
      congrArg₂ Nat.mul (dual _).symm (dual _).symm
    _ ≤ _ := g
    _ = extCountSet P (afterSet y I ∪ afterSet y J) * extCountSet P (afterSet y I ∩ afterSet y J) :=
      congrArg₂ Nat.mul (dual _) (dual _)
    _ = _ := congrArg₂ Nat.mul (congrArg (extCountSet P) (afterSet_inter y I J))
      (congrArg (extCountSet P) (afterSet_union y I J))
  unfold pivotWeight
  exact_mod_cast (show extCountSet P I * extCountSet P (afterSet y I) *
      (extCountSet P J * extCountSet P (afterSet y J)) ≤
        (extCountSet P (I ∪ J) * extCountSet P (afterSet y (I ∪ J))) *
        (extCountSet P (I ∩ J) * extCountSet P (afterSet y (I ∩ J))) from by
    calc
      _ = (extCountSet P I * extCountSet P J) * (extCountSet P (afterSet y I) *
          extCountSet P (afterSet y J)) := by ring
      _ ≤ _ := Nat.mul_le_mul f suffix
      _ = _ := by ring)

omit [PartialOrder P] in
/-- A monotone extension to the Boolean lattice. The common lower bound also
handles arguments with no member of the family below them. -/
theorem extend_monotone_family (S : Finset (Finset P)) (f : Finset P → ℝ)
    (hf : ∀ A ∈ S, ∀ B ∈ S, A ⊆ B → f A ≤ f B) :
    ∃ F : Finset P → ℝ, Monotone F ∧ ∀ A ∈ S, F A = f A := by
  classical
  let c := (univ.image f).min' (univ_nonempty.image f)
  let V (A : Finset P) := insert c ((S.filter (· ⊆ A)).image f)
  have hv (A : Finset P) : (V A).Nonempty := insert_nonempty ..
  refine ⟨fun A => (V A).max' (hv A), ?_, ?_⟩
  · intro A B hAB
    apply max'_le
    intro r hr
    apply le_max'
    rcases mem_insert.mp hr with rfl | hr
    · exact mem_insert_self ..
    · obtain ⟨D,hD,rfl⟩ := mem_image.mp hr
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr
        ⟨(mem_filter.mp hD).1,(mem_filter.mp hD).2.trans hAB⟩))
  · intro A hA
    apply le_antisymm
    · apply max'_le
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · exact min'_le _ _ (mem_image_of_mem _ (mem_univ A))
      · obtain ⟨D,hD,rfl⟩ := mem_image.mp hr
        exact hf _ (mem_filter.mp hD).1 _ hA (mem_filter.mp hD).2
    · have hfilter : A ∈ S.filter (· ⊆ A) := mem_filter.mpr ⟨hA,Subset.rfl⟩
      have himage : f A ∈ (S.filter (· ⊆ A)).image f := mem_image_of_mem f hfilter
      have hV : f A ∈ V A := mem_insert_of_mem himage
      exact (V A).le_max' (f A) hV

theorem pivot_fkg_on (facts : ClassicalOrderPolytopeFacts) (y : P) (S : Finset (Finset P))
    (hsub : S ⊆ feasibleBefore P y)
    (hS : ∀ A ∈ S, ∀ B ∈ S, A ∪ B ∈ S ∧ A ∩ B ∈ S)
    (f g : Finset P → ℝ)
    (hf : ∀ A ∈ S, ∀ B ∈ S, A ⊆ B → f A ≤ f B)
    (hg : ∀ A ∈ S, ∀ B ∈ S, A ⊆ B → g A ≤ g B) :
    (∑ A ∈ S, pivotWeight y A * f A) * (∑ A ∈ S, pivotWeight y A * g A) ≤
      (∑ A ∈ S, pivotWeight y A) * (∑ A ∈ S, pivotWeight y A * f A * g A) := by
  classical
  obtain ⟨F,hF,eF⟩ := extend_monotone_family S f hf
  obtain ⟨G,hG,eG⟩ := extend_monotone_family S g hg
  let w (A : Finset P) := if A ∈ S then pivotWeight y A else 0
  have hpos A : 0 ≤ w A := by unfold w pivotWeight; split <;> positivity
  have hlog A B : w A * w B ≤ w (A ∪ B) * w (A ∩ B) := by
    by_cases ha : A ∈ S
    · by_cases hb : B ∈ S
      · obtain ⟨hu,hi⟩ := hS A ha B hb
        simpa [w, ha, hb, hu, hi] using pivotWeight_logSupermodular facts (hsub ha) (hsub hb)
      · rw [show w B = 0 by simp [w,hb], mul_zero]
        exact mul_nonneg (hpos _) (hpos _)
    · rw [show w A = 0 by simp [w,ha], zero_mul]
      exact mul_nonneg (hpos _) (hpos _)
  have anti := finset_fkg_antitone w F (fun A => -G A) hpos hlog
    (fun _ _ h => hF h) (fun _ _ h => neg_le_neg (hG h))
  have base : (∑ A, w A * F A) * (∑ A, w A * G A) ≤
      (∑ A, w A) * (∑ A, w A * F A * G A) := by
    simpa only [mul_neg, sum_neg_distrib, neg_le_neg_iff] using anti
  have s (k : Finset P → ℝ) :
      ∑ A, w A * k A = ∑ A ∈ S, pivotWeight y A * k A := by
    simp [w, ite_mul]
  have s₀ : ∑ A, w A = ∑ A ∈ S, pivotWeight y A := by simpa using s (fun _ => 1)
  rw [s F, s G, s₀] at base
  simp_rw [mul_assoc] at base ⊢
  rw [s] at base
  simpa +contextual [eF, eG] using base

theorem pivot_fkg_decreasing (facts : ClassicalOrderPolytopeFacts) (z : P) (f g : Finset P → ℝ)
    (hf : ∀ A ∈ feasibleBefore P z, ∀ B ∈ feasibleBefore P z, A ⊆ B → f B ≤ f A)
    (hg : ∀ A ∈ feasibleBefore P z, ∀ B ∈ feasibleBefore P z, A ⊆ B → g B ≤ g A) :
    let S := feasibleBefore P z
    (∑ A ∈ S, pivotWeight z A * f A) * (∑ A ∈ S, pivotWeight z A * g A) ≤
      (∑ A ∈ S, pivotWeight z A) * (∑ A ∈ S, pivotWeight z A * f A * g A) := by
  have h := pivot_fkg_on facts z (feasibleBefore P z) Subset.rfl (feasibleBefore_closed z)
    (fun A => -f A) (fun A => -g A)
    (fun A ha B hb hAB => neg_le_neg (hf A ha B hb hAB))
    (fun A ha B hb hAB => neg_le_neg (hg A ha B hb hAB))
  simpa only [mul_neg, neg_mul, neg_neg, sum_neg_distrib] using h

theorem pivot_gap_ratio_lt_four (facts : ClassicalOrderPolytopeFacts) {x y : P}
    (h : IsIncomp x y) (hu : probLt P y x < 1 / 9) (hs : meanRank P y - meanRank P x < 4) :
    probLt P y x / probAdj P y x < 4 := by
  have hp := probLt_pos h.symm
  have hb := probAdj_pos h.symm
  have hn : (0 : ℝ) < Fintype.card P := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (⟨x⟩ : Nonempty P))
  have hr := div_pos hp hb
  have he := expBounds_verified.2
  have hl : 2 < Real.log (1 / probLt P y x) := by
    apply (Real.lt_log_iff_exp_lt (by positivity)).2
    apply he.trans
    apply (lt_div_iff₀ hp).2
    linarith
  have hc : 1 ≤ ((Fintype.card P : ℝ) + 1) / Fintype.card P := (le_div_iff₀ hn).2 (by linarith)
  have hg := facts.order_polytope_gap_bound P x y h hp hu hb
  have h₁ := mul_le_mul_of_nonneg_right hc hr.le
  have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ Real.log (1 / probLt P y x) - 1 by linarith)
    (mul_nonneg (zero_le_one.trans hc) hr.le)
  linarith

noncomputable def lastOn (I : Finset P) (t : P) : ℝ :=
  if h : t ∈ I then lastProb P I t h else 0

noncomputable def firstOn (I : Finset P) (t : P) : ℝ :=
  if h : t ∈ I then probEvent {u : P // u ∈ I} (fun L => rankOf L ⟨t,h⟩ = 0) else 0

omit [Fintype P] in
theorem lastOn_of_mem {I : Finset P} {t : P} (ht : t ∈ I) :
    lastOn I t = lastProb P I t ht := by simp [lastOn,ht]

omit [Fintype P] in
theorem lastOn_of_notMem {I : Finset P} {t : P} (ht : t ∉ I) :
    lastOn I t = 0 := by simp [lastOn,ht]

omit [Fintype P] in
theorem firstOn_dual (I : Finset P) (t : P) : firstOn I t = lastOn (P := Pᵒᵈ) I t := by
  by_cases ht : t ∈ I
  · rw [lastOn_of_mem (P := Pᵒᵈ) (I := I) (t := t) ht]
    simp only [firstOn, ht, ↓reduceDIte, lastProb]
    apply probEvent_equiv (P := ↥I) (Q := ↥(show Finset Pᵒᵈ from I)) LinearExt.dual
    intro L
    have ranks : rankOf L ⟨t,ht⟩ = 0 ↔
        rankOf (LinearExt.dual L) (OrderDual.toDual ⟨t,ht⟩) = I.card - 1 := by
      rw [LinearExt.rankOf_dual, Fintype.card_coe]
      have := rank_set_lt L ⟨t,ht⟩
      omega
    exact ranks
  · rw [lastOn_of_notMem (P := Pᵒᵈ) (I := I) (t := t) ht]
    simp [firstOn,ht]

omit [Fintype P] in
theorem lastOn_nonneg (I : Finset P) (t : P) : 0 ≤ lastOn I t := by
  unfold lastOn
  split
  · exact probEvent_nonneg _ _
  · exact le_rfl

omit [Fintype P] in
theorem lastOn_le_one (I : Finset P) (t : P) : lastOn I t ≤ 1 := by
  unfold lastOn
  split
  · exact probEvent_le_one _ _
  · exact zero_le_one

theorem lastOn_anti (facts : ClassicalOrderPolytopeFacts) {I J : Finset P}
    (hi : IsIdeal I) (hj : IsIdeal J) (hij : I ⊆ J) {t : P} (ht : t ∈ I) :
    lastOn J t ≤ lastOn I t := by
  simpa [lastOn,ht,hij ht] using lastProb_antitone facts hi hj hij ht

omit [Fintype P] in
theorem lastOn_zero_of_nonmax {I : Finset P} {t z : P} (hz : z ∈ I) (hlt : t < z) :
    lastOn I t = 0 := by
  by_cases ht : t ∈ I
  · simp only [lastOn, ht, ↓reduceDIte, lastProb]
    rw [← probEvent_false {u : P // u ∈ I}]
    apply probEvent_congr
    intro L
    have h := rankOf_strictMono L (show (⟨t,ht⟩ : {u // u ∈ I}) < ⟨z,hz⟩ from hlt)
    have := rank_set_lt L ⟨z,hz⟩
    exact iff_false_intro (by omega)
  · simp [lastOn,ht]

omit [Fintype P] in
theorem erase_maximal_ideal {I : Finset P} {w : P} (hi : IsIdeal I)
    (hm : ∀ z ∈ I, w ≤ z → z = w) : IsIdeal (I.erase w) := by
  intro a b hb hab
  obtain ⟨hbw,hbi⟩ := mem_erase.mp hb
  exact mem_erase.mpr ⟨fun e => hbw (hm b hbi (e ▸ hab)),hi hbi hab⟩

noncomputable def twoStepEnding (w t : P) (I : Finset P) : ℝ := lastOn I w * lastOn (I.erase w) t

theorem twoStepEnding_antitone (facts : ClassicalOrderPolytopeFacts) {w t : P} (htw : t ≠ w)
    {I J : Finset P} (hi : IsIdeal I) (hj : IsIdeal J) (hij : I ⊆ J) (hw : w ∈ I) (ht : t ∈ I) :
    twoStepEnding w t J ≤ twoStepEnding w t I := by
  unfold twoStepEnding
  by_cases hm : ∀ z ∈ J, w ≤ z → z = w
  · exact mul_le_mul (lastOn_anti facts hi hj hij hw)
      (lastOn_anti facts (erase_maximal_ideal hi (fun z hz => hm z (hij hz)))
        (erase_maximal_ideal hj hm) (erase_subset_erase _ hij) (mem_erase.mpr ⟨htw,ht⟩))
      (lastOn_nonneg _ _) (lastOn_nonneg _ _)
  · push Not at hm
    obtain ⟨z,hz,hwz,hne⟩ := hm
    rw [lastOn_zero_of_nonmax hz (lt_of_le_of_ne hwz hne.symm), zero_mul]
    exact mul_nonneg (lastOn_nonneg _ _) (lastOn_nonneg _ _)

theorem crossing_two_endings_fkg (facts : ClassicalOrderPolytopeFacts) {z w t t' : P}
    (hw : w < z) (ht : t < z) (ht' : t' < z) (htw : t ≠ w) (htw' : t' ≠ w) :
    let S := feasibleBefore P z
    let W := pivotWeight z
    let f := twoStepEnding w t
    let g := twoStepEnding w t'
    (∑ I ∈ S, W I * f I) * (∑ I ∈ S, W I * g I) ≤ (∑ I ∈ S, W I) * (∑ I ∈ S, W I * f I * g I) := by
  apply pivot_fkg_decreasing facts
  all_goals
    intro A ha B hb hAB
    obtain ⟨hI,hpre,_⟩ := mem_feasibleBefore.mp ha
    apply twoStepEnding_antitone facts <;> first | assumption | exact (mem_feasibleBefore.mp hb).1 |
      exact hpre _ (by assumption)

theorem pivot_rectangle_card {y : P} {I : Finset P} (hi : I ∈ feasibleBefore P y)
    (E : LinearExt P → Prop) (f : SetExt I → Prop) (g : SetExt (afterSet y I) → Prop)
    [DecidablePred E] [DecidablePred f] [DecidablePred g]
    (he : ∀ L, prefixBefore L y = I → (E L ↔ f (restrictSet L I) ∧ g (restrictSet L (afterSet y I)))) :
    ((univ.filter E).filter (fun L => prefixBefore L y = I)).card =
      (univ.filter f).card * (univ.filter g).card := by
  classical
  let e := pivotFactor hi
  rw [← card_product]
  refine Finset.card_bij' (fun L h => e ⟨L,(mem_filter.mp h).2⟩) (fun z _ => (e.symm z).val) ?_ ?_ ?_ ?_
  · intro L h
    have hI := (mem_filter.mp h).2
    have hh := (he L hI).1 (mem_filter.mp (mem_filter.mp h).1).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hh.1⟩,mem_filter.mpr ⟨mem_univ _,hh.2⟩⟩
  · intro z hz
    have ez := e.apply_symm_apply z
    have hf := (mem_filter.mp (mem_product.mp hz).1).2
    have hg := (mem_filter.mp (mem_product.mp hz).2).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(he _ (e.symm z).2).2 ?_⟩,(e.symm z).2⟩
    change f (e (e.symm z)).1 ∧ g (e (e.symm z)).2
    rw [ez]
    exact ⟨hf,hg⟩
  · intro L h
    exact congrArg Subtype.val (e.symm_apply_apply ⟨L,(mem_filter.mp h).2⟩)
  · intro z _
    exact e.apply_symm_apply z

def cornerEvent (x y z : P) (left right : Bool) (L : LinearExt P) : Prop :=
  rankOf L x < rankOf L y ∧ rankOf L y < rankOf L z ∧
    (left = true → rankOf L x + 1 = rankOf L y) ∧ (right = true → rankOf L y + 1 = rankOf L z)

noncomputable def cornerFamily (x y z : P) : Finset (Finset P) :=
  (feasibleBefore P y).filter (fun I => x ∈ I ∧ z ∉ I)

theorem cornerFamily_closed (x y z : P) (A : Finset P) (ha : A ∈ cornerFamily x y z)
    (B : Finset P) (hb : B ∈ cornerFamily x y z) :
    A ∪ B ∈ cornerFamily x y z ∧ A ∩ B ∈ cornerFamily x y z := by
  obtain ⟨a₁,ax,az⟩ := mem_filter.mp ha
  obtain ⟨b₁,bx,bz⟩ := mem_filter.mp hb
  obtain ⟨hu,hi⟩ := feasibleBefore_closed y A a₁ B b₁
  simp [cornerFamily, hu, hi, ax, az, bx, bz]

open scoped Classical in
theorem corner_mass (x y z : P) (hyz : y ≠ z) (l r : Bool) :
    probEvent P (cornerEvent x y z l r) * extCount P =
      ∑ I ∈ cornerFamily x y z, pivotWeight y I * (if l then lastOn I x else 1) *
        (if r then firstOn (afterSet y I) z else 1) := by
  let E := cornerEvent x y z l r
  have hsupport (L : LinearExt P) (hL : L ∈ univ.filter E) : prefixBefore L y ∈ cornerFamily x y z := by
    have hh := (mem_filter.mp hL).2
    exact mem_filter.mpr ⟨prefix_feasible L y, (mem_prefixBefore ..).2 hh.1,
      fun hz => hh.2.1.asymm ((mem_prefixBefore ..).1 hz)⟩
  have hn : (extCount P : ℝ) ≠ 0 := by exact_mod_cast (extCount_pos P).ne'
  rw [probEvent, div_mul_cancel₀ _ hn, card_eq_sum_card_fiberwise hsupport, Nat.cast_sum]
  apply sum_congr rfl
  intro I hi
  obtain ⟨hI,hx,hz⟩ := mem_filter.mp hi
  have hza : z ∈ afterSet y I := mem_afterSet.mpr ⟨hyz.symm,hz⟩
  let f (A : SetExt I) := l = true → rankOf A ⟨x,hx⟩ = I.card - 1
  let g (B : SetExt (afterSet y I)) := r = true → rankOf B ⟨z,hza⟩ = 0
  have he (L : LinearExt P) (hp : prefixBefore L y = I) :
      E L ↔ f (restrictSet L I) ∧ g (restrictSet L (afterSet y I)) := by
    have h₁ : rankOf (restrictSet L I) ⟨x,hx⟩ = rankOf L x := rank_restrict_left hp ⟨x,hx⟩
    have h₂ := rank_prefix_pivot hp
    have h₃ : I.card + 1 + rankOf (restrictSet L (afterSet y I)) ⟨z,hza⟩ = rankOf L z :=
      rank_restrict_right hp ⟨z,hza⟩
    have h₄ := rank_set_lt (restrictSet L I) ⟨x,hx⟩
    constructor
    · intro ec
      exact ⟨fun hl => by have eq := ec.2.2.1 hl; omega,
        fun hr => by have eq := ec.2.2.2 hr; omega⟩
    · rintro ⟨fl,gr⟩
      refine ⟨by omega,by omega,fun hl => ?_,fun hr => ?_⟩
      · have eq := fl hl
        omega
      · have eq := gr hr
        omega
  rw [pivot_rectangle_card hI E f g he, Nat.cast_mul]
  have count (S : Finset P) (b : Bool) (p : SetExt S → Prop) [DecidablePred p] :
      ((univ.filter (fun A => b = true → p A)).card : ℝ) =
        (extCountSet P S : ℝ) * (if b then probEvent {u : P // u ∈ S} p else 1) := by
    cases b with
    | false =>
      have allExt : univ.filter (fun A : SetExt S => false = true → p A) = univ :=
        filter_true_of_mem (fun _ _ e => nomatch e)
      rw [allExt, card_univ,card_setExt S]
      exact (mul_one _).symm
    | true =>
      have event : univ.filter (fun A : SetExt S => true = true → p A) = univ.filter p :=
        filter_congr (fun _ _ => ⟨fun h => h rfl, fun h _ => h⟩)
      rw [event]
      change ((univ.filter p).card : ℝ) =
        (extCountSet P S : ℝ) * (((univ.filter p).card : ℝ) / extCountSet P S)
      have hpos : (extCountSet P S : ℝ) ≠ 0 := by
        exact_mod_cast (extCount_pos {u : P // u ∈ S}).ne'
      rw [mul_comm, div_mul_cancel₀ _ hpos]
  have leftCount := count I l (fun A => rankOf A ⟨x,hx⟩ = I.card - 1)
  have rightCount := count (afterSet y I) r (fun A => rankOf A ⟨z,hza⟩ = 0)
  change ((univ.filter f).card : ℝ) = _ at leftCount
  change ((univ.filter g).card : ℝ) = _ at rightCount
  rw [leftCount, rightCount]
  simp only [pivotWeight, lastOn, firstOn, hx, hza, ↓reduceDIte, lastProb]
  ring

theorem gap_corner (facts : ClassicalOrderPolytopeFacts) {x y z : P}
    (hyz : y ≠ z) :
    probEvent P (fun L => rankOf L x + 1 = rankOf L y ∧ rankOf L y + 1 = rankOf L z) *
      probEvent P (fun L => rankOf L x < rankOf L y ∧ rankOf L y < rankOf L z) ≤
    probEvent P (fun L => rankOf L x + 1 = rankOf L y ∧ rankOf L y < rankOf L z) *
      probEvent P (fun L => rankOf L x < rankOf L y ∧ rankOf L y + 1 = rankOf L z) := by
  classical
  let S := cornerFamily x y z
  let f (I : Finset P) := lastOn I x
  let g (I : Finset P) := firstOn (afterSet y I) z
  have hsub : S ⊆ feasibleBefore P y := filter_subset _ _
  have hf := pivot_fkg_on facts y S hsub (cornerFamily_closed x y z) (fun I => -f I) g
    (fun _ ha _ hb hAB => neg_le_neg (lastOn_anti facts (mem_feasibleBefore.mp (hsub ha)).1
      (mem_feasibleBefore.mp (hsub hb)).1 hAB (mem_filter.mp ha).2.1))
    (fun _ ha _ hb hAB => by
      simp only [g, firstOn_dual]
      apply lastOn_anti facts (afterSet_dual_ideal (mem_feasibleBefore.mp (hsub hb)))
        (afterSet_dual_ideal (mem_feasibleBefore.mp (hsub ha)))
      · intro t ht
        exact mem_afterSet.mpr ⟨(mem_afterSet.mp ht).1,fun e => (mem_afterSet.mp ht).2 (hAB e)⟩
      · exact mem_afterSet.mpr ⟨hyz.symm,(mem_filter.mp hb).2.2⟩)
  simp only [mul_neg, neg_mul, sum_neg_distrib, neg_le_neg_iff] at hf
  have hp : (0 : ℝ) < extCount P := by exact_mod_cast extCount_pos P
  let E := fun l r => probEvent P (cornerEvent x y z l r)
  have transform (l r : Bool) := corner_mass x y z hyz l r
  have bound : E true true * E false false ≤ E true false * E false true := by
    apply (mul_le_mul_iff_left₀ (mul_pos hp hp)).mp
    calc
      _ = (E false false * extCount P) * (E true true * extCount P) := by ring
      _ ≤ (E true false * extCount P) * (E false true * extCount P) := by
        dsimp only [E]
        rw [transform false false, transform true true, transform true false, transform false true]
        simpa [S, f, g] using hf
      _ = _ := by ring
  have eqv (l r : Bool) (p : LinearExt P → Prop) [DecidablePred p]
      (h : ∀ L, cornerEvent x y z l r L ↔ p L) : E l r = probEvent P p := probEvent_congr P h
  have both : E true true =
      probEvent P (fun L => rankOf L x+1 = rankOf L y ∧ rankOf L y+1 = rankOf L z) := by
    apply eqv
    intro L
    constructor
    · intro e
      exact ⟨e.2.2.1 rfl,e.2.2.2 rfl⟩
    · rintro ⟨a,b⟩
      exact ⟨by omega,by omega,fun _ => a,fun _ => b⟩
  have neither : E false false =
      probEvent P (fun L => rankOf L x < rankOf L y ∧ rankOf L y < rankOf L z) := by
    apply eqv; intro L; simp [cornerEvent]
  have left : E true false =
      probEvent P (fun L => rankOf L x+1 = rankOf L y ∧ rankOf L y < rankOf L z) := by
    apply eqv
    intro L
    constructor
    · intro e
      exact ⟨e.2.2.1 rfl,e.2.1⟩
    · rintro ⟨a,b⟩
      exact ⟨by omega,b,fun _ => a,fun e => nomatch e⟩
  have right : E false true =
      probEvent P (fun L => rankOf L x < rankOf L y ∧ rankOf L y+1 = rankOf L z) := by
    apply eqv
    intro L
    constructor
    · intro e
      exact ⟨e.1,e.2.2.2 rfl⟩
    · rintro ⟨a,b⟩
      exact ⟨a,by omega,(fun e => nomatch e),fun _ => b⟩
  simpa only [both,neither,left,right] using bound

section Endings

/-- Letters are listed starting with the final letter, so deleting a maximal
element advances one step in the list. -/
def endsAt {I : Finset P} (A : SetExt I) (n : ℕ) : List P → Prop
  | [] => True
  | t :: ts => (∃ ht : t ∈ I, rankOf A ⟨t,ht⟩ + n + 1 = I.card) ∧ endsAt A (n+1) ts

noncomputable def suffixWeight (I : Finset P) : List P → ℝ
  | [] => 1
  | t :: ts => lastOn I t * suffixWeight (I.erase t) ts

omit [Fintype P] in
theorem suffixWeight_nonneg (I : Finset P) (ts : List P) : 0 ≤ suffixWeight I ts := by
  induction ts generalizing I with
  | nil => exact zero_le_one
  | cons t ts ih => exact mul_nonneg (lastOn_nonneg I t) (ih _)

omit [Fintype P] in
theorem endsAt_erase {I : Finset P} {t : P} (ht : t ∈ I) (A : SetExt (I.erase t)) (B : SetExt I)
    (hr : ∀ z : {u // u ∈ I.erase t}, rankOf B ⟨z.val,(mem_erase.mp z.property).2⟩ = rankOf A z)
    (ts : List P) (hn : t ∉ ts) (n : ℕ) : endsAt B (n+1) ts ↔ endsAt A n ts := by
  have hc := card_erase_add_one ht
  induction ts generalizing n with
  | nil => rfl
  | cons z zs ih =>
    have hz : z ≠ t := fun e => hn (by simp [e])
    have hzs : t ∉ zs := fun hh => hn (List.mem_cons_of_mem _ hh)
    simp only [endsAt,ih hzs]
    apply and_congr_left
    intro _
    constructor
    · rintro ⟨hzi,e⟩
      have hz' : z ∈ I.erase t := mem_erase.mpr ⟨hz,hzi⟩
      have eq : rankOf B ⟨z,hzi⟩ = rankOf A ⟨z,hz'⟩ := hr ⟨z,hz'⟩
      refine ⟨hz',?_⟩
      rw [← eq]
      omega
    · rintro ⟨hz',e⟩
      have hzi := (mem_erase.mp hz').2
      have eq : rankOf B ⟨z,hzi⟩ = rankOf A ⟨z,hz'⟩ := hr ⟨z,hz'⟩
      refine ⟨hzi,?_⟩
      rw [eq]
      omega

open scoped Classical in
omit [Fintype P] in
theorem suffix_probability_cons {I : Finset P} {t : P} (ht : t ∈ I)
    (hm : ∀ z ∈ I, t ≤ z → z = t) (ts : List P) (hne : t ∉ ts) :
    probEvent ↥I (fun A => endsAt A 0 (t :: ts)) =
      lastOn I t * probEvent ↥(I.erase t) (fun B => endsAt B 0 ts) := by
  obtain ⟨e,er⟩ := erase_last_factor ht hm
  let E (A : SetExt I) := endsAt A 0 (t :: ts)
  let G (B : SetExt (I.erase t)) := endsAt B 0 ts
  have hc : 0 < I.card := card_pos.mpr ⟨t,ht⟩
  have headEvent (A : SetExt I) :
      E A ↔ rankOf A ⟨t,ht⟩ = I.card - 1 ∧ endsAt A 1 ts := by
    unfold E
    rw [endsAt]
    apply and_congr_left'
    constructor
    · rintro ⟨_,eq⟩
      have eq' : rankOf A ⟨t,ht⟩ + 0 + 1 = I.card := eq
      omega
    · intro eq
      exact ⟨ht,by omega⟩
  let drop (A : {K : SetExt I // E K}) :
      {K : SetExt I // rankOf K ⟨t,ht⟩ = I.card - 1} := ⟨A.val,((headEvent A.val).1 A.property).1⟩
  have liftDrop (A : {K : SetExt I // E K}) : (e.symm (e (drop A))).val = A.val :=
    congrArg Subtype.val (e.symm_apply_apply (drop A))
  have transfer (B : SetExt (I.erase t)) : E (e.symm B).val ↔ G B := by
    rw [headEvent]
    have tails := endsAt_erase ht B (e.symm B).val (er B) ts hne 0
    exact ⟨fun he => tails.mp he.2,fun he => ⟨(e.symm B).property,tails.mpr he⟩⟩
  let bij : {A : SetExt I // E A} ≃ {B : SetExt (I.erase t) // G B} :=
    { toFun := fun A => ⟨e (drop A),(transfer _).mp ((liftDrop A).symm ▸ A.property)⟩
      invFun := fun B => ⟨(e.symm B.val).val,(transfer B.val).mpr B.property⟩
      left_inv := fun A => Subtype.ext (liftDrop A)
      right_inv := fun B => Subtype.ext (e.apply_symm_apply B.val) }
  have counts : (univ.filter E).card = (univ.filter G).card :=
    (Fintype.card_subtype E).symm.trans ((Fintype.card_congr bij).trans (Fintype.card_subtype G))
  rw [lastOn_of_mem ht,lastProb_eq_ratio ht hm]
  change ((univ.filter E).card : ℝ) / extCountSet P I =
    (extCountSet P (I.erase t) : ℝ) / extCountSet P I * (((univ.filter G).card : ℝ) / extCountSet P (I.erase t))
  rw [counts]
  have hpos : (extCountSet P (I.erase t) : ℝ) ≠ 0 := by exact_mod_cast (extCount_pos ↥(I.erase t)).ne'
  exact (div_mul_div_cancel₀' hpos (extCountSet P I : ℝ) ((univ.filter G).card : ℝ)).symm

open scoped Classical in
omit [Fintype P] in
theorem suffix_probability (I : Finset P) (ts : List P) (hn : ts.Nodup) :
    probEvent {u : P // u ∈ I} (fun A => endsAt A 0 ts) = suffixWeight I ts := by
  induction ts generalizing I with
  | nil =>
    rw [suffixWeight]
    exact (probEvent_congr ↥I (E := fun A => endsAt A 0 []) (F := fun _ => True)
      (fun A => by rw [endsAt])).trans (probEvent_true ↥I)
  | cons t ts ih =>
    obtain ⟨hne,hlist⟩ := List.nodup_cons.mp hn
    by_cases ht : t ∈ I
    · by_cases hm : ∀ z ∈ I, t ≤ z → z = t
      · rw [suffix_probability_cons ht hm ts hne,ih (I.erase t) hlist,suffixWeight]
      · push Not at hm
        obtain ⟨z,hz,le,hne'⟩ := hm
        have lt := lt_of_le_of_ne le hne'.symm
        rw [suffixWeight,lastOn_zero_of_nonmax hz lt,zero_mul,← probEvent_false {u : P // u ∈ I}]
        apply probEvent_congr
        intro A
        apply iff_false_intro
        intro he
        rw [endsAt] at he
        obtain ⟨⟨_,hr⟩,_⟩ := he
        have last : rankOf A ⟨t,ht⟩ + 0 + 1 = I.card := hr
        have hh := rankOf_strictMono A (show (⟨t,ht⟩ : {u // u ∈ I}) < ⟨z,hz⟩ from lt)
        have := rank_set_lt A ⟨z,hz⟩
        omega
    · rw [suffixWeight,lastOn_of_notMem ht,zero_mul,← probEvent_false ↥I]
      apply probEvent_congr
      intro A
      apply iff_false_intro
      intro he
      rw [endsAt] at he
      exact ht he.1.choose

def beforeBlockAt (K : LinearExt P) (z : P) (n : ℕ) : List P → Prop
  | [] => True
  | t :: ts => rankOf K t+n+1 = rankOf K z ∧ beforeBlockAt K z (n+1) ts

theorem beforeBlockAt_prefix {I : Finset P} {z : P} (K : LinearExt P) (he : prefixBefore K z = I)
    (ts : List P) (n : ℕ) : beforeBlockAt K z n ts ↔ endsAt (restrictSet K I) n ts := by
  induction ts generalizing n with
  | nil => rfl
  | cons t ts ih =>
    simp only [beforeBlockAt,endsAt,← ih]
    apply and_congr_left
    intro _
    have hr := rank_prefix_pivot he
    constructor
    · intro e
      have ht : t ∈ I := he ▸ (mem_prefixBefore ..).2 (by omega)
      exact ⟨ht,(congrArg (fun j : ℕ => j+n+1) (rank_restrict_left he ⟨t,ht⟩)).trans (e.trans hr)⟩
    · rintro ⟨ht,e⟩
      exact (congrArg (fun j : ℕ => j+n+1) (rank_restrict_left he ⟨t,ht⟩)).symm.trans (e.trans hr.symm)

noncomputable def beforeBlockProb (z : P) (ts : List P) : ℝ := by
  classical
  exact probEvent P (fun K => beforeBlockAt K z 0 ts)

theorem beforeBlock_mass (z : P) (ts : List P) (hn : ts.Nodup) :
    beforeBlockProb z ts * extCount P = ∑ I ∈ feasibleBefore P z, pivotWeight z I * suffixWeight I ts := by
  classical
  let E (K : LinearExt P) := beforeBlockAt K z 0 ts
  have hp : (extCount P : ℝ) ≠ 0 := by exact_mod_cast (extCount_pos P).ne'
  change probEvent P E * extCount P = _
  rw [probEvent,div_mul_cancel₀ _ hp,
    card_eq_sum_card_fiberwise (fun K (_ : K ∈ univ.filter E) => prefix_feasible K z),Nat.cast_sum]
  apply sum_congr rfl
  intro I hi
  let f (A : SetExt I) := endsAt A 0 ts
  have e := pivot_rectangle_card hi E f (fun _ => True) (fun K hK => by
    simpa [E,f] using beforeBlockAt_prefix K hK ts 0)
  rw [e,Nat.cast_mul,← suffix_probability I ts hn,pivotWeight,probEvent]
  have hpos : (extCountSet P I : ℝ) ≠ 0 := by exact_mod_cast (extCount_pos {u : P // u ∈ I}).ne'
  rw [Finset.filter_true,card_univ,card_setExt (afterSet z I)]
  change ((univ.filter f).card : ℝ) * extCountSet P (afterSet z I) =
    (extCountSet P I : ℝ) * extCountSet P (afterSet z I) * (((univ.filter f).card : ℝ)/extCountSet P I)
  calc
    _ = ((((univ.filter f).card : ℝ) / extCountSet P I) * extCountSet P I) *
        extCountSet P (afterSet z I) := by rw [div_mul_cancel₀ _ hpos]
    _ = _ := (mul_assoc _ _ _).trans (mul_comm _ _)

theorem crossing_double_ending (facts : ClassicalOrderPolytopeFacts) {z w t t' : P}
    (hw : w < z) (ht : t < z) (ht' : t' < z) (htw : t ≠ w) (htw' : t' ≠ w) (hne : t ≠ t') :
    beforeBlockProb z [w,t] * beforeBlockProb z [w,t'] ≤ beforeBlockProb z [w,t,t'] := by
  classical
  have nond : ([w,t,t'] : List P).Nodup := by simp [htw.symm,htw'.symm,hne]
  have q := crossing_two_endings_fkg facts hw ht ht' htw htw'
  have casesI (I : Finset P) (hi : I ∈ feasibleBefore P z) :
      twoStepEnding w t I * twoStepEnding w t' I ≤ suffixWeight I [w,t,t'] := by
    obtain ⟨isI,pred,_⟩ := mem_feasibleBefore.mp hi
    let J := I.erase w
    have hin : t' ∈ J.erase t := mem_erase.mpr ⟨hne.symm,mem_erase.mpr ⟨htw',pred _ ht'⟩⟩
    by_cases mw : ∀ u ∈ I, w ≤ u → u = w
    · have isJ := erase_maximal_ideal isI mw
      by_cases mt : ∀ u ∈ J, t ≤ u → u = t
      · have H := lastOn_anti facts (erase_maximal_ideal isJ mt) isJ (erase_subset t J) hin
        have hl := mul_le_mul_of_nonneg_right (lastOn_le_one I w) (lastOn_nonneg J t')
        have hr := mul_le_mul_of_nonneg_left ((by simpa using hl : lastOn I w * lastOn J t' ≤ lastOn J t').trans H)
          (mul_nonneg (lastOn_nonneg I w) (lastOn_nonneg J t))
        simpa only [twoStepEnding,suffixWeight,mul_one,mul_assoc,J] using hr
      · push Not at mt
        obtain ⟨u,hu,htu,ne⟩ := mt
        have ht0 := lastOn_zero_of_nonmax hu (lt_of_le_of_ne htu ne.symm)
        change lastOn J t = 0 at ht0
        simp [twoStepEnding,suffixWeight,show lastOn (I.erase w) t = 0 from ht0]
    · push Not at mw
      obtain ⟨u,hu,hwu,ne⟩ := mw
      simp [twoStepEnding,suffixWeight,lastOn_zero_of_nonmax hu (lt_of_le_of_ne hwu ne.symm)]
  have hwgt I : 0 ≤ pivotWeight z I := by unfold pivotWeight; positivity
  have hi := sum_le_sum (s := feasibleBefore P z) (fun I hI => mul_le_mul_of_nonneg_left (casesI I hI) (hwgt I))
  simp only [mul_assoc] at q
  have comb := q.trans (mul_le_mul_of_nonneg_left hi (sum_nonneg (fun I _ => hwgt I)))
  have two (v : P) (hv : v ≠ w) : beforeBlockProb z [w,v] * extCount P =
      ∑ I ∈ feasibleBefore P z, pivotWeight z I * twoStepEnding w v I := by
    simpa only [suffixWeight,mul_one,twoStepEnding] using beforeBlock_mass z [w,v] (by simp [hv.symm])
  have b₃ := beforeBlock_mass z [w,t,t'] nond
  have b₀ := beforeBlock_mass z [] (by simp)
  have empty : beforeBlockProb z [] = 1 := by
    unfold beforeBlockProb
    exact (probEvent_congr P (E := fun K => beforeBlockAt K z 0 []) (F := fun _ => True)
      (fun K => by rw [beforeBlockAt])).trans (probEvent_true P)
  simp only [empty,one_mul,suffixWeight,mul_one] at b₀
  rw [← two t htw,← two t' htw',← b₃,← b₀] at comb
  have ep : (0 : ℝ) < extCount P := by exact_mod_cast extCount_pos P
  apply (mul_le_mul_iff_left₀ (mul_pos ep ep)).mp
  linarith

end Endings
end PosetBalance
