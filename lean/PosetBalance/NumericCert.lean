module
public import PosetBalance.SpecGate

@[expose] public section

namespace PosetBalance

open scoped BigOperators

theorem expBounds_verified : ExpBoundsStmt := by
  have h := (abs_sub_le_iff.mp
    (Real.exp_bound (x := 1) (n := 6) (by norm_num) (by decide))).1
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h
  have h₁ : Real.exp 1 < 11 / 4 := by linarith
  refine ⟨h₁, ?_⟩
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [mul_pos (sub_pos.mpr h₁) (show 0 < 11 / 4 + Real.exp 1 by positivity)]

/-- The next integer is the ceiling of the previous integer times num/den. -/
def powUpperNat (num den S : ℕ) : ℕ → ℕ
  | 0 => S
  | m + 1 => (powUpperNat num den S m * num + den - 1) / den

theorem powUpperNat_bound (num den S : ℕ) (hd : 0 < den) (hS : 0 < S) (m : ℕ) :
    ((num : ℝ) / den) ^ m ≤ (powUpperNat num den S m : ℝ) / S := by
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  induction m with
  | zero => simp [powUpperNat, hS'.ne']
  | succ m ih =>
    let t := powUpperNat num den S m
    have ceil : t * num ≤ ((t * num + den - 1) / den) * den := by
      have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((t * num + den - 1) / den))
      rw [Nat.succ_mul] at h
      omega
    have hc : (t : ℝ) * num ≤ (((t * num + den - 1) / den : ℕ) : ℝ) * den := by
      exact_mod_cast ceil
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    change ((t : ℝ) / S) * ((num : ℝ) / den) ≤ (((t * num + den - 1) / den : ℕ) : ℝ) / S
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS' hd') hS']
    nlinarith only [mul_le_mul_of_nonneg_right hc hS'.le]

/-- Small exact fractions used at grid endpoints. Comparisons are integer cross products.
The power loop below accumulates signed integer numerators with one common denominator. -/
structure MeshFrac where
  num : ℤ
  den : ℤ
  den_pos : 0 < den

namespace MeshFrac

noncomputable def val (x : MeshFrac) : ℝ := (x.num : ℝ) / x.den

theorem den_real_pos (x : MeshFrac) : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos

def reduce (n d : ℤ) (hd : 0 < d) : MeshFrac :=
  let g : ℤ := Int.gcd n d
  ⟨n / g, d / g, Int.ediv_pos_of_pos_of_dvd hd (Int.natCast_nonneg _) (Int.gcd_dvd_right n d)⟩

theorem val_reduce (n d : ℤ) (hd : 0 < d) : (reduce n d hd).val = (n : ℝ) / d := by
  let g : ℤ := Int.gcd n d
  have hgZ : (0 : ℤ) < g := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right n hd.ne')
  have hg : (g : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hgZ.ne'
  change ((n / g : ℤ) : ℝ) / ((d / g : ℤ) : ℝ) = (n : ℝ) / d
  rw [Int.cast_div (Int.gcd_dvd_left n d) hg, Int.cast_div (Int.gcd_dvd_right n d) hg,
    div_div_div_cancel_right₀ hg]

instance instOfNat (n : ℕ) : OfNat MeshFrac n := ⟨⟨n, 1, by decide⟩⟩

@[simp] theorem val_zero : (0 : MeshFrac).val = 0 := by
  change ((0 : ℤ) : ℝ) / (1 : ℤ) = 0
  simp

@[simp] theorem val_one : (1 : MeshFrac).val = 1 := by
  change ((1 : ℤ) : ℝ) / (1 : ℤ) = 1
  simp

@[simp] theorem val_ofNat (n : ℕ) [Nat.AtLeastTwo n] :
    MeshFrac.val (no_index (OfNat.ofNat n)) = (OfNat.ofNat n : ℝ) := by
  change ((n : ℤ) : ℝ) / (1 : ℤ) = (n : ℝ)
  simp

def fraction (n : ℤ) (d : ℕ) : MeshFrac :=
  if hd : 0 < d then ⟨n, d, by exact_mod_cast hd⟩ else 0

@[simp] theorem val_fraction (n : ℤ) (d : ℕ) : (fraction n d).val = (n : ℝ) / d := by
  cases d with
  | zero => simp [fraction]
  | succ d => simp [fraction, val]

instance : Add MeshFrac := ⟨fun x y =>
  reduce (x.num * y.den + y.num * x.den) (x.den * y.den) (mul_pos x.den_pos y.den_pos)⟩

instance : Sub MeshFrac := ⟨fun x y =>
  reduce (x.num * y.den - y.num * x.den) (x.den * y.den) (mul_pos x.den_pos y.den_pos)⟩

instance : Mul MeshFrac := ⟨fun x y =>
  reduce (x.num * y.num) (x.den * y.den) (mul_pos x.den_pos y.den_pos)⟩

def recip (x : MeshFrac) : MeshFrac :=
  if hp : 0 < x.num then ⟨x.den, x.num, hp⟩
  else if hn : x.num < 0 then ⟨-x.den, -x.num, neg_pos.mpr hn⟩ else 0

instance : Div MeshFrac := ⟨fun x y => x * recip y⟩

@[simp] theorem val_add (x y : MeshFrac) : (x + y).val = x.val + y.val := by
  change (reduce (x.num * y.den + y.num * x.den) _ (mul_pos x.den_pos y.den_pos)).val = _
  rw [val_reduce]
  push_cast
  unfold val
  rw [div_add_div _ _ x.den_real_pos.ne' y.den_real_pos.ne', mul_comm (y.num : ℝ) (x.den : ℝ)]

@[simp] theorem val_sub (x y : MeshFrac) : (x - y).val = x.val - y.val := by
  change (reduce (x.num * y.den - y.num * x.den) _ (mul_pos x.den_pos y.den_pos)).val = _
  rw [val_reduce]
  push_cast
  unfold val
  rw [div_sub_div _ _ x.den_real_pos.ne' y.den_real_pos.ne', mul_comm (y.num : ℝ) (x.den : ℝ)]

@[simp] theorem val_mul (x y : MeshFrac) : (x * y).val = x.val * y.val := by
  change (reduce (x.num * y.num) _ (mul_pos x.den_pos y.den_pos)).val = _
  rw [val_reduce]
  push_cast
  exact (div_mul_div_comm _ _ _ _).symm

theorem val_recip (x : MeshFrac) : (recip x).val = x.val⁻¹ := by
  by_cases hp : 0 < x.num
  · simp [recip, hp, val]
  · by_cases hn : x.num < 0
    · simp [recip, hp, hn, val]
    · have hz : x.num = 0 := by omega
      simp [recip, hz, val_zero]
      simp [val, hz]

@[simp] theorem val_div (x y : MeshFrac) : (x / y).val = x.val / y.val := by
  change (x * recip y).val = _
  rw [val_mul, val_recip, div_eq_mul_inv]

instance : LE MeshFrac := ⟨fun x y => x.num * y.den ≤ y.num * x.den⟩
instance : LT MeshFrac := ⟨fun x y => x.num * y.den < y.num * x.den⟩
instance (x y : MeshFrac) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (x.num * y.den ≤ y.num * x.den))
instance (x y : MeshFrac) : Decidable (x < y) :=
  inferInstanceAs (Decidable (x.num * y.den < y.num * x.den))

theorem le_iff (x y : MeshFrac) : x ≤ y ↔ x.val ≤ y.val := by
  change x.num * y.den ≤ y.num * x.den ↔ (x.num : ℝ) / x.den ≤ (y.num : ℝ) / y.den
  rw [div_le_div_iff₀ x.den_real_pos y.den_real_pos]
  norm_cast

theorem lt_iff (x y : MeshFrac) : x < y ↔ x.val < y.val := by
  change x.num * y.den < y.num * x.den ↔ (x.num : ℝ) / x.den < (y.num : ℝ) / y.den
  rw [div_lt_div_iff₀ x.den_real_pos y.den_real_pos]
  norm_cast

instance : Min MeshFrac := ⟨fun x y => if x ≤ y then x else y⟩
instance : Max MeshFrac := ⟨fun x y => if x ≤ y then y else x⟩

@[simp] theorem val_min (x y : MeshFrac) : (min x y).val = min x.val y.val := by
  change (if x ≤ y then x else y).val = _
  split <;> rename_i h
  · exact (min_eq_left ((le_iff x y).mp h)).symm
  · exact (min_eq_right (le_of_not_ge (fun hh => h ((le_iff x y).mpr hh)))).symm

@[simp] theorem val_max (x y : MeshFrac) : (max x y).val = max x.val y.val := by
  change (if x ≤ y then y else x).val = _
  split <;> rename_i h
  · exact (max_eq_right ((le_iff x y).mp h)).symm
  · exact (max_eq_left (le_of_not_ge (fun hh => h ((le_iff x y).mpr hh)))).symm

end MeshFrac

namespace NumericGrid

/-- Both parameters use this denominator; the smaller numerator is 28580. -/
def parameter (p : ℕ) : ℚ := (p : ℚ) / 100000

def point (n d : ℕ) : MeshFrac := MeshFrac.fraction n d

@[simp] theorem val_point (n d : ℕ) : (point n d).val = (n : ℝ) / d := by simp [point]

def coefficient (p : ℕ) : MeshFrac := point p 100000

@[simp] theorem val_coefficient (p : ℕ) : (coefficient p).val = (parameter p : ℝ) := by
  simp [coefficient, parameter]

theorem coefficient_nonneg (p : ℕ) : 0 ≤ (parameter p : ℝ) := by
  rw [← val_coefficient, coefficient, val_point]
  positivity

def negAt (p : ℕ) (s : MeshFrac) : MeshFrac := coefficient p * (s * s) / (1 - s)

@[simp] theorem val_negAt (p : ℕ) (s : MeshFrac) :
    (negAt p s).val = neg_r (parameter p) s.val := by simp [negAt, neg_r, sq]

def capAt (p : ℕ) (s : MeshFrac) : MeshFrac :=
  let a := coefficient p
  let T := a * (a / (1 - 2 * a))
  let K := 3 * a - 1 + T
  let U := (4 * a - 1) / 2
  let rebate := T * min s (U / a)
  let dmax := 4 * (K + 21 * U - 3 / 2) / 21
  max (2 + 2 * K - rebate) (2 + K + dmax)

@[simp] theorem val_capAt (p : ℕ) (s : MeshFrac) : (capAt p s).val = cap_r (parameter p) s.val := by
  simp [capAt, cap_r, rebate_r, dmax_r, forwardBudget, star_r, U_r, K_r, T_r, lam_r]

def tickDen (d : ℕ) : ℕ := 200000000 * d

/-- q is the upper power of degree m, t the upper power of degree m-2, both scaled by 1000. -/
def tick (p l d q t : ℕ) : ℤ :=
  max 0 (max (200000000 * (d : ℤ) - 2 * (d : ℤ) * (p : ℤ) * (q : ℤ))
    (100000000 * (d : ℤ) - (p : ℤ) * (t : ℤ) * (3 * (d : ℤ) - 2 * (l : ℤ))))

structure TailState where
  current : ℕ
  next : ℕ
  total : ℤ

/-- Twenty steps, retaining the last two rounded powers and their accumulated contribution. -/
def tailState (p l d : ℕ) : ℕ → TailState
  | 0 => ⟨1000, powUpperNat (2 * d - l) d 1000 1, 0⟩
  | n + 1 =>
    let z := tailState p l d n
    let q := (z.next * (2 * d - l) + d - 1) / d
    ⟨z.next, q, z.total + tick p l d q z.current⟩

theorem tailState_spec (p l d n : ℕ) :
    let power := powUpperNat (2 * d - l) d 1000
    (tailState p l d n).current = power n ∧
    (tailState p l d n).next = power (n + 1) ∧
    (tailState p l d n).total =
      ∑ j ∈ Finset.range n, tick p l d (power (j + 2)) (power j) := by
  dsimp only
  induction n with
  | zero => exact ⟨rfl, rfl, by simp [tailState]⟩
  | succ n ih =>
    obtain ⟨hc, hn, ht⟩ := ih
    have hnext := congrArg (fun z : ℕ => (z * (2 * d - l) + d - 1) / d) hn
    refine ⟨hn, hnext, ?_⟩
    rw [Finset.sum_range_succ]
    exact congrArg₂ (· + ·) ht (congrArg₂ (tick p l d) hnext hc)

def positiveAt (p l d : ℕ) : MeshFrac :=
  MeshFrac.fraction (tailState p l d 20).total (tickDen d)

def lowerAt (p l h d : ℕ) : MeshFrac := positiveAt p l d - negAt p (point h d)

theorem tick_value (p l d q t : ℕ) (hd : 0 < d) :
    (tick p l d q t : ℝ) / (tickDen d : ℝ) =
      max 0 (max (1 - (parameter p : ℝ) * ((q : ℝ) / 1000))
        (1 / 2 - (parameter p : ℝ) * ((t : ℝ) / 1000) * (3 / 2 - (point l d).val))) := by
  have hden : (0 : ℝ) ≤ (tickDen d : ℝ) := by positivity
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [tick, Int.cast_max, Int.cast_zero, ← max_div_div_right hden, zero_div]
  refine congrArg (max 0) (congrArg₂ max ?_ ?_) <;>
    (simp [tickDen, parameter]; field [hd'])

theorem sum_Icc_twenty (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 2 21, f m) = ∑ j ∈ Finset.range 20, f (j + 2) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => congrArg f (Nat.add_comm 2 j)

theorem grid_power_bound (l d : ℕ) (hd : 0 < d) (hl : l ≤ 2 * d)
    {s : ℝ} (hls : (point l d).val ≤ s) (hs : s ≤ 1) (m : ℕ) :
    (2 - s) ^ m ≤ (powUpperNat (2 * d - l) d 1000 m : ℝ) / 1000 := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hb : ((2 * d - l : ℕ) : ℝ) / d = 2 - (point l d).val := by
    rw [Nat.cast_sub hl, Nat.cast_mul, val_point]
    exact (sub_div' hd').symm
  refine le_trans ?_ (powUpperNat_bound (2 * d - l) d 1000 hd (by decide) m)
  exact pow_le_pow_left₀ (by linarith) (by rw [hb]; linarith) m

theorem neg_r_mono {a : ℚ} (ha : 0 ≤ (a : ℝ)) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t < 1) : neg_r a s ≤ neg_r a t := by
  unfold neg_r
  exact div_le_div₀ (mul_nonneg ha (sq_nonneg t))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst 2) ha)
    (sub_pos.mpr ht) (sub_le_sub_left hst 1)

theorem cap_r_antitone {a : ℚ} (hT : 0 ≤ T_r a) : Antitone (cap_r a) := by
  intro s t hst
  exact max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left (min_le_min hst le_rfl) hT) _)
    le_rfl

theorem lowerAt_sound (p l h d : ℕ) (hlh : l ≤ h) (hhd : h < d) {s : ℝ}
    (hls : (point l d).val ≤ s) (hsh : s ≤ (point h d).val) :
    (lowerAt p l h d).val ≤ F_real (parameter p) s := by
  have hd : 0 < d := Nat.zero_lt_of_lt hhd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo : 0 ≤ (point l d).val := by rw [val_point]; positivity
  have hhi : (point h d).val < 1 := by
    rw [val_point, div_lt_iff₀ hd', one_mul]
    exact_mod_cast hhd
  have hs : s ≤ 1 := (hsh.trans_lt hhi).le
  have ha := coefficient_nonneg p
  have hp := grid_power_bound l d hd (by omega : l ≤ 2 * d) hls hs
  unfold lowerAt F_real
  rw [MeshFrac.val_sub, val_negAt]
  refine sub_le_sub ?_ (neg_r_mono ha (hlo.trans hls) hsh hhi)
  rw [positiveAt, MeshFrac.val_fraction, (tailState_spec p l d 20).2.2,
    Int.cast_sum, Finset.sum_div, sum_Icc_twenty]
  apply Finset.sum_le_sum
  intro j _
  rw [tick_value p l d _ _ hd]
  simp only [Nat.add_sub_cancel]
  apply max_le_max le_rfl
  apply max_le_max
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hp (j + 2)) ha) _
  · apply sub_le_sub_left
    apply mul_le_mul (mul_le_mul_of_nonneg_left (hp j) ha) (sub_le_sub_left hls _)
    · linarith
    · exact mul_nonneg ha (div_nonneg (Nat.cast_nonneg _) (by norm_num))

def IntervalTest (p : ℕ) (lo hi lower : MeshFrac) : Prop :=
  let a := coefficient p
  3 / 50 ≤ lower ∧ (3 / 5 ≤ hi → 19 / 50 ≤ lower) ∧
    (1 / 3 ≤ hi → 1 ≤ 2 - 4 * a + lower) ∧
    capAt p lo < 3 - 4 * a + lower + a * max (1 - hi) (2 - 3 * hi)

instance (p : ℕ) (lo hi lower : MeshFrac) : Decidable (IntervalTest p lo hi lower) := by
  unfold IntervalTest
  infer_instance

theorem intervalTest_iff (p : ℕ) (lo hi lower : MeshFrac) :
    IntervalTest p lo hi lower ↔
      3 / 50 ≤ lower.val ∧ (3 / 5 ≤ hi.val → 19 / 50 ≤ lower.val) ∧
      (1 / 3 ≤ hi.val → 1 ≤ 2 - 4 * (parameter p : ℝ) + lower.val) ∧
      cap_r (parameter p) lo.val < 3 - 4 * (parameter p : ℝ) + lower.val +
        (parameter p : ℝ) * max (1 - hi.val) (2 - 3 * hi.val) := by
  simp [IntervalTest, MeshFrac.le_iff, MeshFrac.lt_iff]

def concaveLo (l h : MeshFrac) : MeshFrac := min (l * (1 - l)) (h * (1 - h))

def cellRows (p : ℕ) (l h v w : MeshFrac) : MeshFrac :=
  let a := coefficient p
  let rLo := a * (l + v)
  let rHi := a * (h + w)
  let conc := a * (concaveLo l h + concaveLo v w)
  max (6 - 41 * a / 3 + 5 * rLo / 6)
  (max (6 - 38 * a / 3 - 2 * rHi / 3)
  (max (6 - 40 * a / 3 + 2 * a * max l v / 3)
  (max (6 - 12 * a - 6 * a * min h w)
       (6 - 14 * a + (6 * rLo + conc) / 5))))

theorem val_concaveLo (l h : MeshFrac) :
    (concaveLo l h).val = min (l.val * (1 - l.val)) (h.val * (1 - h.val)) := by
  simp [concaveLo]

theorem val_cellRows (p : ℕ) (l h v w : MeshFrac) :
    (cellRows p l h v w).val = linearRows (parameter p)
      ((parameter p : ℝ) * (l.val + v.val)) ((parameter p : ℝ) * (h.val + w.val))
      (max l.val v.val) (min h.val w.val)
      ((parameter p : ℝ) * ((concaveLo l h).val + (concaveLo v w).val)) := by
  simp [cellRows, linearRows]

theorem concave_endpoint_min {l s h : ℝ} (hls : l ≤ s) (hsh : s ≤ h) :
    min (l * (1 - l)) (h * (1 - h)) ≤ s * (1 - s) := by
  rcases le_or_gt s (1 / 2) with hs | hs
  · apply (min_le_left _ _).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr hls) (show 0 ≤ 1 - s - l by linarith)]
  · apply (min_le_right _ _).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsh) (show 0 ≤ h + s - 1 by linarith)]

theorem linearRows_mono {a l l' h h' x x' y y' c c' : ℝ} (ha : 0 ≤ a)
    (hl : l ≤ l') (hh : h' ≤ h) (hx : x ≤ x') (hy : y' ≤ y) (hc : c ≤ c') :
    linearRows a l h x y c ≤ linearRows a l' h' x' y' c' := by
  unfold linearRows
  refine max_le_max (by linarith only [hl]) (max_le_max (by linarith only [hh])
    (max_le_max ?_ (max_le_max ?_ (by linarith only [hl, hc]))))
  · linarith only [mul_le_mul_of_nonneg_left hx ha]
  · linarith only [mul_le_mul_of_nonneg_left hy ha]

theorem cellRows_le (p : ℕ) (l h v w : MeshFrac) {s t : ℝ}
    (hls : l.val ≤ s) (hsh : s ≤ h.val) (hvt : v.val ≤ t) (htw : t ≤ w.val) :
    (cellRows p l h v w).val ≤ linearC (parameter p) s t := by
  rw [val_cellRows]
  unfold linearC
  have ha := coefficient_nonneg p
  apply linearRows_mono ha
  · exact mul_le_mul_of_nonneg_left (add_le_add hls hvt) ha
  · exact mul_le_mul_of_nonneg_left (add_le_add hsh htw) ha
  · exact max_le_max hls hvt
  · exact min_le_min hsh htw
  · rw [val_concaveLo, val_concaveLo]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (concave_endpoint_min hls hsh) (concave_endpoint_min hvt htw)) ha

def CellTest (p : ℕ) (l h v w lower₁ lower₂ : MeshFrac) : Prop :=
  capAt p l < max (4 - 8 * coefficient p + lower₁ + lower₂)
    (cellRows p l h v w - negAt p h - negAt p w)

instance (p : ℕ) (l h v w lower₁ lower₂ : MeshFrac) :
    Decidable (CellTest p l h v w lower₁ lower₂) := by
  unfold CellTest
  infer_instance

theorem cellTest_iff (p : ℕ) (l h v w lower₁ lower₂ : MeshFrac) :
    CellTest p l h v w lower₁ lower₂ ↔
    cap_r (parameter p) l.val < max (4 - 8 * (parameter p : ℝ) + lower₁.val + lower₂.val)
      ((cellRows p l h v w).val - neg_r (parameter p) h.val - neg_r (parameter p) w.val) := by
  simp [CellTest, MeshFrac.lt_iff]

end NumericGrid

export NumericGrid (neg_r_mono cap_r_antitone concave_endpoint_min)

open NumericGrid

def checkIntervalNat (p i : ℕ) : Bool :=
  decide (IntervalTest p (point i 1000) (point (i + 1) 1000) (lowerAt p i (i + 1) 1000))

def checkAll900Nat (p : ℕ) : Bool := (List.range 900).all (checkIntervalNat p)

def checkCellNat (p i j : ℕ) : Bool :=
  let l := 3 * i
  let h := 3 * (i + 1)
  let v := 3 * j
  let w := 3 * (j + 1)
  decide (CellTest p (point l 80) (point h 80) (point v 80) (point w 80)
    (lowerAt p l h 80) (lowerAt p v w 80))

def checkAll256Nat (p : ℕ) : Bool :=
  (List.range 16).all (fun i => (List.range 16).all (checkCellNat p i))

theorem checkIntervalNat_sound (p i : ℕ) (hi : i < 900) (hT : 0 ≤ T_r (parameter p))
    (checked : checkIntervalNat p i = true) {s : ℝ}
    (hls : (point i 1000).val ≤ s) (hsh : s ≤ (point (i + 1) 1000).val) :
    IntervalBounds (parameter p) s := by
  have raw := (intervalTest_iff p (point i 1000) (point (i + 1) 1000)
    (lowerAt p i (i + 1) 1000)).mp (of_decide_eq_true checked)
  obtain ⟨basic, large, third, mixed⟩ := raw
  have hF := lowerAt_sound p i (i + 1) 1000 (by omega) (by omega) hls hsh
  refine ⟨basic.trans hF, fun hs => (large (hs.trans hsh)).trans hF,
    fun hs => (third (hs.trans hsh)).trans (add_le_add le_rfl hF), ?_⟩
  have hm : max (1 - (point (i + 1) 1000).val) (2 - 3 * (point (i + 1) 1000).val) ≤
      max (1 - s) (2 - 3 * s) := max_le_max (by linarith) (by linarith)
  exact (cap_r_antitone hT hls).trans_lt (mixed.trans_le
    (add_le_add (add_le_add le_rfl hF) (mul_le_mul_of_nonneg_left hm (coefficient_nonneg p))))

theorem checkCellNat_sound (p i j : ℕ) (hi : i < 16) (hj : j < 16)
    (hT : 0 ≤ T_r (parameter p)) (checked : checkCellNat p i j = true) {s t : ℝ}
    (hls : (point (3 * i) 80).val ≤ s) (hsh : s ≤ (point (3 * (i + 1)) 80).val)
    (hvt : (point (3 * j) 80).val ≤ t) (htw : t ≤ (point (3 * (j + 1)) 80).val) :
    CaseCBound (parameter p) s t := by
  have raw := (cellTest_iff p (point (3 * i) 80) (point (3 * (i + 1)) 80)
    (point (3 * j) 80) (point (3 * (j + 1)) 80)
    (lowerAt p (3 * i) (3 * (i + 1)) 80) (lowerAt p (3 * j) (3 * (j + 1)) 80)).mp
    (of_decide_eq_true checked)
  have f₁ := lowerAt_sound p (3 * i) (3 * (i + 1)) 80 (by omega) (by omega) hls hsh
  have f₂ := lowerAt_sound p (3 * j) (3 * (j + 1)) 80 (by omega) (by omega) hvt htw
  have endpoints (k : ℕ) (hk : k < 16) :
      0 ≤ (point (3 * k) 80).val ∧ (point (3 * (k + 1)) 80).val < 1 := by
    have hn : 3 * (k + 1) < 80 := by omega
    constructor
    · rw [val_point]; positivity
    · rw [val_point, div_lt_iff₀ (by norm_num), one_mul]
      exact_mod_cast hn
  have a₀ := coefficient_nonneg p
  have n₁ := neg_r_mono a₀ ((endpoints i hi).1.trans hls) hsh (endpoints i hi).2
  have n₂ := neg_r_mono a₀ ((endpoints j hj).1.trans hvt) htw (endpoints j hj).2
  have rows := cellRows_le p _ _ _ _ hls hsh hvt htw
  exact (cap_r_antitone hT hls).trans_lt (raw.trans_le
    (max_le_max (add_le_add (add_le_add le_rfl f₁) f₂) (sub_le_sub (sub_le_sub rows n₁) n₂)))

theorem interval_cover {s : ℝ} (hs : 0 ≤ s) (ht : s < 9 / 10) :
    ∃ i : ℕ, i < 900 ∧ (point i 1000).val ≤ s ∧ s ≤ (point (i + 1) 1000).val := by
  let i := ⌊1000 * s⌋₊
  have hx : 0 ≤ 1000 * s := by linarith
  have hl : (i : ℝ) ≤ 1000 * s := Nat.floor_le hx
  have hu : 1000 * s < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨i, (Nat.floor_lt hx).mpr (by push_cast; linarith), ?_, ?_⟩
  · rw [val_point]
    linarith
  · rw [val_point, Nat.cast_add_one]
    linarith

theorem cell_cover {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 3 / 5) :
    ∃ i : ℕ, i < 16 ∧ (point (3 * i) 80).val ≤ s ∧ s ≤ (point (3 * (i + 1)) 80).val := by
  let k := ⌊80 * s / 3⌋₊
  have hl : (k : ℝ) ≤ 80 * s / 3 := Nat.floor_le (by positivity)
  have hu : 80 * s / 3 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmin : ((min 15 k : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast min_le_right 15 k
  refine ⟨min 15 k, Nat.lt_succ_of_le (min_le_left _ _), ?_, ?_⟩
  · rw [val_point, Nat.cast_mul]
    linarith
  · by_cases hk : k ≤ 15
    · rw [min_eq_right hk, val_point, Nat.cast_mul, Nat.cast_add_one]
      push_cast
      linarith
    · rw [min_eq_left (by omega : 15 ≤ k)]
      exact ht.trans_eq (by norm_num [val_point])

section FiniteChecks

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem grid_1429 : checkAll900Nat 28580 = true ∧ checkAll256Nat 28580 = true := by decide
theorem grid_28581 : checkAll900Nat 28581 = true ∧ checkAll256Nat 28581 = true := by decide

end FiniteChecks

theorem numericCert_of_checks (p : ℕ) (sc : ScalarCertStmt (parameter p))
    (cI : CheckCrossingStmt (parameter p) (k_r (parameter p)) (lam_r (parameter p))
      (lam_r (parameter p)) (U_r (parameter p)) (u0_r (parameter p)))
    (cII : CheckCrossingStmt (parameter p) (dmax_r (parameter p)) 0
      (lam_r (parameter p)) (U_r (parameter p)) (u0_r (parameter p)))
    (checks : checkAll900Nat p = true ∧ checkAll256Nat p = true) : NumericCertStmt (parameter p) := by
  have ha := coefficient_nonneg p
  have hlt : (parameter p : ℝ) < 1 / 3 := by
    have hq : parameter p < 1 / 3 := sc.parameter.2
    have hq' : ((parameter p : ℚ) : ℝ) < ((1 / 3 : ℚ) : ℝ) := by exact_mod_cast hq
    simpa using hq'
  have hT : 0 ≤ T_r (parameter p) := by
    unfold T_r lam_r
    exact mul_nonneg ha (div_nonneg ha (by linarith))
  refine ⟨sc, cI, cII, ?_, ?_⟩
  · rintro s ⟨hs, ht⟩
    obtain ⟨i, hi, hlo, hhi⟩ := interval_cover hs ht
    have hall : (List.range 900).all (checkIntervalNat p) = true := checks.1
    exact checkIntervalNat_sound p i hi hT
      (List.all_eq_true.mp hall i (List.mem_range.mpr hi)) hlo hhi
  · rintro s t ⟨hs, hs', ht, ht'⟩
    obtain ⟨i, hi, hlo, hhi⟩ := cell_cover hs hs'
    obtain ⟨j, hj, hv, hw⟩ := cell_cover ht ht'
    have hall : (List.range 16).all (fun i => (List.range 16).all (checkCellNat p i)) = true :=
      checks.2
    have row := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
    exact checkCellNat_sound p i j hi hj hT (List.all_eq_true.mp row j (List.mem_range.mpr hj))
      hlo hhi hv hw

section ScalarChecks

set_option maxHeartbeats 2000000

local macro "scalar_arithmetic" : tactic => `(tactic|
  norm_num [parameter, CheckCrossingStmt, cap_r, dmax_r, forwardBudget, rebate_r, neg_r,
    k_r, u0_r, star_r, U_r, K_r, T_r, lam_r, min_def, max_def])

local macro "verify_scalars" : tactic => `(tactic|
  constructor <;> first
    | (intro s t hs ht; rcases hs with hs | hs <;> rcases ht with ht | ht | ht <;>
        rw [hs, ht] <;> scalar_arithmetic)
    | scalar_arithmetic)

theorem numericCert_1429 : NumericCertStmt (1429 / 5000) := by
  rw [← show parameter 28580 = 1429 / 5000 by norm_num [parameter]]
  apply numericCert_of_checks 28580
  · verify_scalars
  · scalar_arithmetic
  · scalar_arithmetic
  · exact grid_1429

theorem numericCert_28581 : NumericCertStmt (28581 / 100000) := by
  rw [← show parameter 28581 = 28581 / 100000 by norm_num [parameter]]
  apply numericCert_of_checks 28581
  · verify_scalars
  · scalar_arithmetic
  · scalar_arithmetic
  · exact grid_28581

end ScalarChecks

theorem twoSevenths_lt_28581 : (2 : ℚ) / 7 < 28581 / 100000 := numericCert_28581.parameter.1
theorem bound28581_lt_oneThird : (28581 : ℚ) / 100000 < 1 / 3 := numericCert_28581.parameter.2

namespace CheckCrossingStmt

variable {a : ℚ} {offset mu lam center cutoff : ℝ}
  (cert : CheckCrossingStmt a offset mu lam center cutoff)

include cert

theorem span_lt_four : 3 + offset + mu * center + 4 * center < 4 := cert.1

theorem budget_pos : 0 < offset + 21 * center - 3 / 2 := cert.2.1

theorem witness_bounds :
    let budget := offset + 21 * center - 3 / 2
    let uLow := center - budget / (17 - mu)
    let ratioHigh := uLow / (uLow - budget)
    let betaLow := uLow - budget / (5 - ratioHigh)
    budget < uLow ∧ ratioHigh < 4 ∧ 0 < betaLow ∧
      2 * lam / (2 * lam + 1) ≤ 1 - (budget + cutoff - center) / betaLow ∧
      0 < 2 * lam / (2 * lam + 1) := by
  obtain ⟨_, _, _, _, hu, hr, hb, hw, hp, _⟩ := cert
  exact ⟨hu, hr, hb, hw, hp⟩

theorem margin : (a : ℝ) < 5 * (2 * center - cutoff - (offset + 21 * center - 3 / 2)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hm⟩ := cert
  exact sub_pos.mp hm

end CheckCrossingStmt

namespace NumericCertStmt

variable {a : ℚ} (cert : NumericCertStmt a) {s t : ℝ}

include cert

theorem F_basic (hs : 0 ≤ s ∧ s < 9 / 10) : 3 / 50 ≤ F_real a s :=
  (cert.intervals s hs).1

theorem F_large (hs : 0 ≤ s ∧ s < 9 / 10) (h : 3 / 5 ≤ s) : 19 / 50 ≤ F_real a s :=
  (cert.intervals s hs).2.1 h

theorem F_third (hs : 0 ≤ s ∧ s < 9 / 10) (h : 1 / 3 ≤ s) :
    1 ≤ 2 - 4 * (a : ℝ) + F_real a s := (cert.intervals s hs).2.2.1 h

theorem mixed_window (hs : 0 ≤ s ∧ s < 9 / 10) :
    cap_r a s < 3 - 4 * (a : ℝ) + F_real a s + (a : ℝ) * max (1 - s) (2 - 3 * s) :=
  (cert.intervals s hs).2.2.2

theorem caseC_alternative (h : 0 ≤ s ∧ s ≤ 3 / 5 ∧ 0 ≤ t ∧ t ≤ 3 / 5) :
    cap_r a s < 4 - 8 * (a : ℝ) + F_real a s + F_real a t ∨
    cap_r a s < linearC a s t - neg_r a s - neg_r a t :=
  lt_max_iff.mp (cert.caseC s t h)

end NumericCertStmt
end PosetBalance
