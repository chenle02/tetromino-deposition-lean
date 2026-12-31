/-
Le Chen. T4 of the short route, twelfth part: short exits. Leaving the bottom at the column k
gains at most a sum of k + 1 bottom edges less a sum of k independent increments along the top
row of a second stationary model on the rotated weights. Both sums are controlled by the
maximal inequality, for all k at once. No joint law of the two models is needed: the second
one is used only for an event of the weights.
-/
module

public import TetrominoDeposition.Goe.GeoTail.Top
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Goe.GeoTail

variable {m n : ℕ}

/-! ### The maximal inequality for the first terms -/

/-- The maximal inequality for the first p of q variables. -/
theorem walk_first {s x : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 9 / 10) (hx : |x| ≤ 1 / 40) {p q : ℕ}
    (pq : p ≤ q) (t : ℝ) :
    Measure.pi (fun _ : Fin q => geo s)
        {y | ∃ j ≤ p, t ≤ x * (partSum y j - j * mean s)} ≤
      ENNReal.ofReal (Real.exp (200 * p * x ^ 2 - t)) := by
  have : IsProbabilityMeasure (geo s) := geo_prob s0 (by linarith)
  have ind : iIndepFun (fun (i : Fin q) (y : Fin q → ℕ) => y i) (Measure.pi fun _ => geo s) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have cut : (Measure.pi fun _ : Fin q => geo s).map (fun y (i : Fin p) => y (Fin.castLE pq i)) =
      Measure.pi fun _ : Fin p => geo s :=
    map_eq_pi (Y := fun (i : Fin p) (y : Fin q → ℕ) => y (Fin.castLE pq i))
      (ind.precomp (Fin.castLE_injective pq))
      fun i => (measurePreserving_eval (fun _ : Fin q => geo s) (Fin.castLE pq i)).hasLaw
  refine le_trans ?_ (walk_max s0 s1 hx p t)
  rw [← cut, Measure.map_apply (measurable_of_countable _) (to_countable _).measurableSet]
  refine measure_mono ?_
  rintro y ⟨j, hj, h⟩
  refine ⟨j, hj, h.trans (le_of_eq ?_)⟩
  have e : partSum (fun i : Fin p => y (Fin.castLE pq i)) j = partSum y j :=
    Finset.sum_congr rfl fun i hi => by
      have ip : i < p := (Finset.mem_range.1 hi).trans_le hj
      rw [dite_eq_left ip, dite_eq_left (ip.trans_le pq)]
      rfl
  rw [e]

/-- The sum of the bottom edges as a partial sum. -/
lemma bottom_sum (x : Slot m n → ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    partSum (fun k : Fin (m + 1) => x (bot k)) j =
      ((∑ i ∈ Finset.range j, x (bot i) : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun i hi => dite_eq_left ((Finset.mem_range.1 hi).trans_le hj)

/-- The bottom edges are independent. -/
lemma bottom_law {a b s : ℝ} (ha : 0 ≤ a ∧ a < 1) (hb : 0 ≤ b ∧ b < 1) (hs : 0 ≤ s ∧ s < 1) :
    (model m n a b s).map (fun x (k : Fin (m + 1)) => x (bot k)) = Measure.pi fun _ => geo a := by
  have pr (l : Slot m n) : IsProbabilityMeasure (geo (ratio a b s l)) := by
    rcases l with l | l | l
    exacts [geo_prob ha.1 ha.2, geo_prob hb.1 hb.2, geo_prob hs.1 hs.2]
  have : IsProbabilityMeasure (model m n a b s) := by unfold model; infer_instance
  have ind : iIndepFun (fun (l : Slot m n) (x : Slot m n → ℕ) => x l) (model m n a b s) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have inj : Function.Injective fun k : Fin (m + 1) => (bot k : Slot m n) := by
    intro i j h
    have h' : Fin.ofNat (m + 1) i = Fin.ofNat (m + 1) j := by simpa [bot] using h
    exact Fin.ext ((ofNat_inj (Nat.le_of_lt_succ i.is_lt) (Nat.le_of_lt_succ j.is_lt)).1 h')
  exact map_eq_pi (Y := fun (k : Fin (m + 1)) (x : Slot m n → ℕ) => x (bot k))
    (ind.precomp inj) fun k =>
      (measurePreserving_eval (fun l => geo (ratio a b s l)) (bot k)).hasLaw

/-! ### The rotated weights -/

/-- The cells of a finite array. -/
def seenBox (v : Fin (m + 1) × Fin (n + 1) → ℕ) (p q : ℕ) : ℕ :=
  v (Fin.ofNat (m + 1) p, Fin.ofNat (n + 1) q)

/-- The array after a half turn. -/
def rotate (v : Fin (m + 1) × Fin (n + 1) → ℕ) (c : Fin (m + 1) × Fin (n + 1)) : ℕ :=
  v (c.1.rev, c.2.rev)

/-- The half turn preserves the law of independent weights. -/
lemma rotate_law {s : ℝ} (s0 : 0 ≤ s) (s1 : s < 1) :
    (Measure.pi fun _ : Fin (m + 1) × Fin (n + 1) => geo s).map rotate =
      Measure.pi fun _ => geo s := by
  have : IsProbabilityMeasure (geo s) := geo_prob s0 s1
  have ind : iIndepFun (fun c (v : Fin (m + 1) × Fin (n + 1) → ℕ) => v c)
      (Measure.pi fun _ => geo s) := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have inj : Function.Injective fun c : Fin (m + 1) × Fin (n + 1) => (c.1.rev, c.2.rev) := by
    rintro ⟨i, j⟩ ⟨k, l⟩ h
    simp only [Prod.mk.injEq, Fin.rev_inj] at h
    exact Prod.ext h.1 h.2
  exact map_eq_pi
    (Y := fun (c : Fin (m + 1) × Fin (n + 1)) (v : Fin (m + 1) × Fin (n + 1) → ℕ) =>
      v (c.1.rev, c.2.rev))
    (ind.precomp inj)
    fun c => (measurePreserving_eval (fun _ => geo s) (c.1.rev, c.2.rev)).hasLaw

lemma rotate_seen (v : Fin (m + 1) × Fin (n + 1) → ℕ) {a b : ℕ} (ha : a ≤ m) (hb : b ≤ n) :
    rev (m + 1) (n + 1) (seenBox (rotate v)) a b = seenBox v a b := by
  simp only [rev, seenBox, rotate]
  congr 1
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · simp only [Fin.val_rev, Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha)]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [Fin.val_rev, Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hb)]
    rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- The growth from the column k, in terms of the rotated array. -/
lemma rotate_grow (v : Fin (m + 1) × Fin (n + 1) → ℕ) {k : ℕ} (hk : k ≤ m) :
    grow (shift k (seenBox (rotate v))) (m + 1 - k) (n + 1) =
      grow (seenBox v) (m + 1 - k) (n + 1) := by
  rw [shift_rev _ m n k hk]
  exact grow_congr (m := m) (n := n) (fun a b ha hb => rotate_seen v ha hb) _ _
    (Nat.sub_le _ _) le_rfl

/-! ### The loss from a later start -/

/-- Some growth from a column k ≤ K is too large, against a slope c per column and a room t. -/
def LateGain (K : ℕ) (c t : ℝ) (w : ℕ → ℕ → ℕ) : Prop := ∃ k ≤ K,
  (grow w (m + 1) (n + 1) : ℝ) + t < grow (shift k w) (m + 1 - k) (n + 1) + k * c

/-- **The loss.** For the weights alone: a start from the column k ≤ K loses k times the mean of
the stationary increment, up to t, unless the second model starts along its bottom or its walk
along the top row is too small. -/
theorem late_gain {a b x t : ℝ} {K : ℕ} (hK : K ≤ m) (ha : 0 < a) (a1 : a ≤ 9 / 10)
    (hb : 0 < b ∧ b < 1) (x0 : 0 < x) (x1 : x ≤ 1 / 40) :
    (Measure.pi fun _ : Fin (m + 1) × Fin (n + 1) => geo (a * b))
        {v | LateGain (m := m) (n := n) K (mean a) t (seenBox v)} ≤
      model m n a b (a * b) {y | height (noBot y) (m + 1) (n + 1) ≤
        height (noLeft y) (m + 1) (n + 1)} +
      ENNReal.ofReal (Real.exp (200 * K * x ^ 2 - x * t)) := by
  have a1' : a < 1 := by linarith
  have s0 : 0 < a * b := mul_pos ha hb.1
  have s1 : a * b < 1 := by nlinarith [hb.1, hb.2]
  have mt : Measurable fun (y : Slot m n → ℕ) (k : Fin (m + 1)) => top y (m - k) :=
    measurable_of_countable _
  have mc : Measurable fun (y : Slot m n → ℕ) (c : Fin (m + 1) × Fin (n + 1)) =>
      y (.inr (.inr c)) := measurable_of_countable _
  have mr : Measurable (rotate : (Fin (m + 1) × Fin (n + 1) → ℕ) → _) := measurable_of_countable _
  have walk := walk_first ha.le a1 (x := -x) (by rw [abs_neg, abs_of_pos x0]; exact x1)
    (p := K) (q := m + 1) (by omega) (x * t)
  rw [← top_law (m := m) (n := n) ⟨ha, a1'⟩ hb, Measure.map_apply mt (to_countable _).measurableSet,
    neg_sq] at walk
  rw [← rotate_law (m := m) (n := n) s0.le s1, Measure.map_apply mr (to_countable _).measurableSet,
    ← cells_law (m := m) (n := n) ha.le a1' hb.1.le hb.2 s0.le s1,
    Measure.map_apply mc (to_countable _).measurableSet]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add le_rfl walk))
  rintro y ⟨k, hk, h⟩
  by_cases f : height (noBot y) (m + 1) (n + 1) ≤ height (noLeft y) (m + 1) (n + 1)
  · exact Or.inl f
  refine Or.inr ⟨k, hk, ?_⟩
  have km : k ≤ m := hk.trans hK
  set v : Fin (m + 1) × Fin (n + 1) → ℕ := fun c => y (.inr (.inr c))
  have ev : seenBox v = cellsOf y := rfl
  have g0 := rotate_grow v (k := 0) (Nat.zero_le m)
  have gk := rotate_grow v km
  rw [ev] at g0 gk
  have e0 : shift 0 (seenBox (rotate v)) = seenBox (rotate v) := by funext p q; simp [shift]
  rw [e0, Nat.sub_zero] at g0
  have g := gain_le y (m + 1 - k) k (n + 1) (by
    rw [Nat.sub_add_cancel (by omega)]; exact (not_le.1 f).le)
  rw [Nat.sub_add_cancel (by omega)] at g
  have l := last_sum y k (by omega)
  have key : grow (cellsOf y) (m + 1 - k) (n + 1) + ∑ i ∈ Finset.range k, top y (m - i) ≤
      grow (cellsOf y) (m + 1) (n + 1) := by omega
  have p : partSum (fun i : Fin (m + 1) => top y (m - i)) k =
      ((∑ i ∈ Finset.range k, top y (m - i) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i hi =>
      dite_eq_left ((Finset.mem_range.1 hi).trans_le (by omega))
  have key' : (grow (cellsOf y) (m + 1 - k) (n + 1) : ℝ) +
      ((∑ i ∈ Finset.range k, top y (m - i) : ℕ) : ℝ) ≤ grow (cellsOf y) (m + 1) (n + 1) := by
    exact_mod_cast key
  change (grow (seenBox (rotate v)) (m + 1) (n + 1) : ℝ) + t <
    grow (shift k (seenBox (rotate v))) (m + 1 - k) (n + 1) + k * mean a at h
  rw [g0, gk] at h
  rw [p]
  have := mul_le_mul_of_nonneg_left (by linarith : t ≤
    k * mean a - ((∑ i ∈ Finset.range k, top y (m - i) : ℕ) : ℝ)) x0.le
  linarith

/-! ### Short exits -/

/-- Some exit at a column k ≤ K gains more than R over the growth of the full rectangle. -/
def ShortGain (K : ℕ) (R : ℝ) (y : Slot m n → ℕ) : Prop := ∃ k ≤ K,
  (grow (cellsOf y) (m + 1) (n + 1) : ℝ) + R <
    ((∑ i ∈ Finset.range (k + 1), y (bot i) : ℕ) : ℝ) +
      grow (shift k (cellsOf y)) (m + 1 - k) (n + 1)

/-- **Short exits.** The bottom ratio is c; the second stationary model has the ratios a and b. -/
theorem short_gain {a b c d x t R : ℝ} {K : ℕ} (hK : K ≤ m) (ha : 0 < a) (a1 : a ≤ 9 / 10)
    (hb : 0 < b ∧ b < 1) (hc : 0 < c) (c1 : c ≤ 9 / 10) (hd : 0 ≤ d ∧ d < 1) (x0 : 0 < x)
    (x1 : x ≤ 1 / 40) (hR : ∀ k ≤ K, (k + 1) * mean c - k * mean a + 2 * t ≤ R) :
    model m n c d (a * b) {y | ShortGain K R y} ≤
      model m n a b (a * b) {y | height (noBot y) (m + 1) (n + 1) ≤
        height (noLeft y) (m + 1) (n + 1)} +
      2 * ENNReal.ofReal (Real.exp (200 * (K + 1) * x ^ 2 - x * t)) := by
  have s0 : 0 < a * b := mul_pos ha hb.1
  have s1 : a * b < 1 := by nlinarith [hb.1, hb.2]
  have late := late_gain (n := n) (t := t) hK ha a1 hb x0 x1
  rw [← cells_law (m := m) (n := n) hc.le (by linarith) hd.1 hd.2 s0.le s1,
    Measure.map_apply (measurable_of_countable _) (to_countable _).measurableSet] at late
  have walk := walk_first hc.le c1 (x := x) (by rwa [abs_of_pos x0]) (p := K + 1) (q := m + 1)
    (by omega) (x * t)
  rw [← bottom_law (m := m) (n := n) ⟨hc.le, by linarith⟩ hd ⟨s0.le, s1⟩,
    Measure.map_apply (measurable_of_countable _) (to_countable _).measurableSet] at walk
  have grow_exp : ENNReal.ofReal (Real.exp (200 * K * x ^ 2 - x * t)) ≤
      ENNReal.ofReal (Real.exp (200 * (K + 1) * x ^ 2 - x * t)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [sq_nonneg x]))
  push_cast at walk
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add (late.trans (add_le_add le_rfl grow_exp)) walk).trans_eq (by ring)))
  rintro y ⟨k, hk, h⟩
  by_cases g : LateGain (m := m) (n := n) K (mean a) t (cellsOf y)
  · exact Or.inl g
  refine Or.inr ⟨k + 1, by omega, ?_⟩
  have g' := not_lt.1 fun e => g ⟨k, hk, e⟩
  rw [bottom_sum y (by omega)]
  refine mul_le_mul_of_nonneg_left ?_ x0.le
  have := hR k hk
  push_cast at h ⊢
  linarith

end TetrominoDeposition.Goe.GeoTail
