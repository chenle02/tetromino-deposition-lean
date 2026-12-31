/-
Le Chen. Continuous paths from small dyadic increments, a deterministic lemma.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section
noncomputable section

open Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

/-- The dyadic point k / 2ⁿ. -/
def dyad (n k : ℕ) : ℝ≥0 := k / 2 ^ n

/-- The largest point of level n which is at most t. -/
def dyadFloor (n : ℕ) (t : ℝ≥0) : ℝ≥0 := dyad n ⌊t * 2 ^ n⌋₊

/-- On every bounded interval the increments of level n are at most (9/10)ⁿ in the end. -/
def SmallSteps (y : ℝ≥0 → ℝ) : Prop :=
  ∀ N : ℕ, ∀ᶠ n in atTop, ∀ k < N * 2 ^ n, |y (dyad n (k + 1)) - y (dyad n k)| ≤ (9 / 10) ^ n

lemma dyad_double (n k : ℕ) : dyad (n + 1) (2 * k) = dyad n k := by
  unfold dyad
  push_cast
  rw [pow_succ]
  field_simp

lemma dyadFloor_zero (n : ℕ) : dyadFloor n 0 = 0 := by simp [dyadFloor, dyad]

lemma dyadFloor_le (n : ℕ) (t : ℝ≥0) : dyadFloor n t ≤ t := by
  unfold dyadFloor dyad
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le zero_le

lemma lt_dyadFloor (n : ℕ) (t : ℝ≥0) : t < dyadFloor n t + 1 / 2 ^ n := by
  unfold dyadFloor dyad
  rw [← add_div, lt_div_iff₀ (by positivity)]
  exact Nat.lt_floor_add_one _

lemma floor_lt {N n : ℕ} {t : ℝ≥0} (ht : t < N) : ⌊t * 2 ^ n⌋₊ < N * 2 ^ n := by
  rw [Nat.floor_lt zero_le]
  push_cast
  gcongr

/-- The floor of the next level is the same point or the next point of the next level. -/
lemma floor_next (n : ℕ) (t : ℝ≥0) :
    ⌊t * 2 ^ (n + 1)⌋₊ = 2 * ⌊t * 2 ^ n⌋₊ ∨ ⌊t * 2 ^ (n + 1)⌋₊ = 2 * ⌊t * 2 ^ n⌋₊ + 1 := by
  have e : t * 2 ^ (n + 1) = t * 2 ^ n * 2 := by ring
  have a := Nat.floor_le (zero_le (a := t * 2 ^ n))
  have b := Nat.lt_floor_add_one (t * 2 ^ n)
  have l : 2 * ⌊t * 2 ^ n⌋₊ ≤ ⌊t * 2 ^ (n + 1)⌋₊ := by
    apply Nat.le_floor
    push_cast
    rw [e, mul_comm]
    gcongr
  have u : ⌊t * 2 ^ (n + 1)⌋₊ < 2 * ⌊t * 2 ^ n⌋₊ + 2 := by
    rw [Nat.floor_lt zero_le, e]
    push_cast
    calc t * 2 ^ n * 2 < (⌊t * 2 ^ n⌋₊ + 1) * 2 := by gcongr
      _ = _ := by ring
  omega

lemma step_next {y : ℝ≥0 → ℝ} {N n : ℕ} {t : ℝ≥0} (ht : t < N)
    (h : ∀ k < N * 2 ^ (n + 1),
      |y (dyad (n + 1) (k + 1)) - y (dyad (n + 1) k)| ≤ (9 / 10) ^ (n + 1)) :
    dist (y (dyadFloor n t)) (y (dyadFloor (n + 1) t)) ≤ (9 / 10) ^ n := by
  have p : (0 : ℝ) ≤ (9 / 10) ^ n := by positivity
  unfold dyadFloor
  rcases floor_next n t with e | e
  · rw [e, dyad_double, dist_self]
    exact p
  · have hk := h (2 * ⌊t * 2 ^ n⌋₊) (by have := floor_lt (n := n + 1) ht; omega)
    rw [e, ← dyad_double n, dist_comm, Real.dist_eq]
    refine hk.trans ?_
    rw [pow_succ]
    linarith

lemma step_near {y : ℝ≥0 → ℝ} {N n : ℕ} {s t : ℝ≥0} (hs : s ≤ t) (ht : t < N)
    (d : t < s + 1 / 2 ^ n)
    (h : ∀ k < N * 2 ^ n, |y (dyad n (k + 1)) - y (dyad n k)| ≤ (9 / 10) ^ n) :
    dist (y (dyadFloor n s)) (y (dyadFloor n t)) ≤ (9 / 10) ^ n := by
  have l : ⌊s * 2 ^ n⌋₊ ≤ ⌊t * 2 ^ n⌋₊ := Nat.floor_mono (by gcongr)
  have u : ⌊t * 2 ^ n⌋₊ < ⌊s * 2 ^ n⌋₊ + 2 := by
    rw [Nat.floor_lt zero_le]
    have b := Nat.lt_floor_add_one (s * 2 ^ n)
    push_cast
    calc t * 2 ^ n < (s + 1 / 2 ^ n) * 2 ^ n := by gcongr
      _ = s * 2 ^ n + 1 := by field_simp
      _ < ⌊s * 2 ^ n⌋₊ + 1 + 1 := by gcongr
      _ = _ := by ring
  unfold dyadFloor
  obtain e | e : ⌊t * 2 ^ n⌋₊ = ⌊s * 2 ^ n⌋₊ ∨ ⌊t * 2 ^ n⌋₊ = ⌊s * 2 ^ n⌋₊ + 1 := by omega
  · rw [e, dist_self]
    positivity
  · rw [e, dist_comm, Real.dist_eq]
    exact h _ (by have := floor_lt (n := n) ht; omega)

/-- Small dyadic increments give a continuous path, the limit of the values at dyadic floors. -/
theorem exists_continuous_limit {y : ℝ≥0 → ℝ} (h : SmallSteps y) :
    ∃ w : ℝ≥0 → ℝ, Continuous w ∧
      ∀ t, Tendsto (fun n => y (dyadFloor n t)) atTop (𝓝 (w t)) := by
  have q : (9 / 10 : ℝ) < 1 := by norm_num
  have tail (N : ℕ) : ∃ m, ∀ n ≥ m, ∀ t : ℝ≥0, t < N → ∀ j,
      dist (y (dyadFloor (n + j) t)) (y (dyadFloor (n + (j + 1)) t)) ≤
        (9 / 10) ^ n * (9 / 10) ^ j := by
    obtain ⟨m, hm⟩ := eventually_atTop.1 (h N)
    refine ⟨m, fun n hn t ht j => ?_⟩
    rw [← pow_add]
    exact step_next ht (hm (n + j + 1) (by omega))
  have lim (t : ℝ≥0) : ∃ a, Tendsto (fun n => y (dyadFloor n t)) atTop (𝓝 a) := by
    obtain ⟨N, hN⟩ := exists_nat_gt t
    obtain ⟨m, hm⟩ := tail N
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric _ _ q (hm m le_rfl t hN))
    refine ⟨a, (tendsto_add_atTop_iff_nat m).1 ?_⟩
    simpa only [add_comm] using ha
  choose w hw using lim
  refine ⟨w, ?_, hw⟩
  have close (N : ℕ) : ∃ m, ∀ n ≥ m, ∀ t : ℝ≥0, t < N →
      dist (y (dyadFloor n t)) (w t) ≤ 10 * (9 / 10) ^ n := by
    obtain ⟨m, hm⟩ := tail N
    refine ⟨m, fun n hn t ht => ?_⟩
    have l : Tendsto (fun j => y (dyadFloor (n + j) t)) atTop (𝓝 (w t)) := by
      have := (tendsto_add_atTop_iff_nat n).2 (hw t)
      simpa only [add_comm] using this
    have := dist_le_of_le_geometric_of_tendsto₀ _ _ q (hm n hn t ht) l
    simp only [add_zero] at this
    exact this.trans_eq (by ring)
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (t + 1)
  obtain ⟨m₁, h₁⟩ := close N
  obtain ⟨m₂, h₂⟩ := eventually_atTop.1 (h N)
  have small : ∀ᶠ n : ℕ in atTop, 21 * (9 / 10 : ℝ) ^ n < ε := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) q).const_mul 21
    rw [mul_zero] at this
    exact this.eventually_lt_const hε
  obtain ⟨n, hn, hm⟩ := (small.and (eventually_ge_atTop (max m₁ m₂))).exists
  have n₁ : m₁ ≤ n := (le_max_left _ _).trans hm
  have n₂ : m₂ ≤ n := (le_max_right _ _).trans hm
  refine ⟨1 / 2 ^ n, by positivity, fun s hs => ?_⟩
  have o : (1 / 2 ^ n : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  rw [NNReal.dist_eq, abs_lt] at hs
  have st : s < t + 1 / 2 ^ n := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    linarith
  have ts : t < s + 1 / 2 ^ n := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    linarith
  have tN : t < N := (lt_add_of_pos_right t one_pos).trans hN
  have sN : s < N := by
    refine lt_trans ?_ hN
    rw [← NNReal.coe_lt_coe]
    push_cast
    linarith
  have mid : dist (y (dyadFloor n s)) (y (dyadFloor n t)) ≤ (9 / 10) ^ n := by
    rcases le_total s t with l | l
    · exact step_near l tN ts (h₂ n n₂)
    · rw [dist_comm]
      exact step_near l sN st (h₂ n n₂)
  have a := h₁ n n₁ s sN
  have b := h₁ n n₁ t tN
  rw [dist_comm] at a
  calc dist (w s) (w t) ≤ dist (w s) (y (dyadFloor n s)) +
        dist (y (dyadFloor n s)) (y (dyadFloor n t)) + dist (y (dyadFloor n t)) (w t) :=
        dist_triangle4 _ _ _ _
    _ ≤ 10 * (9 / 10) ^ n + (9 / 10) ^ n + 10 * (9 / 10) ^ n := by gcongr
    _ = 21 * (9 / 10) ^ n := by ring
    _ < ε := hn

end TetrominoDeposition.Mix
