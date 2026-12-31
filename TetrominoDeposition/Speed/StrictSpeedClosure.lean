/-
Le Chen. Strict speed at zero: slope zero is interior to no affine interval, and the common
physical velocity gains speed at every positive slope. Book, Chapter 14. Statements.
-/
module

public import TetrominoDeposition.Speed.StrictSpeedTarget
public import TetrominoDeposition.Speed.StrictNearZeroClosure
public import TetrominoDeposition.Cell.Edge.Proof
public import TetrominoDeposition.Cell.Bits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Set

namespace TetrominoDeposition.Speed

open Ages

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- A radius of strict convexity for one diagram, with the edge chord supplied. -/
lemma strict_radius (X : Diagram Ω) :
    ∃ a : ℝ, 0 < a ∧ StrictConvexOn ℝ (Icc (-a) a) X.speed := by
  obtain ⟨a, ha, h, -⟩ := (strictNearZero.{u} X.α X.pos).2 Cell.Edge.edgeChord
  exact ⟨a, ha, h Ω X rfl⟩

/-- Within the radius the value at zero is strictly below the mean at ±r. -/
lemma zero_lt_mean (X : Diagram Ω) {a r : ℝ} (h : StrictConvexOn ℝ (Icc (-a) a) X.speed)
    (hr : 0 < r) (hra : r ≤ a) : X.speed 0 < (X.speed (-r) + X.speed r) / 2 := by
  have h1 := h.2 (show -r ∈ Icc (-a) a from ⟨by linarith, by linarith⟩)
    (show r ∈ Icc (-a) a from ⟨by linarith, hra⟩) (by linarith : -r < r).ne
    (by norm_num : (0:ℝ) < 1 / 2) (by norm_num : (0:ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h1
  have e : (1:ℝ) / 2 * -r + 1 / 2 * r = 0 := by ring
  rw [e] at h1
  linarith

/-- Slope zero is interior to no affine interval of the speed. -/
theorem zeroNotAffine : ZeroNotAffine.{u} := by
  rintro Ω _ X ⟨p, q, m, c, hp, hq, haff⟩
  obtain ⟨a, ha, h⟩ := strict_radius X
  have hr : 0 < min a (min (-p) q) := lt_min ha (lt_min (by linarith) hq)
  have h1 : min a (min (-p) q) ≤ -p := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : min a (min (-p) q) ≤ q := (min_le_right _ _).trans (min_le_right _ _)
  have h3 := zero_lt_mean X h hr (min_le_left _ _)
  rw [haff 0 ⟨hp.le, hq.le⟩, haff _ ⟨by linarith, by linarith⟩,
    haff _ ⟨by linarith, h2⟩] at h3
  linarith

/-- The sticky speed exceeds its value at zero at every positive slope. -/
lemma speed_gain (X : Diagram Ω) {y : ℝ} (hy : 0 < y) : X.speed 0 < X.speed y := by
  obtain ⟨a, ha, h⟩ := strict_radius X
  set r := min a y
  have hr : 0 < r := lt_min ha hy
  have h1 := zero_lt_mean X h hr (min_le_left _ _)
  rw [speed_even X] at h1
  have hry : r / y ≤ 1 := (div_le_one hy).mpr (min_le_right _ _)
  have hr0 : 0 < r / y := div_pos hr hy
  have h2 := (speed_convex X).2 (mem_univ 0) (mem_univ y) (by linarith : 0 ≤ 1 - r / y) hr0.le
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ r hy.ne'] at h2
  have h3 : 0 < r / y * (X.speed y - X.speed 0) := by linarith
  linarith [(mul_pos_iff_of_pos_left hr0).mp h3]

/-- Every common physical velocity at a positive fraction gains speed strictly. -/
theorem strictSpeedGainSupply : StrictSpeedGainSupply.{u} := by
  intro α hα v hv x hx
  obtain ⟨Ω, _, P, hP, N, M, hM⟩ := Cell.bits_exist.{u} α
  let X : Diagram Ω := ⟨α, hα, P, hP, N, M, hM⟩
  have hd : 0 < X.d := Real.sqrt_pos.2 hα
  have hvel : Cell.velocity X.law X.N (Cell.marks ∘ X.B) = v := hv Ω P N M hM
  have hg := speed_gain X (mul_pos hx hd)
  simp only [Diagram.speed, hvel, mul_div_cancel_right₀ x hd.ne', zero_div] at hg
  have h1 : v 0 / X.d < v x / X.d := by linarith
  have h2 := (div_lt_div_iff_of_pos_right hd).mp h1
  simp only [Shells.Variables.kappa]
  linarith

end TetrominoDeposition.Speed
