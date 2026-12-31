/-
Le Chen. A2 (AffineEnds), part 3: the upper error in a box. Book, Chapter 14. R is the window
maximum of the evolved profile around 0 plus that of the initial profile around ⌊Tν⌋, over D,
on radius ⌈AD⌉ + 1; both have the law of `SpatialMean`'s window maximum.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Ends.Mean
public import TetrominoDeposition.Speed.AffineTimesProof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

namespace Rays.Ends

/-- The window maximum of `SpatialMean`. -/
def wmax (P : Profile ℝ) (m : ℕ) : ℝ := ⨆ j : Finset.Icc (-(m : ℤ)) m, |P j|

lemma le_wmax (P : Profile ℝ) {m : ℕ} {j : ℤ} (hj : |j| ≤ m) : |P j| ≤ wmax P m := by
  have hmem : j ∈ Finset.Icc (-(m : ℤ)) m := Finset.mem_Icc.2 (abs_le.1 hj)
  exact le_ciSup (f := fun j : Finset.Icc (-(m : ℤ)) m => |P j|)
    (Set.finite_range _).bddAbove ⟨j, hmem⟩

lemma wmax_nonneg (P : Profile ℝ) (m : ℕ) : 0 ≤ wmax P m :=
  (abs_nonneg _).trans (le_wmax P (j := 0) (by simp))

/-- Radius ⌈AD⌉ + 1, as in the book. -/
def radius (A d : ℝ) : ℕ := ⌈A * d⌉₊ + 1

lemma abs_le_radius {A d : ℝ} {j : ℤ} (h : (|j| : ℝ) ≤ A * d + 1) : |j| ≤ (radius A d : ℤ) := by
  have h1 : (|j| : ℝ) ≤ (radius A d : ℝ) := by
    simp only [radius, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (A * d)]
  exact_mod_cast h1

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- The error R(A, T) of the book. -/
def err (e u ν A T : ℝ) (z : Profile ℝ × Ω) : ℝ :=
  (wmax (repin (evolveAt X e T z.1 z.2)) (radius A (D X u T)) +
    wmax (repin (shift ⌊T * ν⌋ z.1)) (radius A (D X u T))) / D X u T

lemma err_nonneg {e u ν A T : ℝ} (hD : 0 < D X u T) (z : Profile ℝ × Ω) :
    0 ≤ err X e u ν A T z :=
  div_nonneg (add_nonneg (wmax_nonneg _ _) (wmax_nonneg _ _)) hD.le

/-- The pointwise inequality behind E:power-affine-ends. -/
lemma score_le_Y_add_err {e u ν A T : ℝ} {z : Profile ℝ × Ω} (hn : good (X.N z.2))
    (hD : 0 < D X u T) {x y : ℤ} (hb : box ν A T (D X u T) x y) {q : ℝ}
    (hq : X.HasScore 0 T e x y z.2 q) :
    (q - T * X.speed e) / D X u T ≤ Y X e u ν T z + err X e u ν A T z := by
  set E := evolveAt X e T z.1 z.2
  set b := ⌊T * ν⌋
  set m := radius A (D X u T)
  have hup := evolveAt_ge X hn e T z.1 hq
  have hy : |E y - E 0| ≤ wmax (repin E) m := by
    have := le_wmax (repin E) (m := m) (j := y)
      (abs_le_radius (by linarith [hb.1]))
    simpa [repin] using this
  have hx : |z.1 x - z.1 b| ≤ wmax (repin (shift b z.1)) m := by
    have hfl : |(x : ℝ) - b| ≤ A * D X u T + 1 := by
      have h1 := Int.floor_le (T * ν)
      have h2 := Int.lt_floor_add_one (T * ν)
      have h3 := abs_le.1 hb.2
      rw [abs_le]; constructor <;> linarith
    have := le_wmax (repin (shift b z.1)) (m := m) (j := x - b)
      (abs_le_radius (by push_cast; exact hfl))
    simpa [repin, shift] using this
  have key : q - T * X.speed e ≤ (E 0 - T * X.speed e - z.1 b) +
      (wmax (repin E) m + wmax (repin (shift b z.1)) m) := by
    have := le_abs_self (E y - E 0)
    have := neg_abs_le (z.1 x - z.1 b)
    linarith
  have hY : Y X e u ν T z = (E 0 - T * X.speed e - z.1 b) / D X u T := rfl
  rw [hY, err, ← add_div]
  exact div_le_div_of_nonneg_right key hD.le

variable {X}

lemma integrable_wmax_evolved {e : ℝ} {μ : Measure (Profile ℝ)} [IsProbabilityMeasure μ]
    (hI : SlopeInvariant X e μ) (hS : SpatialMean μ) {T : ℝ} (hT : 0 ≤ T) (m : ℕ) :
    Integrable (fun z : Profile ℝ × Ω => wmax (repin (evolveAt X e T z.1 z.2)) m) (μ.prod X.law) ∧
      ∫ z, wmax (repin (evolveAt X e T z.1 z.2)) m ∂(μ.prod X.law) = ∫ P, wmax P m ∂μ := by
  have hl := (hI.2 T hT).1
  have hi : Integrable (fun P => wmax P m) μ := hS.1 m
  exact ⟨hl.integrable_comp hi, hl.integral_comp hi.aestronglyMeasurable⟩

lemma integrable_wmax_shift {e : ℝ} {μ : Measure (Profile ℝ)} [IsProbabilityMeasure μ]
    (hI : SlopeInvariant X e μ) (hS : SpatialMean μ) (b : ℤ) (m : ℕ) :
    Integrable (fun z : Profile ℝ × Ω => wmax (repin (shift b z.1)) m) (μ.prod X.law) ∧
      ∫ z, wmax (repin (shift b z.1)) m ∂(μ.prod X.law) = ∫ P, wmax P m ∂μ := by
  have hl := (hI.1 b).2.2
  have hi : Integrable (fun P => wmax P m) μ := hS.1 m
  refine ⟨(hl.integrable_comp hi).comp_fst X.law, ?_⟩
  rw [integral_fun_fst (fun P : Profile ℝ => wmax (repin (shift b P)) m), probReal_univ, one_smul]
  exact hl.integral_comp hi.aestronglyMeasurable

lemma integrable_err {e u ν A : ℝ} {μ : Measure (Profile ℝ)} [IsProbabilityMeasure μ]
    (hI : SlopeInvariant X e μ) (hS : SpatialMean μ) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (err X e u ν A T) (μ.prod X.law) ∧
      ∫ z, err X e u ν A T z ∂(μ.prod X.law) =
        2 * (∫ P, wmax P (radius A (D X u T)) ∂μ) / D X u T := by
  obtain ⟨i1, e1⟩ := integrable_wmax_evolved hI hS hT (radius A (D X u T))
  obtain ⟨i2, e2⟩ := integrable_wmax_shift hI hS ⌊T * ν⌋ (radius A (D X u T))
  refine ⟨(i1.add i2).div_const _, ?_⟩
  simp only [err]
  rw [integral_div, integral_add i1 i2, e1, e2]
  ring

/-- S(m)/m → 0 and D → ∞ give 2 S(⌈AD⌉ + 1)/D → 0. -/
lemma window_limit {S : ℕ → ℝ} (hS : Tendsto (fun m : ℕ => S m / m) atTop (𝓝 0))
    {d : ℝ → ℝ} (hd : Tendsto d atTop atTop) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun T => 2 * S (radius A (d T)) / d T) atTop (𝓝 0) := by
  have hm : Tendsto (fun T => radius A (d T)) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_succ _)
      (tendsto_nat_ceil_atTop.comp (Tendsto.const_mul_atTop hA hd))
  have hr := hS.comp hm
  have hmul : Tendsto (fun T => 2 * (A + 2) * (S (radius A (d T)) / radius A (d T))) atTop (𝓝 0) := by
    simpa using hr.const_mul (2 * (A + 2))
  refine squeeze_zero_norm' ?_ (by simpa using hmul.norm)
  filter_upwards [hd.eventually_ge_atTop 1] with T hT
  have hd0 : 0 < d T := by linarith
  set m := radius A (d T)
  have hm0 : (0 : ℝ) < m := by simp [m, radius]; positivity
  have hmle : (m : ℝ) ≤ (A + 2) * d T := by
    simp only [m, radius, Nat.cast_add, Nat.cast_one]
    have := Nat.ceil_lt_add_one (show 0 ≤ A * d T by positivity)
    nlinarith
  rw [abs_of_pos (show (0 : ℝ) < A + 2 by linarith), Real.norm_eq_abs, abs_div, abs_mul, abs_two, abs_of_pos hd0,
    div_le_iff₀ hd0]
  have hS0 := abs_nonneg (S m)
  calc 2 * |S m| = 2 * (|S m| / m) * m := by field_simp
    _ ≤ 2 * (|S m| / m) * ((A + 2) * d T) :=
        mul_le_mul_of_nonneg_left hmle (by positivity)
    _ = 2 * (A + 2) * (|S m| / m) * d T := by ring

end Rays.Ends

end TetrominoDeposition.Speed
