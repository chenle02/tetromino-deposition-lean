/-
Le Chen. The mean absolute bond is of order 1/√α. Book, Chapters
12 and 14 (E:power-bond).
-/
module

public import TetrominoDeposition.Mix.ScoreRate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {s t : ℝ}

/-- The slope of the flat mean contains half the mean absolute bond at each E launch. -/
lemma flat_slope (h : MarkedClocks α P N B) (x : ℝ) :
    (1 - α) + α * (sigma P N (marks ∘ B) x.toNNReal / 2) ≤
      localGenerator α 0 {0} (fun G => readMean P N B 0 G x) (fun f => f 0) := by
  have hi (z : ℤ) : Integrable (fun ω => scoreProfile N B 0 x ω z) P :=
    (site_readout z).test.integrable h 0 x
  have hE : Integrable (fun ω => siteLaunch 0 (0, true) (scoreProfile N B 0 x ω) 0) P :=
    ((site_readout 0).after 0 (0, true)).test.integrable h 0 x
  let D := fun ω => bond (sampleScores N (marks ∘ B) ω) (initialWindow x.toNNReal) 0 0
  have hD : Integrable D P := bond_int (cell_inputs h) _ _ _
  have hd (ω : Ω) : D ω = scoreProfile N B 0 x ω 1 - scoreProfile N B 0 x ω 0 := by
    simp only [D, bond, sampleScores, zero_add, add_zero]; rfl
  have hv : readMean P N B 0 ((fun f => f 0) ∘ siteLaunch 0 (0, false)) x -
      readMean P N B 0 (fun f => f 0) x = 1 := by
    simp only [readMean, comp_apply, vertical_site]
    rw [integral_add (hi 0) (integrable_const _)]
    simp
  have he : sigma P N (marks ∘ B) x.toNNReal / 2 ≤
      readMean P N B 0 ((fun f => f 0) ∘ siteLaunch 0 (0, true)) x -
        readMean P N B 0 (fun f => f 0) x := by
    simp only [readMean, comp_apply]
    rw [← integral_sub hE (hi 0)]
    have e : (∫ ω, (|D ω| + D ω) / 2 ∂P) = sigma P N (marks ∘ B) x.toNNReal / 2 := by
      rw [integral_div, integral_add hD.abs hD,
        show (∫ ω, D ω ∂P) = 0 from bond_mean (cell_inputs h) _ _ _, add_zero]
      rfl
    rw [← e]
    refine integral_mono ((hD.abs.add hD).div_const 2) (hE.sub (hi 0)) fun ω => ?_
    simp only [sticky_site, add_zero, sub_zero, hd]
    have h₁ := le_max_left (scoreProfile N B 0 x ω 0 + 1)
      (max (scoreProfile N B 0 x ω 1) (scoreProfile N B 0 x ω (-1)))
    have h₂ := (le_max_left (scoreProfile N B 0 x ω 1) (scoreProfile N B 0 x ω (-1))).trans
      (le_max_right (scoreProfile N B 0 x ω 0 + 1) _)
    rcases abs_cases (scoreProfile N B 0 x ω 1 - scoreProfile N B 0 x ω 0) with q | q <;>
      linarith [q.1]
  rw [site_generator, hv, mul_one]
  linarith [mul_le_mul_of_nonneg_left he α.2.1]

/-- Compare the ages s and t+s, then let s grow. -/
lemma sigma_sqrt (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (t : Time) :
    √(α : ℝ) * sigma P N (marks ∘ B) t ≤ 4 * (Real.exp 1 + 1) := by
  let m := readMean P N B 0 (fun f => f 0)
  let S := sigma P N (marks ∘ B)
  have hd := Real.sqrt_pos.mpr hα
  have hq := Real.sq_sqrt hα.le
  obtain ⟨hm, -, -⟩ := scoreGenerator α hα Ω P N B h 0 {0} _ (site_readout 0)
  have maps : MapsTo (fun x : ℝ => t + x) (Ici 0) (Ici 0) := fun x hx =>
    add_nonneg t.coe_nonneg hx
  let g := fun x => localGenerator α 0 {0} (fun G => readMean P N B 0 G x) (fun f => f 0)
  have low (x : ℝ) (hx : 0 ≤ x) :
      m t + (2 * (1 - α) + α * S t / 2) * x ≤ m (t + x) + m x := by
    have hs := slope_duration (f := fun x => -(m (t + x) + m x))
      (f' := fun x => -(g (t + x) + g x)) (D := -(2 * (1 - α) + α * S t / 2))
      (((hm.1.comp (by fun_prop : Continuous fun x : ℝ => (t : ℝ) + x).continuousOn maps).add
        hm.1).neg) (fun y hy => ?_) (fun y hy => ?_) le_rfl hx
    · have h0 : 0 ≤ m 0 := by
        change 0 ≤ readMean P N B 0 _ 0
        rw [read_initial h]; rfl
      simp only [add_zero, sub_zero] at hs
      linarith
    · have hl : HasDerivWithinAt (fun x : ℝ => (t : ℝ) + x) 1 (Ici y) y := by
        simpa using ((hasDerivAt_id' y).const_add (t : ℝ)).hasDerivWithinAt (s := Ici y)
      have h₁ := (hm.2 (t + y) (maps hy)).2.comp y hl
        (fun z hz => add_le_add_right (show y ≤ z from hz) _)
      rw [mul_one] at h₁
      exact (h₁.add (hm.2 y hy).2).neg
    · have h₁ := flat_slope h (t + y)
      have h₂ := flat_slope h y
      have h₃ := (abs_le.mp (sigma_diff (cell_inputs h) y.toNNReal t)).1
      have e : ((t : ℝ) + y).toNNReal = y.toNNReal + t := by
        rw [Real.toNNReal_add t.coe_nonneg hy, Real.toNNReal_coe, add_comm]
      rw [e] at h₁
      have h₄ : S t ≤ S (y.toNNReal + t) + S y.toNNReal := by linarith
      have := mul_le_mul_of_nonneg_left h₄ hα.le
      simp only [g, S] at this ⊢
      linarith
  have up (x : ℝ) (hx : 0 ≤ x) := flat_mean h hα hx
  by_contra! hx
  let k := α * S t / 2 - 2 * (Real.exp 1 + 1) * √(α : ℝ)
  have hk : 0 < k := by
    have := mul_lt_mul_of_pos_left hx hd
    have e : √(α : ℝ) * (√(α : ℝ) * S t) = α * S t := by rw [← mul_assoc, ← sq, hq]
    change √(α : ℝ) * _ < √(α : ℝ) * (√(α : ℝ) * S t) at this
    rw [e] at this
    simp only [k]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt
    (((1 - (α : ℝ)) * (t : ℝ) + (Real.exp 1 + 1) * √(α : ℝ) * (t : ℝ)) / k)
  have hn' := (div_lt_iff₀ hk).mp hn
  have h0 : 0 ≤ m t := integral_nonneg_of_ae <| by
    filter_upwards [profile_nonneg h] with ω hω using hω 0 t 0
  have h₁ := low n n.cast_nonneg
  have h₂ := up (t + n) (by positivity)
  have h₃ := up n n.cast_nonneg
  simp only [k] at hn'
  simp only [m] at h₁ h0
  linarith

/-- The physical bond at every real slope, in place of `bondCost`. -/
lemma bond_sqrt (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (t : Time) (z : ℤ) (u : ℝ) :
    √(α : ℝ) * (∫ ω, |bond (sampleScores N (marks ∘ B) ω) (initialWindow t) u z| ∂P) ≤
      4 * (Real.exp 1 + 1) + √(α : ℝ) * |u| := by
  have hh := cell_inputs h
  let D := fun v ω => bond (sampleScores N (marks ∘ B) ω) (initialWindow t) v z
  have hi (v) : Integrable (D v) P := bond_int hh _ _ _
  have hj : Integrable (fun ω => |D u ω - D 0 ω|) P := ((hi u).sub (hi 0)).abs
  have hb : (∫ ω, |D u ω| ∂P) ≤ sigma P N (marks ∘ B) t + |u| := by
    calc
      _ ≤ ∫ ω, |D 0 ω| + |D u ω - D 0 ω| ∂P := by
        refine integral_mono (hi u).abs ((hi 0).abs.add hj) fun ω => ?_
        simpa only [add_sub_cancel] using abs_add_le (D 0 ω) (D u ω - D 0 ω)
      _ = _ := by
        rw [integral_add (hi 0).abs hj, tilt_cost hh t z u]
        exact congrArg (· + |u|) (old_mean hh t z)
  have := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (α : ℝ))
  linarith [sigma_sqrt h hα t]

end TetrominoDeposition.Mix
