/-
Le Chen. First step of clause (a): the mean distance of the gradient from the slope, f(t) =
E|w_t(0) - u|, is subadditive in the age. A profile of age r and the straight profile, run s
longer on common clocks, become the ages r+s and s; clause (b2) with T = 0 bounds their
distance by f(r), and the age-s gradient on later clocks has the law of w_s. (M2).
-/
module

public import TetrominoDeposition.Speed.AgeContraction
public import TetrominoDeposition.Ages.GradientAverageLaw
public import TetrominoDeposition.Cell.PassageClosure
public import TetrominoDeposition.Exchange.Proof
public import TetrominoDeposition.Cell.CellTiltClosure
public import TetrominoDeposition.Cell.RestartClosure
public import TetrominoDeposition.Cell.FreshClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

/-- The line inputs of the sticky diagram, from their six proofs. -/
theorem lineInput.{w} : LineInput.{w} :=
  ⟨passageComposition, Exchange.exchangeStarts, cellTilt.{w}, scoreLaws.{w},
    markedRestart.{w}, freshRegions⟩

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

/-- At age zero the gradient is the slope. -/
lemma gradient_zero_age {ω : Ω} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (a u : ℝ)
    (y : ℤ) : X.gradient a 0 u y ω = u := by
  have hd0 : X.d ≠ 0 := (Real.sqrt_pos.2 X.pos).ne'
  rw [gradient_flow X hn hd]
  have e : (X.slab a 0).val.2 = (X.slab a 0).val.1 := by
    simp only [Diagram.slab, moveWindow, initialWindow, physical_zero, add_zero]
  rw [e, flow_init reads_real hn.1 _ _ le_rfl]
  unfold grad
  push_cast
  field_simp
  ring

/-- The mean distance of the gradient at age t from the slope. -/
def momentAt (u t : ℝ) : ℝ := ∫ ω, |X.gradient 0 t u 0 ω - u| ∂X.law

lemma momentAt_nonneg (u t : ℝ) : 0 ≤ momentAt X u t :=
  integral_nonneg fun _ => abs_nonneg _

lemma moment_zero (u : ℝ) : momentAt X u 0 = 0 := by
  unfold momentAt
  rw [integral_congr_ae (g := fun _ => (0:ℝ)) ?_, integral_zero]
  filter_upwards [search_event X.clocks.1] with ω hω
  rw [gradient_zero_age X hω.1 hω.2, sub_self, abs_zero]

lemma ageDistance_zero (u r : ℝ) : X.ageDistance u r 0 = momentAt X u r := by
  unfold Diagram.ageDistance momentAt
  refine integral_congr_ae ?_
  filter_upwards [search_event X.clocks.1] with ω hω
  rw [sub_zero, gradient_zero_age X hω.1 hω.2]

/-- Subadditivity of the moment in the age. -/
lemma moment_subadd (u : ℝ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    momentAt X u (r+s) ≤ momentAt X u r + momentAt X u s := by
  have hc := (ageContraction.{v} Ω X u 0 r s le_rfl hr hs).2.2
  rw [zero_add, ageDistance_zero] at hc
  have hm : Measurable (fun x : ℝ => |x - u|) :=
    continuous_abs.measurable.comp (measurable_id.sub_const u)
  have he : ∫ ω, |X.gradient r s u 0 ω - u| ∂X.law = momentAt X u s :=
    ((X.gradient_time_law lineInput u s hr).comp hm).integral_eq
  have i1 := gradient_integrable X 0 (r+s) u 0
  have i2 := gradient_integrable X r s u 0
  have j1 : Integrable (fun ω => |X.gradient 0 (r+s) u 0 ω - X.gradient r s u 0 ω|) X.law :=
    (i1.sub i2).abs
  have j2 : Integrable (fun ω => |X.gradient r s u 0 ω - u|) X.law :=
    (i2.sub (integrable_const u)).abs
  have hd : X.ageDistance u (r+s) s = ∫ ω, |X.gradient 0 (r+s) u 0 ω - X.gradient r s u 0 ω| ∂X.law := by
    unfold Diagram.ageDistance
    rw [add_sub_cancel_right]
  calc momentAt X u (r+s)
      ≤ ∫ ω, (|X.gradient 0 (r+s) u 0 ω - X.gradient r s u 0 ω| +
          |X.gradient r s u 0 ω - u|) ∂X.law :=
        integral_mono (i1.sub (integrable_const u)).abs (j1.add j2) fun ω => abs_sub_le _ _ _
    _ = X.ageDistance u (r+s) s + momentAt X u s := by
        rw [integral_add j1 j2, he, hd]
    _ ≤ momentAt X u r + momentAt X u s := add_le_add hc le_rfl

end TetrominoDeposition.Speed
