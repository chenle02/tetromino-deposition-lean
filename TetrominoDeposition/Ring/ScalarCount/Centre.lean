/-
Le Chen. Centre the two readouts separately before comparing them.
-/
module

public import TetrominoDeposition.Ring.ScalarCount.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring.ScalarCount

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]

lemma upper {X : S → ℝ} (hx : MemLp X 2 P) :
    (∫ ω, |X ω - ∫ ξ, X ξ ∂P| ∂P) ≤ Real.sqrt (variance X P) := by
  let Z := fun ω => X ω - ∫ ξ, X ξ ∂P
  have hz : MemLp Z 2 P := hx.sub (memLp_const _)
  have h := variance_nonneg (fun ω => |Z ω|) P
  rw [variance_eq_sub (show MemLp (fun ω => |Z ω|) 2 P from hz.abs)] at h
  change 0 ≤ (∫ ω, |Z ω|^2 ∂P) - (∫ ω, |Z ω| ∂P)^2 at h
  simp only [sq_abs] at h
  rw [variance_eq_integral hx.aemeasurable]
  exact (Real.le_sqrt (integral_nonneg fun _ => abs_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)).mpr (sub_nonneg.mp h)

lemma shift {Y X : S → ℝ} (hy : Integrable Y P) (hx : Integrable X P)
    {e : ℝ} (he : (∫ ω, |Y ω - X ω| ∂P) ≤ e) :
    (∫ ω, |X ω - ∫ ξ, X ξ ∂P| ∂P) ≤ (∫ ω, |Y ω - ∫ ξ, Y ξ ∂P| ∂P) + 2*e := by
  let x := ∫ ω, X ω ∂P
  let y := ∫ ω, Y ω ∂P
  have hmean : |y - x| ≤ e := by
    unfold y x
    rw [← integral_sub hy hx]
    exact abs_integral_le_integral_abs.trans he
  have h₁ := (hx.sub (integrable_const x)).abs
  have h₂ := (hy.sub (integrable_const y)).abs
  have h₃ := (hy.sub hx).abs
  have hi := integral_mono h₁ ((h₂.add h₃).add (integrable_const |y-x|)) (fun ω => by
    change |X ω - x| ≤ |Y ω - y| + |Y ω - X ω| + |y - x|
    have h : X ω - x = (Y ω - y) - (Y ω - X ω) + (y - x) := by ring
    rw [h]
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl))
  rw [integral_add' (h₂.add h₃) (integrable_const _), integral_add' h₂ h₃,
    integral_const, probReal_univ, one_smul] at hi
  refine hi.trans ?_
  rw [two_mul, ← add_assoc]
  exact add_le_add (add_le_add le_rfl he) hmean

end TetrominoDeposition.Ring.ScalarCount
