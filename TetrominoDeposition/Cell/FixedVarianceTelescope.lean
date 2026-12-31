/-
Le Chen. Variance and the physical scale at fixed fraction. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedVarianceTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedVariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma telescope (G H : ℤ → Ω → ℝ) (e : ℝ)
    (hc : ∀ i : ℤ,
      let Z := fun ω => (G (i+1) ω - G i ω) - (H (i+1) ω - H i ω)
      Integrable Z P ∧ (∫ ω, |Z ω| ∂P) ≤ e)
    (m : ℕ) :
    let Y := fun ω => (G m ω - G 0 ω) - (H m ω - H 0 ω)
    Integrable Y P ∧ (∫ ω, |Y ω| ∂P) ≤ m*e := by
  induction m with
  | zero => simp
  | succ m ih =>
    let Z := fun ω => (G ((m:ℤ)+1) ω - G m ω) - (H ((m:ℤ)+1) ω - H m ω)
    let Y := fun ω => (G m ω - G 0 ω) - (H m ω - H 0 ω)
    have hi : Integrable Y P := ih.1
    have hj : Integrable Z P := (hc m).1
    have he : (fun ω => (G (↑m.succ) ω - G 0 ω) - (H (↑m.succ) ω - H 0 ω)) =
        fun ω => Y ω + Z ω := by
      funext ω
      simp only [Y,Z,Nat.cast_succ]
      ring
    let W := fun ω => (G (↑m.succ) ω - G 0 ω) - (H (↑m.succ) ω - H 0 ω)
    change Integrable W P ∧ (∫ ω, |W ω| ∂P) ≤ (m.succ:ℝ)*e
    rw [show W = fun ω => Y ω + Z ω from he]
    refine ⟨hi.add hj, ?_⟩
    refine (integral_mono (hi.add hj).abs (hi.abs.add hj.abs)
      (show (fun ω => |Y ω + Z ω|) ≤ fun ω => |Y ω| + |Z ω| from
        fun _ => abs_add_le _ _)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hi.abs hj.abs, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih.2 (hc m).2

end FixedVariance

end TetrominoDeposition.Cell
