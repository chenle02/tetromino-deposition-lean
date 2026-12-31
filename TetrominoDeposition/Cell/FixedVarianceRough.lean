/-
Le Chen. Variance and the physical scale at fixed fraction. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedVarianceTelescope

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedVariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma rough (G H : ℤ → Ω → ℝ) (e b L : ℝ)
    (hf : ∀ i, Integrable (fun ω => |H i ω - b|) P ∧
      (∫ ω, |H i ω - b| ∂P) = L)
    (hc : ∀ i : ℤ,
      let Z := fun ω => (G (i+1) ω - G i ω) - (H (i+1) ω - H i ω)
      Integrable Z P ∧ (∫ ω, |Z ω| ∂P) ≤ e)
    (m : ℕ) (hg : Integrable (fun ω => G m ω - G 0 ω) P) :
    (∫ ω, |G m ω - G 0 ω| ∂P) ≤ m*e + 2*L := by
  let Y := fun ω => (G m ω - G 0 ω) - (H m ω - H 0 ω)
  have h := telescope G H e hc m
  have hy : Integrable Y P := h.1
  have hd (ω : Ω) : |G m ω - G 0 ω| ≤ |Y ω| + (|H m ω - b| + |H 0 ω - b|) := by
    have ha := abs_sub_le (H m ω) b (H 0 ω)
    rw [abs_sub_comm b] at ha
    refine le_trans ?_ (add_le_add le_rfl ha)
    simpa only [Y, sub_add_cancel] using abs_add_le (Y ω) (H m ω - H 0 ω)
  refine (integral_mono hg.abs (hy.abs.add ((hf _).1.add (hf _).1)) hd).trans ?_
  simp only [Pi.add_apply]
  have hj : Integrable (fun ω => |H m ω - b| + |H 0 ω - b|) P :=
    (hf m).1.add (hf 0).1
  rw [integral_add hy.abs hj, integral_add (hf m).1 (hf 0).1,
    (hf m).2, (hf 0).2, two_mul]
  exact add_le_add h.2 le_rfl

end FixedVariance

end TetrominoDeposition.Cell
