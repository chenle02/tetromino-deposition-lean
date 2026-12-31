/-
Le Chen. Choosing a radius for a fourth moment bound. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.ShortfallSite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Shortfall

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y U : Ω → ℝ} {b c C v δ K ρ d : ℝ} {n : ℕ}

lemma choose_size (hρ : 0 < ρ) (hδ : 0 < δ) (hC : 0 < C) :
    ∃ d : ℝ, 0 < d ∧ C*d^2 ≤ ρ*δ^4 := by
  let d := min 1 (ρ*δ^4/C)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := min_le_left _ _
  have ht : d ≤ ρ*δ^4/C := min_le_right _ _
  refine ⟨d,hd,?_⟩
  calc
    _ ≤ C*d := mul_le_mul_of_nonneg_left (by nlinarith) hC.le
    _ ≤ _ := by rw [mul_comm]; exact (le_div_iff₀ hC).mp ht

lemma fluctuation (hb : 0 < b) (hδ : 0 < δ) (hC : 0 < C)
    (hd : C*d^2 ≤ ρ*δ^4) (hn : (n:ℝ) ≤ d*b^2)
    (hi : Integrable (fun ω => U ω ^ 4) P) (hu : (∫ ω, U ω ^ 4 ∂P) ≤ C * (n:ℝ)^2) :
    P.real {ω | δ*b < U ω} ≤ ρ := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => by exact (by positivity : 0 ≤ U ω ^ 4)) hi ((δ*b)^4)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (δ*b)^4)
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_)
    (by positivity : 0 ≤ (δ*b)^4)) (h.trans (hu.trans ?_))
  · intro ω hw
    change δ*b < U ω at hw
    exact pow_le_pow_left₀ (by positivity) hw.le 4
  calc
    _ ≤ C * (d*b^2)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hn _) hC.le
    _ = C*d^2*b^4 := by ring
    _ ≤ ρ*δ^4*b^4 := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by ring

end Shortfall

end TetrominoDeposition.Cell
