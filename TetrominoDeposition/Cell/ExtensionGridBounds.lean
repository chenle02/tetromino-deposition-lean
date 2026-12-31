/-
Le Chen. Sites and paths for the extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ExtensionGridTarget
public import TetrominoDeposition.Cell.RangeCutoff
public import TetrominoDeposition.Cell.RampSetup

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace ExtensionGrid

variable {R L η X : ℝ}

lemma period (η : ℝ) :
    ∀ᶠ H : ℕ in atTop, 2040000 ≤ (H:ℝ) ∧ 1/η ≤ periodRatio H := by
  have high : ∀ᶠ H : ℕ in atTop, 2040000 ≤ (H:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [high,tendsto_natCast_atTop_atTop.eventually (base_eventually (1/η))]
    with H hh hb
  refine ⟨hh,hb.trans ?_⟩
  have ha : 1 ≤ base H := Real.one_le_rpow (by norm_num) (by positivity)
  exact (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le ha (show 1 ≤ 2000*(divisions H+2) by
      unfold divisions; linarith))

lemma cutoff (g : ℝ → ℝ) (a R : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, RangeCutoff g a R X ∧ tp X 890 ≤ η*X ∧ 8*a ≤ tp X 499 := by
  filter_upwards [range_cutoff g a R,tp_grows (by norm_num : (0:ℝ) < 110) (1/η),
    tp_grows (by norm_num : (0:ℝ) < 499) (8*a)] with X ht hh hw
  have hr : tp X 890 * tp X 110 = X := by rw [tp_mul ht.time]; norm_num [tp]
  refine ⟨ht,?_,hw⟩
  have hv := mul_le_mul_of_nonneg_left ((div_le_iff₀ hη).mp hh) (tp_pos ht.time 890).le
  linarith only [hv,congrArg (fun x : ℝ => x*η) hr]

lemma interval (ht : 1 ≤ X) (hr : 1/η ≤ R) (hη : 0 < η) (h₁ : η ≤ 1)
    (hl : L = η*X) : L ∈ Icc (X/R) (2*X) ∧ L ≤ X := by
  have hp := zero_lt_one.trans_le ht
  have hR := (one_div_pos.mpr hη).trans_le hr
  have hx : L ≤ X := hl.trans_le (mul_le_of_le_one_left hp.le h₁)
  refine ⟨⟨(div_le_iff₀ hR).mpr ?_,by linarith⟩,hx⟩
  rw [hl]
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hη).mp hr) hp.le]

end ExtensionGrid

end TetrominoDeposition.Cell
