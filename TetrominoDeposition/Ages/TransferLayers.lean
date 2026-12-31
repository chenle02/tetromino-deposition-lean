/-
Le Chen. Integrating the comparison of the two tails. Book, Chapter 14.
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}

lemma transfer_sup_integrable {S : ℤ → Ω → ℝ} (hi : ∀ x, Integrable (S x) P)
    (F : Finset ℤ) (hn : F.Nonempty) :
    Integrable (fun ω => F.sup' hn (fun x => S x ω)) P := by
  induction F using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hn).elim
  | @insert x F _ ih =>
    by_cases h : F.Nonempty
    · simp only [Finset.sup'_insert h]
      exact (hi x).sup (ih h)
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp h
      simpa only [Finset.insert_empty, Finset.sup'_singleton] using hi x

lemma transfer_layer_integrable (hi : Integrable f P) (hf : 0 ≤ᵐ[P] f) :
    IntegrableOn (fun z : ℝ => P.real {ω | z < f ω}) (Ioi 0) volume := by
  have hm : Measurable (fun z : ℝ => P {ω | z < f ω}) :=
    Antitone.measurable (fun _ _ hst => measure_mono fun _ h => lt_of_le_of_lt hst h)
  apply integrable_toReal_of_lintegral_ne_top hm.aemeasurable
  rw [← lintegral_eq_lintegral_meas_lt P hf hi.aemeasurable]
  exact hi.lintegral_lt_top.ne

lemma transfer_layers (hi : Integrable f P) (hf : 0 ≤ᵐ[P] f)
    (hj : Integrable g P) (hg : 0 ≤ᵐ[P] g)
    (ht : ∀ z : ℝ, 0 < z → P.real {ω | z < f ω} * (3/4) ≤ P.real {ω | z < g ω}) :
    (∫ ω, f ω ∂P) * (3/4) ≤ ∫ ω, g ω ∂P := by
  rw [hi.integral_eq_integral_meas_lt hf, hj.integral_eq_integral_meas_lt hg,
    ← integral_mul_const]
  apply integral_mono_ae ((transfer_layer_integrable hi hf).integrable.mul_const _)
    (transfer_layer_integrable hj hg).integrable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  exact ht z hz

end TetrominoDeposition.Ages.Diagram
