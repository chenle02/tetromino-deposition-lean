/-
Le Chen. Joint measurability and bounds on sections. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripReadbackRows
public import TetrominoDeposition.Cell.StripFilmLaw
public import TetrominoDeposition.Cell.StripAverageLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripReadback

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {α : unitInterval}
  {Z : Counts × Bits → ℝ} {B : ℝ}

lemma average_meas (a l : Time) (v : SlideList) (W L : ℕ) (hz : Measurable Z) :
    Measurable (uncurry fun f => stripAverage W L (Z ∘ readChild a l v f)) := by
  have hu := hz.comp (readChild_meas a l v)
  exact (Finset.measurable_fun_sum (shifts L) fun j _ =>
    hu.comp (measurable_fst.prodMk ((move_rows_meas (-(j*(W:ℤ)))).comp measurable_snd))).div_const _

lemma mean_meas {μ : Measure Catalogue} [IsProbabilityMeasure μ]
    {V : Film → Catalogue → ℝ} {Y : Film → Catalogue}
    (hm : Measurable (uncurry V)) (hy : Measurable Y) (S : Set ℤ) :
    Measurable (fun f => rowMean μ S (V f) (Y f)) := by
  have h : Measurable (fun p : Film × Catalogue => V p.1 (takeRows S (Y p.1) p.2)) :=
    hm.comp (measurable_fst.prodMk
      ((select_meas S).comp ((hy.comp measurable_fst).prodMk measurable_snd)))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma section_bound (hc : MarkedClocks α ρ frames flags)
    (a l : Time) (v : SlideList) (hz : Measurable Z)
    (hb : ∀ᵐ f ∂ρ, |Z (frames f, flags f)| ≤ 2*B) :
    ∀ᵐ f ∂ρ, ∀ᵐ x ∂ρ.map tape, |Z (readChild a l v f x)| ≤ 2*B := by
  have ht : MeasurePreserving tape ρ (ρ.map tape) := ⟨tape_meas, rfl⟩
  have h := (refreshChild_mp hc a l v).quasiMeasurePreserving.ae hb
  filter_upwards [Measure.ae_ae_of_ae_prod h] with f hf
  have hm : Measurable (fun x => Z (readChild a l v f x)) :=
    (hz.comp (readChild_meas a l v)).comp measurable_prodMk_left
  apply film_test ht (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const)
  filter_upwards [hf] with g hg
  rw [comp_apply, readChild_tape]
  exact hg

end StripReadback

end TetrominoDeposition.Cell
