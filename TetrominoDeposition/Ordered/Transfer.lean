module

public import TetrominoDeposition.Ordered.SelectionTarget
public import TetrominoDeposition.Ordered.Invariance

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F] {J b : ℕ}
  {P m : Measure Ω} {ν : Measure F} {w : Weights Ω} {B : Blocks Ω F J b}
  {U : Set Ω} {K θ : ℝ}

/-- Integrate a nonnegative bounded observable against any finite law. -/
lemma int_of_le {f : Ω → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    {C : ℝ} (hb : ∀ x, f x ≤ C) (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable f μ := by
  apply (integrable_const C).mono' hf.aestronglyMeasurable
  exact Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hn x)] using
    (show |f x| ≤ C from by rw [abs_of_nonneg (hn x)]; exact hb x)

/-- Restrict the successful inputs only. Past scores agree on each pair and
the output must pass the radius under consideration. -/
lemma Change.transport [IsFiniteMeasure m] {j : Fin J} {k : Fin b} {π : Measure (Ω × Ω)}
    (h : Change m ν B U K j k π) (hK : 0 < K) {f : Ω → ℝ}
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) {C : ℝ} (hb : ∀ x, f x ≤ C)
    (hp : ∀ᵐ z ∂π, f z.1 = f z.2)
    (hg : MeasurableSet (good ν (B.atRadius j k))) :
    (∫ x in U ∩ B.trial j k, f x ∂m) ≤ K * ∫ x in good ν (B.atRadius j k), f x ∂m := by
  let _ := h.finite
  let E := good ν (B.atRadius j k)
  have he : Measurable (E.indicator f) := hf.indicator hg
  have hn' : ∀ x, 0 ≤ E.indicator f x := fun x => indicator_nonneg (fun y _ => hn y) x
  have hfi : ∀ (μ : Measure Ω) [IsFiniteMeasure μ], Integrable f μ := fun μ _ => int_of_le hf hn hb μ
  calc
    _ ≤ ∫ x, f x ∂(π.map Prod.fst) :=
      integral_mono_measure h.lower (Eventually.of_forall hn) (hfi _)
    _ = ∫ z, f z.1 ∂π := integral_map_of_stronglyMeasurable measurable_fst hf.stronglyMeasurable
    _ = ∫ z, E.indicator f z.2 ∂π := by
      apply integral_congr_ae
      filter_upwards [h.success, hp] with z hz hz'
      rw [indicator_of_mem hz, hz']
    _ = ∫ x, E.indicator f x ∂(π.map Prod.snd) :=
      (integral_map_of_stronglyMeasurable measurable_snd he.stronglyMeasurable).symm
    _ ≤ ∫ x, E.indicator f x ∂(ENNReal.ofReal K • m) :=
      integral_mono_measure h.upper (Eventually.of_forall hn') (((hfi m).indicator hg).smul_measure ENNReal.ofReal_ne_top)
    _ = _ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hK.le, smul_eq_mul, integral_indicator hg]

end TetrominoDeposition.Ordered
