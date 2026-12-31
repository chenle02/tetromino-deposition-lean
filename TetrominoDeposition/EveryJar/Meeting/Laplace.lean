/-
Le Chen. L:jar-meeting, Chapter 13. An independent copy for the marks and then for the clocks gives
a Laplace bound conditional on each fixed ordinary path.
-/
module

public import TetrominoDeposition.EveryJar.Meeting.LaplaceCounts

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.EveryJar.Meeting

open Graphical Cell Cell.Retention

variable {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {t : Time} {O : JarHistory}
  {l : List (Key × ℤ)} {n : Counts}

def sample (O : JarHistory) (t : Time) (l : List (Key × ℤ)) (p : JarHistory × Bits) : ℝ :=
  Real.exp (-(jarRepeats O p.1 p.2 t l : ℝ))

lemma sample_meas (hr : JarRepeatReaders) (O : JarHistory) (t : Time)
    (l : List (Key × ℤ)) : Measurable (sample O t l) := by
  have mf : Measurable (fun a : JarHistory × Bits => ((O,a.1),a.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  exact (measurable_of_countable (fun j : ℕ => Real.exp (-(j:ℝ)))).comp
    (((hr t).1 l).comp mf)

lemma sample_int (hr : JarRepeatReaders) (O : JarHistory) (t : Time)
    (l : List (Key × ℤ)) (Q : Measure (JarHistory × Bits)) [IsFiniteMeasure Q] :
    Integrable (sample O t l) Q := by
  refine (integrable_const (1:ℝ)).mono' (sample_meas hr O t l).aestronglyMeasurable ?_
  filter_upwards with p
  rw [sample, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

omit [IsProbabilityMeasure μ] in
lemma laplace_int (h : Inputs μ P N B) (hr : JarRepeatReaders) (δ : unitInterval)
    (O : JarHistory) (t : Time) (l : List (Key × ℤ)) :
    Integrable (fun p : Ω × Bits => Real.exp (-(jarRepeats O (N p.1, B p.1) p.2 t l : ℝ)))
      (P.prod (coinLaw δ)) := by
  have m : Measurable (fun p : Ω × Bits => ((N p.1,B p.1),p.2)) :=
    ((h.1.1.prodMk h.2.1).comp measurable_fst).prodMk measurable_snd
  refine (integrable_const (1:ℝ)).mono' ((sample_meas hr O t l).comp m).aestronglyMeasurable ?_
  filter_upwards with p
  change ‖sample O t l ((N p.1,B p.1),p.2)‖ ≤ (1:ℝ)
  rw [sample, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

lemma laplace (h : Inputs μ P N B) (hr : JarRepeatReaders) (δ : unitInterval)
    {y : ℤ} (hp : jarPath O.1 O.2 t y (Ioc 0 t) l) :
    (∫ p : Ω × Bits, Real.exp (-(jarRepeats O (N p.1,B p.1) p.2 t l : ℝ))
        ∂P.prod (coinLaw δ)) ≤
      Real.exp (-(δ:ℝ) / 16384 * frequentTime μ O.1 O.2 t l) := by
  have g : ordered O t l := path_order (Subset.refl _) hp
  have hn : MeasurePreserving N P (P.map N) := ⟨h.1.1,rfl⟩
  have hb : MeasurePreserving B P (P.map B) := ⟨h.2.1,rfl⟩
  have hx : MeasurePreserving (fun ω => (N ω,B ω)) P ((P.map N).prod (P.map B)) :=
    ⟨h.1.1.prodMk h.2.1, h.2.2.1.map_prod_eq_prod_map_map
      h.1.1.aemeasurable h.2.1.aemeasurable⟩
  have : IsProbabilityMeasure (P.map B) :=
    (Measure.isProbabilityMeasure_map_iff h.2.1.aemeasurable).mpr inferInstance
  have h₁ := hx.prod (MeasurePreserving.id (coinLaw δ))
  have h₂ := ((hn.prod hb).prod (MeasurePreserving.id (coinLaw δ))).comp
    (left_assoc P P (coinLaw δ))
  let H := ((P.map N).prod (P.map B)).prod (coinLaw δ)
  have : IsFiniteMeasure H := by unfold H; rw [← h₁.map_eq]; infer_instance
  have hi := h₂.hasLaw.integrable_comp (sample_int hr O t l H)
  have hm := (sample_meas hr O t l).aestronglyMeasurable (μ:=H)
  refine ((h₁.hasLaw.integral_comp hm).trans
    ((h₂.hasLaw.integral_comp hm).symm.trans (integral_prod _ hi))).trans_le ?_
  rw [← weighted_exp h δ g]
  have hj : Integrable (fun ω => weighted μ δ O t l (N ω)) P := by
    refine (integrable_const (1:ℝ)).mono'
      ((weighted_meas μ δ O t l).comp h.1.1).aestronglyMeasurable ?_
    filter_upwards with ω
    have hq := weighted_bounds μ δ O t l (N ω)
    exact (Real.norm_of_nonneg hq.1).trans_le hq.2
  apply integral_mono_ae hi.integral_prod_left hj
  have hq : ∀ᵐ ω ∂P, quiet O t l (N ω) := by
    filter_upwards [ae_all_iff.mpr fun z : Key => quiet_at h.1 z.1 (stamp O.1 t z)] with ω hω
    exact fun z _ => hω z.1
  filter_upwards [regular_ae h.1,hq] with ω hrω hqω
  change (∫ p : Ω × Bits, Real.exp (-(jarRepeats O (N ω,B p.1) p.2 t l : ℝ))
      ∂P.prod (coinLaw δ)) ≤ _
  simp_rw [factor_product g hrω hqω]
  exact (marked_product h δ O _ (gapOrder.injective g hrω)).trans_eq
    (weighted_product μ δ g hrω)

end TetrominoDeposition.EveryJar.Meeting
