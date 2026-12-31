/-
Le Chen. Averaging independent blocks over all the clock counts. Book L:rc-late, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FreshIntervals.Target
public import TetrominoDeposition.Ring.ConditionalReturn.Interval
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring.Intervals

variable {Ω D E A : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [Countable D]
  [MeasurableSingletonClass D] [MeasurableSpace E] [MeasurableSpace A]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → D} {Z : Ω → E}

private lemma word_average (mx : Measurable X) (mz : Measurable Z) (hi : IndepFun X Z P)
    (f : D → E → A) (mf : ∀ d, Measurable (f d)) {S : Set A} (hs : MeasurableSet S) :
    P ((fun ω => f (X ω) (Z ω)) ⁻¹' S) = ∫⁻ ω, P ((f (X ω) ∘ Z) ⁻¹' S) ∂P := by
  let H := uncurry f ⁻¹' S
  have mu : Measurable (uncurry f) := measurable_from_prod_countable_right mf
  have mh : MeasurableSet H := mu hs
  have ma : Measurable (fun d => (P.map Z) (Prod.mk d ⁻¹' H)) := measurable_of_countable _
  change P ((fun ω => (X ω,Z ω)) ⁻¹' H) = _
  rw [← Measure.map_apply (mx.prodMk mz) mh,
    hi.map_prod_eq_prod_map_map mx.aemeasurable mz.aemeasurable,
    Measure.prod_apply mh,lintegral_map ma mx]
  exact lintegral_congr fun ω => Measure.map_apply mz (mf (X ω) hs)

/-- For fixed counts the blocks are independent, and each law depends
only on the corresponding increment. Average over the independent
increments. Only count vectors actually seen need give disjoint blocks. -/
lemma mixture {ι : Type*} (mx : Measurable X) (mz : Measurable Z) (hi : IndepFun X Z P)
    (m : ι → D → ℕ) (hind : iIndepFun (fun i => m i ∘ X) P)
    (f : ι → D → E → A) (mf : ∀ i d, Measurable (f i d))
    (ind : ∀ᵐ ω ∂P, iIndepFun (fun i => f i (X ω) ∘ Z) P)
    (base : ℕ → Ω → A) (lf : ∀ i d, IdentDistrib (f i d ∘ Z) (base (m i d)) P P) :
    iIndepFun (fun i ω => f i (X ω) (Z ω)) P := by
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr ?_
  intro s S hs
  let a (i : ι) (j : ℕ) := P (base j ⁻¹' S i)
  let Y (i : ι) (ω : Ω) := a i (m i (X ω))
  have iy : iIndepFun Y P := hind.comp a (fun _ => measurable_of_countable _)
  have my (i : ι) : Measurable (Y i) := (measurable_of_countable (a i ∘ m i)).comp mx
  let V (d : D) (z : E) (i : ι) := f i d z
  let U := ⋂ i ∈ s, (fun y : ι → A => y i) ⁻¹' S i
  have mu : MeasurableSet U := MeasurableSet.biInter s.countable_toSet fun i h =>
    measurable_pi_apply i (hs i h)
  have h := word_average mx mz hi V (fun d => Measurable.of_eval fun i => mf i d) mu
  simp only [U,preimage_iInter,← preimage_comp,comp_def,V] at h
  refine h.trans ((lintegral_congr_ae ?_).trans
    ((lintegral_prod_eq_prod_lintegral_of_indepFun s Y iy my).trans ?_))
  · filter_upwards [ind] with ω hω
    exact (hω.measure_inter_preimage_eq_mul s hs).trans (Finset.prod_congr rfl fun i his =>
      (lf i (X ω)).measure_mem_eq (hs i his))
  · refine Finset.prod_congr rfl fun i his => Eq.symm ?_
    exact (word_average mx mz hi (f i) (mf i) (hs i his)).trans (lintegral_congr fun ω =>
      (lf i (X ω)).measure_mem_eq (hs i his))

end TetrominoDeposition.Ring.Intervals
