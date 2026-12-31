/-
Lift the single clock of CountingPath/OneClock to any requested universe, take independent copies on
the integer line, and draw an independent product of arbitrary marks.
-/
module

public import TetrominoDeposition.Graphical.Target
public import TetrominoDeposition.CountingPath.OneClock

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped NNReal

namespace TetrominoDeposition.Graphical

/-- Pull back a family of independent records along a measure-preserving map. -/
lemma pull_indep {ι Ω S A : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace A] {P : Measure Ω} {Q : Measure S}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p : Ω → S} (hp : MeasurePreserving p P Q) {f : ι → S → A}
    (hm : ∀ i, Measurable (f i)) (h : iIndepFun f Q) :
    iIndepFun (fun i ω => f i (p ω)) P := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => (hm i).comp hp.measurable)).mpr
  have eq {u : S → A} (hu : Measurable u) :
      P.map (u ∘ p) = Q.map u := by rw [← Measure.map_map hu hp.measurable, hp.map_eq]
  change P.map ((fun s i => f i s) ∘ p) = _
  rw [← Measure.map_map (Measurable.of_eval hm) hp.measurable, hp.map_eq]
  simp_rw [fun i => eq (hm i)]
  exact (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp h

lemma eval_preserving {ι A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (i : ι) :
    MeasurePreserving (fun x : ι → A => x i) (Measure.infinitePi fun _ => μ) μ :=
  ⟨measurable_pi_apply _, Measure.infinitePi_map_eval _ i⟩

lemma pilot_increments {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {p : S → CountingPath.Record} (hp : MeasurePreserving p P CountingPath.raw) :
    HasIndepIncrements (fun t ω => CountingPath.path (p ω) t) P := by
  intro k t ht
  refine pull_indep hp ?_ (CountingPath.path_independent k t ht)
  exact fun _ => CountingPath.path_measurable.eval.sub CountingPath.path_measurable.eval

/-- The measure of the single clock lives in Type 0. Lift its sample space before forming the
product, without changing any observable law. -/
theorem inputs_exist.{u} (μ : Measure Mark) [IsProbabilityMeasure μ] : Realizable.{u} μ := by
  let S := ULift.{u} CountingPath.Record
  let e : S ≃ᵐ CountingPath.Record := MeasurableEquiv.ulift
  let ν := CountingPath.raw.map e.symm
  have he : MeasurePreserving e ν CountingPath.raw := MeasurableEquiv.measurePreserving_symm _ e.symm
  have : IsProbabilityMeasure ν := he.hasLaw.isProbabilityMeasure
  let X := ℤ → S
  let Q : Measure X := Measure.infinitePi fun _ => ν
  let R : Measure Marks := Measure.infinitePi fun _ => μ
  have : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have : IsProbabilityMeasure R := by unfold R; infer_instance
  let P := Q.prod R
  let N : X × Marks → Counts := fun ω a => CountingPath.path (e (ω.1 a))
  have hπ : MeasurePreserving Prod.fst P Q := measurePreserving_fst
  have hβ : MeasurePreserving Prod.snd P R := measurePreserving_snd
  have hcoord (i : ℤ) : MeasurePreserving (fun ω : X × Marks => e (ω.1 i)) P CountingPath.raw :=
    he.comp ((eval_preserving ν i).comp hπ)
  have hN : Measurable (fun x : X => fun i => CountingPath.path (e (x i))) :=
    Measurable.of_eval fun i => CountingPath.path_measurable.comp (e.measurable.comp (measurable_pi_apply i))
  refine ⟨X × Marks, inferInstance, P, inferInstance, N, Prod.snd, ?_, measurable_snd,
    indepFun_prod hN measurable_id, ?_, ?_⟩
  · refine ⟨hN.comp measurable_fst, ae_all_iff.mpr fun i => ?_, ?_,
      fun i => pilot_increments (hcoord i), fun i _ _ h =>
        (CountingPath.path_increment h).comp (hcoord i).hasLaw⟩
    · apply (hcoord i).quasiMeasurePreserving.ae
        (p := fun x => CountingPath.path x 0 = 0 ∧ Monotone (CountingPath.path x) ∧ IsCadlag (CountingPath.path x))
      filter_upwards [CountingPath.path_eq 0, CountingPath.raw_zero] with x hx h₀
      exact ⟨hx.trans h₀, CountingPath.path_mono x, CountingPath.path_cadlag x⟩
    · refine pull_indep hπ (fun _ => hN.eval) ?_
      exact iIndepFun_infinitePi (X := fun _ x => CountingPath.path (e x))
        (fun _ => CountingPath.path_measurable.comp e.measurable)
  · exact pull_indep hβ (fun i => measurable_pi_apply i)
      (iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id))
  · exact fun i => ((eval_preserving μ i).comp hβ).hasLaw

end TetrominoDeposition.Graphical
