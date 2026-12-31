/-
Le Chen. Proof of `FractionLimits`: the model of step 2 exists at every fraction in [0,1].
-/
module

public import TetrominoDeposition.Mix.Frac.Noise
import TetrominoDeposition.Mix.BrownianExists
import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.Frac

open Graphical (Counts Time)
open Ages (Diagram)

universe u

lemma indep_pull {Ω Ω' ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    {P : Measure Ω} {Q : Measure Ω'} {q : Ω' → Ω} {f : ι → Ω → E}
    (h : MeasurePreserving q Q P) (mf : ∀ i, Measurable (f i)) (hi : iIndepFun f P) :
    iIndepFun (fun i => f i ∘ q) Q := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
  intro S A hA
  have e (i : ι) (hi : i ∈ S) : Q ((f i ∘ q) ⁻¹' A i) = P (f i ⁻¹' A i) := by
    rw [Set.preimage_comp, h.measure_preimage (mf i (hA i hi)).nullMeasurableSet]
  rw [Finset.prod_congr rfl e, ← hi S hA, ← h.measure_preimage
    (Finset.measurableSet_biInter S fun i hi => mf i (hA i hi)).nullMeasurableSet]
  congr 1
  ext ω
  simp

lemma rate_pull {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {Q : Measure Ω'} {q : Ω' → Ω} {N : Ω → ℤ → ℝ≥0 → ℕ} (h : MeasurePreserving q Q P)
    (hN : RateOne P N) : RateOne Q (N ∘ q) := by
  obtain ⟨m, p, s, i, l⟩ := hN
  have mt (j : ℤ) (t : ℝ≥0) : Measurable fun ω => N ω j t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply j).comp m)
  refine ⟨m.comp h.measurable, h.quasiMeasurePreserving.ae p,
    indep_pull h (fun j => (measurable_pi_apply j).comp m) s, fun j k t ht => ?_,
    fun j a b hab => ?_⟩
  · exact indep_pull h (fun _ => (mt j _).sub (mt j _)) (i j k t ht)
  · exact (l j a b hab).comp ⟨h.measurable.aemeasurable, h.map_eq⟩

/-- Rate-one clocks and independent Brownian motions exist on one space. -/
theorem brownian_exists : ∃ (S : Type u) (_ : MeasurableSpace S) (P : Measure S)
    (_ : IsProbabilityMeasure P) (N : S → ℤ → ℝ≥0 → ℕ) (W : S → ℤ → ℝ≥0 → ℝ),
    BrownianClocks P N W := by
  obtain ⟨S, _, P, _, W, mW, cW, iW, bW⟩ := brownianExistence.{u}.2 ℤ
  obtain ⟨S', _, P', _, N, -, hN, -⟩ := Cell.bits_exist.{u} 1
  have h₁ : MeasurePreserving Prod.fst (P'.prod P) P' := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (P'.prod P) P := measurePreserving_snd
  refine ⟨S' × S, inferInstance, P'.prod P, inferInstance, N ∘ Prod.fst, W ∘ Prod.snd,
    rate_pull h₁ hN, mW.comp measurable_snd, indepFun_prod hN.1 mW,
    indep_pull h₂ (fun i => (measurable_pi_apply i).comp mW) iW, fun i => ⟨⟨fun I => ?_⟩, ?_⟩⟩
  · exact ((bW i).hasLaw I).comp ⟨h₂.measurable.aemeasurable, h₂.map_eq⟩
  · exact .of_forall fun ω => (cW ω.2 i).1

/-- The model exists at every fraction. -/
theorem mix_exists (α : unitInterval) : ∃ (S : Type u) (_ : MeasurableSpace S) (P : Measure S)
    (_ : IsProbabilityMeasure P) (N : S → Counts) (W : S → Noise), MixNoise α P N W := by
  rcases (α.2.1 : (0 : ℝ) ≤ α).eq_or_lt with h | h
  · obtain ⟨S,i,P,hP,N,W,hm⟩ := brownian_exists.{u}
    refine ⟨S,i,P,hP,N,W,?_⟩
    rw [← h]
    exact brownian_mix hm
  · obtain ⟨S,i,P,hP,N,B,hm⟩ := Cell.bits_exist.{u} α
    exact ⟨S,i,P,hP,_,_,sticky_mix (⟨α,h,P,hP,N,B,hm⟩ : Diagram S)⟩

end TetrominoDeposition.Mix.Frac
