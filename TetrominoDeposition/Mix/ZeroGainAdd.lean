/-
Le Chen. Under a local limit at fraction zero the mean gain is additive in the time: after s the
pinned profile has the same law and is independent of the later inputs.
-/
module

public import TetrominoDeposition.Mix.ZeroGain
import TetrominoDeposition.Mix.RedrawRoute
import TetrominoDeposition.Speed.DynamicsLaw
import TetrominoDeposition.Speed.CostMean
import TetrominoDeposition.Cell.RestartInputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroRays

open Graphical Cell Speed Ages ZeroScore

section Path

variable {n : Counts} {w : Noise}

/-- The pinned profile at the age s from the profile z.1, as a function of the inputs z.2. -/
def flowAt (v : ℝ) (s : Time) (z : Profile ℝ × (Counts × Noise)) : Profile ℝ :=
  repin fun y => noiseFlow 0 (z.2.1,z.2.2,fun i => z.1 i + v * i) y s - v * y

lemma flowAt_measurable (v : ℝ) (s : Time) : Measurable (flowAt v s) := by
  have m : Measurable fun z : Profile ℝ × (Counts × Noise) => fun i : ℤ => z.1 i + v * i :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).add_const _
  exact repin_continuous.measurable.comp (Measurable.of_eval fun y =>
    ((noiseFlow_measurable 0 y s).comp
      (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk m))).sub_const _)

lemma flowAt_step (h : Regular n w) (v : ℝ) (s : Time) (p : Profile ℝ) :
    flowAt v s (p,(n,w)) = repin (stepAt v s p (n,w)) := by
  simp only [flowAt]
  rw [reader_unique h (flow_path h.1 h.2 0 fun i => p i + v * i)]
  rfl

lemma flowAt_earlier (v : ℝ) (s : Time) (p : Profile ℝ) (x : Counts × Noise) :
    flowAt v s (p,earlier s x) = flowAt v s (p,x) := by
  simp only [flowAt, flow_earlier]

/-- The gain in s + t is the gain in s and the gain in t from the pinned profile at s. -/
lemma rise_add (h : Regular n w) (v : ℝ) (s t : Time) (i : ℤ) (p : Profile ℝ) :
    riseAt v (s+t) i (p,(n,w)) =
      riseAt v s i (p,(n,w)) + riseAt v t i (flowAt v s (p,(n,w)),later s (n,w)) := by
  have e : (fun j : ℤ => repin (stepAt v s p (n,w)) j + v * j) = fun j : ℤ =>
      reader (n,w,fun j => p j + v * j) j s + -stepAt v s p (n,w) 0 := by
    funext j
    simp only [repin, stepAt]
    ring
  have c := reader_const (h.later s) (fun j => reader (n,w,fun j => p j + v * j) j s)
    (-stepAt v s p (n,w) 0) i t
  rw [← reader_restart h] at c
  have r : riseAt v t i (flowAt v s (p,(n,w)),later s (n,w)) =
      stepAt v (s+t) p (n,w) i - stepAt v s p (n,w) i := by
    rw [riseAt,flowAt_step h]
    change reader ((later s (n,w)).1,(later s (n,w)).2,
      fun j : ℤ => repin (stepAt v s p (n,w)) j + v * j) i t - v * i -
        repin (stepAt v s p (n,w)) i = _
    rw [e,c]
    simp only [repin, stepAt]
    ring
  rw [r]
  simp only [riseAt]
  ring

end Path

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {W : S → Noise} {v : ℝ} {μ : Measure (Profile ℝ)} {g : ℝ → ℝ}

/-- **Restart from a local limit.** The pinned profile at s has the law μ and is independent of
the later inputs, which have the law of the inputs. -/
theorem restart_law (h : BrownianClocks P N W) (hl : SlopeLimit P N W v μ) (s : Time) :
    (μ.prod P).map (fun z => (flowAt v s (z.1,(N z.2,W z.2)),later s (N z.2,W z.2))) =
      μ.prod (P.map fun ω => (N ω,W ω)) := by
  have hμ := hl.1
  have mp := pair_measurable h
  let e : S → Counts × Noise := fun ω => earlier s (N ω,W ω)
  let l : S → Counts × Noise := fun ω => later s (N ω,W ω)
  have me : Measurable e := (earlier_measurable s).comp mp
  have ml : Measurable l := (later_measurable s).comp mp
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) me.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) ml.aemeasurable).2 inferInstance
  have ind : P.map (fun ω => (e ω,l ω)) = (P.map e).prod (P.map l) :=
    (indepFun_iff_map_prod_eq_prod_map_map me.aemeasurable ml.aemeasurable).1 (cut_indep h s)
  have mel : Measurable fun ω => (e ω,l ω) := me.prodMk ml
  have three : (μ.prod P).map (fun z => ((z.1,e z.2),l z.2)) = (μ.prod (P.map e)).prod (P.map l) := by
    have a : (μ.prod P).map (Prod.map id fun ω => (e ω,l ω)) = μ.prod ((P.map e).prod (P.map l)) := by
      rw [← Measure.map_prod_map μ P measurable_id mel,Measure.map_id,ind]
    have b := Measure.prodAssoc_prod (μ := μ) (ν := P.map e) (τ := P.map l)
    have c : ((μ.prod (P.map e)).prod (P.map l)) =
        (μ.prod ((P.map e).prod (P.map l))).map MeasurableEquiv.prodAssoc.symm := by
      rw [← b,Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable]
      simp
    rw [c,← a,Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_id.prodMap mel)]
    rfl
  have law : (μ.prod (P.map e)).map (flowAt v s) = μ := by
    have a : μ.prod (P.map e) = (μ.prod P).map (Prod.map id e) := by
      rw [← Measure.map_prod_map μ P measurable_id me,Measure.map_id]
    rw [a,Measure.map_map (flowAt_measurable v s) (measurable_id.prodMap me)]
    have inv := (limit_invariant h hl (s : ℝ)).map_eq
    refine Eq.trans (Measure.map_congr ?_) inv
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_clocks h)] with z hz
    change flowAt v s (z.1,earlier s (N z.2,W z.2)) = _
    rw [flowAt_earlier,flowAt_step hz,evolveAt_step hz,Real.toNNReal_coe]
  have whole : (fun z : Profile ℝ × S => (flowAt v s (z.1,(N z.2,W z.2)),later s (N z.2,W z.2))) =
      Prod.map (flowAt v s) id ∘ fun z => ((z.1,e z.2),l z.2) := by
    funext z
    change _ = (flowAt v s (z.1,earlier s (N z.2,W z.2)),later s (N z.2,W z.2))
    rw [flowAt_earlier]
  have mt : Measurable fun z : Profile ℝ × S => ((z.1,e z.2),l z.2) :=
    (measurable_fst.prodMk (me.comp measurable_snd)).prodMk (ml.comp measurable_snd)
  rw [whole,← Measure.map_map ((flowAt_measurable v s).prodMap measurable_id) mt,three,
    ← Measure.map_prod_map _ _ (flowAt_measurable v s) measurable_id,law,Measure.map_id]
  congr 1
  exact later_law h s

/-- The mean gain in time t at the site i from the law μ. -/
def gainMean (P : Measure S) (N : S → Counts) (W : S → Noise) (μ : Measure (Profile ℝ)) (v : ℝ)
    (i : ℤ) (t : Time) : ℝ := ∫ z, riseAt v t i (z.1,(N z.2,W z.2)) ∂μ.prod P

lemma rise_same (h : BrownianClocks P N W) [SFinite μ] (v t : ℝ) (i : ℤ) :
    (fun z : Profile ℝ × S => evolveAt (N z.2) (W z.2) v t z.1 i - z.1 i) =ᵐ[μ.prod P]
      fun z => riseAt v t.toNNReal i (z.1,(N z.2,W z.2)) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_clocks h)] with z hz
  rw [riseAt,evolveAt_step hz]

lemma rise_integrable (h : BrownianClocks P N W) (hg : IsSpeed 0 g) (hl : SlopeLimit P N W v μ)
    (t : Time) (i : ℤ) :
    Integrable (fun z : Profile ℝ × S => riseAt v t i (z.1,(N z.2,W z.2))) (μ.prod P) := by
  have hμ := hl.1
  have := (limit_gain h hg hl t.2 i).1.congr (rise_same h v t i)
  simpa only [NNReal.val_eq_coe, Real.toNNReal_coe] using this

/-- **The mean gain is additive.** -/
theorem gain_add (h : BrownianClocks P N W) (hg : IsSpeed 0 g) (hl : SlopeLimit P N W v μ)
    (i : ℤ) (s t : Time) :
    gainMean P N W μ v i (s+t) = gainMean P N W μ v i s + gainMean P N W μ v i t := by
  have hμ := hl.1
  have mp := pair_measurable h
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) mp.aemeasurable).2 inferInstance
  have mr := rise_measurable v t i
  let Φ : Profile ℝ × S → Profile ℝ × (Counts × Noise) := fun z =>
    (flowAt v s (z.1,(N z.2,W z.2)),later s (N z.2,W z.2))
  have mz : Measurable fun z : Profile ℝ × S => (z.1,(N z.2,W z.2)) :=
    measurable_fst.prodMk (mp.comp measurable_snd)
  have mΦ : Measurable Φ := ((flowAt_measurable v s).comp mz).prodMk
    ((later_measurable s).comp (mp.comp measurable_snd))
  have pm : μ.prod (P.map fun ω => (N ω,W ω)) =
      (μ.prod P).map fun z => (z.1,(N z.2,W z.2)) := by
    have := Measure.map_prod_map μ P measurable_id mp
    rw [Measure.map_id] at this
    exact this
  have law : (μ.prod P).map Φ = (μ.prod P).map fun z => (z.1,(N z.2,W z.2)) :=
    (restart_law h hl s).trans pm
  have i₂ : Integrable (fun z => riseAt v t i (Φ z)) (μ.prod P) := by
    have a : Integrable (riseAt v t i) ((μ.prod P).map Φ) := by
      rw [law]
      exact (integrable_map_measure mr.aestronglyMeasurable mz.aemeasurable).2
        (rise_integrable h hg hl t i)
    exact (integrable_map_measure mr.aestronglyMeasurable mΦ.aemeasurable).1 a
  have e₂ : ∫ z, riseAt v t i (Φ z) ∂μ.prod P = gainMean P N W μ v i t := by
    rw [← integral_map mΦ.aemeasurable mr.aestronglyMeasurable,law,
      integral_map mz.aemeasurable mr.aestronglyMeasurable]
    rfl
  rw [← e₂,gainMean,gainMean,← integral_add (rise_integrable h hg hl s i) i₂]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_clocks h)] with z hz
  exact rise_add hz v s t i z.1

lemma gain_nat (h : BrownianClocks P N W) (hg : IsSpeed 0 g) (hl : SlopeLimit P N W v μ)
    (i : ℤ) (t : Time) (m : ℕ) : gainMean P N W μ v i (m * t) = m * gainMean P N W μ v i t := by
  induction m with
  | zero =>
    have := gain_add h hg hl i 0 0
    rw [add_zero] at this
    simp only [Nat.cast_zero, zero_mul]
    linarith
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,gain_add h hg hl i,ih]
    push_cast
    ring

end TetrominoDeposition.Mix.ZeroRays
