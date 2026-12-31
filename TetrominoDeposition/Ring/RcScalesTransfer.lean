/-
Le Chen. The ring estimates in terms of the line scales on a new sample space.
At each observation the law of the surface determines the three readouts.
-/
module

public import TetrominoDeposition.Ring.RcScalesTarget
public import TetrominoDeposition.Ring.CommonLimits.Experiment
public import TetrominoDeposition.Ring.StationaryStep
public import TetrominoDeposition.Ring.SpreadClosure
public import TetrominoDeposition.Ring.VelocityTransfer.Proof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

open Graphical

section

universe u w

variable {L : ℕ} [NeZero L] {S : Type w} {Ω : Type u} [MeasurableSpace S] [MeasurableSpace Ω]
  {Q : Measure S} {P : Measure Ω}

/-- Equality in law preserves the moment conditions and both rows, including their overlap at T. -/
lemma ScaleTable.of_identDistrib {H : S → Surface L} {G : Ω → Surface L}
    {B : ℝ → ℝ} {T t k K : ℝ} (h : ScaleTable Q H B T t k K) (hd : IdentDistrib H G Q P) :
    ScaleTable P G B T t k K := by
  have hw := hd.comp measurable_widthSq
  have hx : IdentDistrib (fun ω => H ω 0) (fun ω => G ω 0) Q P :=
    hd.comp (measurable_pi_apply 0)
  have hm := hd.comp measurable_mean
  have ew : (∫ ω, widthSq (H ω) ∂Q) = ∫ ω, widthSq (G ω) ∂P := hw.integral_eq
  refine ⟨hw.integrable_snd h.1, hx.memLp_snd h.2.1, hm.memLp_snd h.2.2.1, ?_⟩
  rw [← ew, ← hx.variance_eq, ← hm.variance_eq]
  exact h.2.2.2

/-- At each index both variances agree, so the two normalized limits keep their common rate. -/
lemma Crossover.limits.of_identDistrib {ι : Type} [Preorder ι] {H : ι → S → Surface L}
    {G : ι → Ω → Surface L} {d : ι → ℝ} {r : ℝ} (h : Crossover.limits Q H d r)
    (hd : ∀ i, IdentDistrib (H i) (G i) Q P) : Crossover.limits P G d r := by
  refine ⟨h.1.congr fun i => ?_, h.2.congr fun i => ?_⟩
  · exact congrArg (· / d i) ((hd i).comp (measurable_pi_apply 0)).variance_eq
  · exact congrArg (· / d i) ((hd i).comp measurable_mean).variance_eq

end

/-- Compare with one experiment in the source universe. At Poisson time only the joint law
of the stream and the count at that time enters the height. -/
theorem ScaleExperiments.changeUniverse.{u, w} {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    {α : unitInterval} {B : ℝ → ℝ} {T s k K σ₂ : ℝ}
    (h : ScaleExperiments.{w} L α B T s k K σ₂) : ScaleExperiments.{u} L α B T s k K σ₂ := by
  obtain ⟨S, m, Q, hQ, X, N, hX, hN⟩ := CommonLimits.witness.{w} α L hL
  obtain ⟨count, countLimit, clock⟩ := h S Q X hX
  intro Ω _ P _ Z hZ
  have fixed (n : ℕ) :
      IdentDistrib (fun ω => height (X ω) n) (fun ω => height (Z ω) n) Q P :=
    (hX.stream.identDistrib hZ.stream).comp
      ((height_meas L).comp (measurable_const.prodMk measurable_id))
  refine ⟨fun n hn => (count n hn).of_identDistrib (fixed n),
    countLimit.of_identDistrib fixed, ?_⟩
  intro J hJ
  have timed (t : Time) :
      IdentDistrib (fun ω => height (X ω) (N t ω)) (fun ω => height (Z ω) (J t ω)) Q P := by
    have left := (hN t).2.1.hasLaw_prod (hN t).2.2 hX.stream
    have right := (hJ t).2.1.hasLaw_prod (hJ t).2.2 hZ.stream
    exact (left.identDistrib right).comp (height_meas L)
  obtain ⟨time, timeLimit⟩ := clock N hN
  exact ⟨fun t ht => (time t ht).of_identDistrib (timed t), timeLimit.of_identDistrib timed⟩

/-- A single marked realization identifies the common line speed in both universes.
Keep the inverse scale, the matching times, the stationary laws and all the rates. -/
theorem RcScales.changeUniverse.{u, w} (h : RcScales.{w}) : RcScales.{u} := by
  intro α hα
  obtain ⟨v, B, hv, inv, unique, inputs, L₀, s, k, K, h₀, hs, hk, hkK, pos, mono, each⟩ :=
    h α hα
  obtain ⟨S, m, Q, hQ, X, Y, hXY⟩ := inputs
  have same : Cell.CommonVelocityOn.{u} α (Cell.velocity Q X (Cell.marks ∘ Y)) :=
    (velocityTransfer α S Q X Y hXY).1
  refine ⟨v, B, ?_, inv, unique, Cell.bits_exist α, L₀, s, k, K, h₀, hs, hk, hkK, pos, mono, ?_⟩
  · intro Ω _ P _ N M hNM
    exact (same Ω P N M hNM).trans (hv S Q X Y hXY)
  intro L _ hL
  obtain ⟨T, σ₂, hT, sq, root, speed, stationary, rate, launch, experiments⟩ := each L hL
  refine ⟨T, σ₂, hT, sq, root, ?_, stationary, rate, launch,
    experiments.changeUniverse (by omega)⟩
  intro Ω _ P _ N M hNM
  rw [same Ω P N M hNM]
  exact speed S Q X Y hXY

end TetrominoDeposition.Ring
