/-
Le Chen. Row 6B: proof of `Ring.LawTransfer`. Every clause of the two tables except plain
measurability is a clause about the law of the surface.
-/
module

public import TetrominoDeposition.Ring.LawTransfer.Target
public import TetrominoDeposition.Ring.StationaryStep
public import TetrominoDeposition.Ring.Observe
public import TetrominoDeposition.Ring.SpreadClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.Ring

open Graphical Crossover

attribute [local instance] Lift.wordSpace Lift.wordSingleton

namespace LawTransfer

variable {L : ℕ} [NeZero L] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} {H : Ω → Surface L} {H' : Ω' → Surface L}

omit [NeZero L] in
lemma col_meas : Measurable (fun h : Surface L => h 0) := measurable_pi_apply 0

omit [NeZero L] in
lemma rotate_meas (d : ZMod L) : Measurable (rotate d : Surface L → Surface L) :=
  Measurable.of_eval fun x => measurable_pi_apply (x + d)

omit [NeZero L] in
/-- A centred readout has the same law on both sides. -/
lemma centred (hd : IdentDistrib H H' P P') (x : Surface L → ℝ) (mx : Measurable x) :
    IdentDistrib (fun ω => x (H ω) - ∫ ξ, x (H ξ) ∂P)
      (fun ω => x (H' ω) - ∫ ξ, x (H' ξ) ∂P') P P' := by
  have e : ∫ ξ, x (H ξ) ∂P = ∫ ξ, x (H' ξ) ∂P' := (hd.comp mx).integral_eq
  have key : (fun ω => x (H' ω) - ∫ ξ, x (H' ξ) ∂P') =
      (fun h => x h - ∫ ξ, x (H ξ) ∂P) ∘ H' := by
    funext ω
    simp only [comp_apply, e]
  rw [key]
  exact hd.comp (mx.sub_const _)

lemma statistics_of (hd : IdentDistrib H H' P P') (mh : Measurable H')
    (hs : Statistics P H) : Statistics P' H' := by
  obtain ⟨_, hrot, hcol, hmean, hw, hv⟩ := hs
  refine ⟨mh, fun d => ?_, fun x => ?_, ?_, ?_, ?_⟩
  · exact ((hd.comp (rotate_meas d)).symm.trans (hrot d)).trans hd
  · exact (hd.comp (measurable_pi_apply x)).memLp_snd (hcol x)
  · exact (hd.comp measurable_mean).memLp_snd hmean
  · exact (hd.comp measurable_widthSq).integrable_snd hw
  · have eV : variance (fun ω => (H ω 0 : ℝ)) P = variance (fun ω => (H' ω 0 : ℝ)) P' :=
      (hd.comp col_meas).variance_eq
    have eD : ∫ ω, widthSq (H ω) ∂P = ∫ ω, widthSq (H' ω) ∂P' :=
      (hd.comp measurable_widthSq).integral_eq
    have eU : variance (mean ∘ H) P = variance (mean ∘ H') P' :=
      (hd.comp measurable_mean).variance_eq
    rw [← eV, ← eD, ← eU]
    exact hv

lemma poisson_table (hd : IdentDistrib H H' P P') (mh : Measurable H')
    {B : ℝ → ℝ} {T t k K : ℝ} (h : PoissonEstimates.table P H B T t k K) :
    PoissonEstimates.table P' H' B T t k K := by
  obtain ⟨hs, hX, hY, hX4, hY4, he, hl⟩ := h
  have cX := centred hd (fun h : Surface L => h 0) col_meas
  have cY := centred hd (mean (L := L)) measurable_mean
  have eX4 : lpNorm (fun ω => (H ω 0 : ℝ) - ∫ ξ, (H ξ 0 : ℝ) ∂P) 4 P =
      lpNorm (fun ω => (H' ω 0 : ℝ) - ∫ ξ, (H' ξ 0 : ℝ) ∂P') 4 P' :=
    congrArg ENNReal.toReal (cX.eLpNorm_eq 4)
  have eY4 : lpNorm (fun ω => (mean ∘ H) ω - ∫ ξ, (mean ∘ H) ξ ∂P) 4 P =
      lpNorm (fun ω => (mean ∘ H') ω - ∫ ξ, (mean ∘ H') ξ ∂P') 4 P' :=
    congrArg ENNReal.toReal (cY.eLpNorm_eq 4)
  have eV : variance (fun ω => (H ω 0 : ℝ)) P = variance (fun ω => (H' ω 0 : ℝ)) P' :=
    (hd.comp col_meas).variance_eq
  have eD : ∫ ω, widthSq (H ω) ∂P = ∫ ω, widthSq (H' ω) ∂P' :=
    (hd.comp measurable_widthSq).integral_eq
  have eU : variance (mean ∘ H) P = variance (mean ∘ H') P' :=
    (hd.comp measurable_mean).variance_eq
  refine ⟨statistics_of hd mh hs,
    (hd.comp col_meas).integrable_snd hX,
    (hd.comp measurable_mean).integrable_snd hY,
    cX.memLp_snd hX4, cY.memLp_snd hY4, fun ht => ?_, fun ht => ?_⟩
  · rw [← eV, ← eD, ← eU, ← eX4, ← eY4]
    exact he ht
  · rw [← eV, ← eD, ← eU, ← eX4, ← eY4]
    exact hl ht

lemma crossover_table (hd : IdentDistrib H H' P P') {c C t : ℝ}
    (h : Crossover.table P H c C t) : Crossover.table P' H' c C t := by
  obtain ⟨hw, hX, hY, he, hl⟩ := h
  have eV : variance (fun ω => (H ω 0 : ℝ)) P = variance (fun ω => (H' ω 0 : ℝ)) P' :=
    (hd.comp col_meas).variance_eq
  have eD : ∫ ω, widthSq (H ω) ∂P = ∫ ω, widthSq (H' ω) ∂P' :=
    (hd.comp measurable_widthSq).integral_eq
  have eU : variance (mean ∘ H) P = variance (mean ∘ H') P' :=
    (hd.comp measurable_mean).variance_eq
  refine ⟨(hd.comp measurable_widthSq).integrable_snd hw,
    (hd.comp col_meas).memLp_snd hX,
    (hd.comp measurable_mean).memLp_snd hY, fun ht => ?_, fun ht => ?_⟩
  · rw [← eV, ← eD, ← eU]
    exact he ht
  · rw [← eV, ← eD, ← eU]
    exact hl ht

theorem fixed_law (α : unitInterval) : fixedLaw.{u} L α := by
  intro S S' _ _ P P' _ _ Z Z' hz hz' n
  have hd : IdentDistrib Z Z' P P' :=
    ⟨hz.1.aemeasurable, hz'.1.aemeasurable, hz.stream.map_eq.trans hz'.stream.map_eq.symm⟩
  exact hd.comp ((height_meas L).comp (measurable_const.prodMk measurable_id))

theorem poisson_law (α : unitInterval) : poissonLaw.{u} L α := by
  intro Ω _ P _ w t hw S _ Q _ Z hz J mj hi hj
  have mr : Measurable (fun v : List (Letter L) => run v 0) := measurable_of_countable _
  exact (hw S Q Z hz J mj hi hj).comp mr

theorem table_law : tableLaw.{u} L := by
  intro Ω Ω' _ _ P P' _ _ H H' hd mh
  exact ⟨fun B T t k K h => poisson_table hd mh h, fun c C t h => crossover_table hd h⟩

end LawTransfer

open LawTransfer in
theorem lawTransfer : LawTransfer.{u} := by
  intro L _ α
  refine ⟨fixed_law α, poisson_law α, table_law, ?_⟩
  intro Ω _ P _ w t B T k K hw tab S _ Q _ Z hz J mj hi hj
  have hd := poisson_law α Ω P w t hw S Q Z hz J mj hi hj
  have mh : Measurable (fun ξ => height (Z ξ) (J ξ)) := (height_meas L).comp (mj.prodMk hz.1)
  exact (table_law Ω S P Q _ _ hd.symm mh).1 B T t k K tab

end TetrominoDeposition.Ring
