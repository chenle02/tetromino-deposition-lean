/-
Le Chen. The late bounds pass to the stationary width at fixed circumference. Book
P:rc-poisson, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PoissonEstimates.Prefix
public import TetrominoDeposition.Ring.InvariantClosure
public import TetrominoDeposition.Ring.RelaxationClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.PoissonEstimates

open Graphical Lift

private lemma limit_of_decay {D : Time → ℝ} {z ρ : ℝ} (C : ℝ) (hρ : 0 < ρ)
    (he : ∀ t, |D t - z| ≤ C * Real.exp (-ρ * t / 4)) :
    Tendsto D atTop (𝓝 z) := by
  have hc : Tendsto (fun t : Time => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have ht : Tendsto (fun t : Time => C * Real.exp (-ρ * t / 4)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hc.const_mul_atTop (show 0 < ρ/4 by positivity))).const_mul C
    simpa only [comp_def,div_mul_eq_mul_div,neg_div,neg_mul,mul_zero] using h
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) ht
  rw [Real.dist_eq]
  exact he t

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ} [NeZero L]

/-- The relaxation rate may depend on L. Only the two bounds on the
late row are retained in the stationary limit. -/
lemma stationary (hm : MarkedClocks α P N M) (ha : 0 < (α:ℝ)) (hL : 6 ≤ L)
    {B : ℝ → ℝ} {T s k K : ℝ}
    (h : ∀ t : Time, s ≤ (t:ℝ) →
      table P (fun ω => run (word L (N ω) (M ω) t) 0) B T t k K) :
    ∃ π : Measure (Surface L), Stationary (Cell.cellLaw α) π ∧
      TimeStationary (Cell.cellLaw α) π ∧ Integrable widthSq π ∧
      Crossover.bounds k K (saturated π) (L:ℝ) := by
  have had := cell_admissible (show 3 ≤ L by omega) α
  have hp : 0 < interactionMass (Cell.cellLaw α) := by
    rwa [interactionMass,Cell.cell_mass]
  obtain ⟨π,hπ,_,ht,_,_,hs⟩ := invariantProfile L _ had hp
  refine ⟨π,hπ,ht,hs.1,?_⟩
  obtain ⟨g,hg,hg'⟩ := atom_of_mass hp
  obtain ⟨hz,hi⟩ := marked_letters L hm
  have mk := (colourRanks_law L hm).1
  let D := fun t : Time => ∫ ω, widthSq (run (word L (N ω) (M ω) t) 0) ∂P
  have hd : Tendsto D atTop (𝓝 (saturated π)) := by
    refine limit_of_decay (4 * rangeBound L (Cell.cellLaw α)) (chance_bounds had hg').1 ?_
    intro t
    exact width_time had hπ hg hg' hz (N := fun ω => total (sites L (N ω)) t)
      mk.eval (hi.comp (measurable_pi_apply t) measurable_id) t (total_law L hm.1 t)
  have hc : Tendsto (fun t : Time => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have tail : ∀ᶠ t : Time in atTop, Crossover.bounds k K (D t) (L:ℝ) := by
    filter_upwards [hc.eventually (eventually_ge_atTop s),
      hc.eventually (eventually_ge_atTop T)] with t hts htT
    exact ((h t hts).2.2.2.2.2.2 htT).1
  exact ⟨ge_of_tendsto hd (tail.mono fun _ ht' => ht'.1),
    le_of_tendsto hd (tail.mono fun _ ht' => ht'.2)⟩

end TetrominoDeposition.Ring.PoissonEstimates
