/-
Le Chen. Uniqueness at both clocks through decay of the common-future error. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.TransitionMix
public import TetrominoDeposition.Ring.PastStationary
public import TetrominoDeposition.Ring.PoissonDecay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped Topology

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ] {g : Mark} {π τ : Measure (Surface L)}

lemma time_coupling (ha : Admissible L μ) (hg : Cell.interacting g)
    (hm : 0 < μ.real {g}) (t : Time) (π τ : Measure (Surface L))
    [IsProbabilityMeasure π] [IsProbabilityMeasure τ] {D : Set (Surface L)}
    (hd : MeasurableSet D) :
    (timeTransition μ t π).real D ≤
      (timeTransition μ t τ).real D + 2 * Real.exp (-resetChance L μ g*t/4) := by
  let ρ := resetChance L μ g
  obtain ⟨hp,hu⟩ := chance_bounds ha hm
  have hb : ρ ≤ 1/2 := hu.trans (by norm_num)
  have he := blockError_bounds L hp.le (show ρ ≤ 1 by linarith)
  have hi := bounded_sequence (P := poissonMeasure (L*t)) (count_mass_bdd μ τ D)
  have hj := bounded_sequence (P := poissonMeasure (L*t)) he
  rw [time_real t π hd,time_real t τ hd]
  refine le_trans ?_ (add_le_add_right (blockError_mean L hp hb t) _)
  rw [← integral_add hi hj]
  refine integral_mono (bounded_sequence (count_mass_bdd μ π D)) (hi.add hj) fun n => ?_
  refine (count_coupling ha hg hm n π τ hd).trans (add_le_add_right ?_ _)
  change (1-ρ)^(n/(2*L)) ≤ blockError L ρ n
  have hs : blockError L ρ n ^ 2 = (1-ρ)^(n/(2*L)) :=
    Real.sq_sqrt (pow_nonneg (by linarith) _)
  rw [← hs,sq]
  exact mul_le_of_le_one_right (he n).1 (he n).2

lemma time_le (ha : Admissible L μ) (hp : 0 < interactionMass μ)
    (hπ : TimeStationary μ π) (hτ : TimeStationary μ τ)
    {D : Set (Surface L)} (hd : MeasurableSet D) : π.real D ≤ τ.real D := by
  have : IsProbabilityMeasure π := hπ.1.1
  have : IsProbabilityMeasure τ := hτ.1.1
  obtain ⟨g,hg,hm⟩ := atom_of_mass hp
  let ρ := resetChance L μ g
  have hr : 0 < ρ := (chance_bounds ha hm).1
  have hc : Tendsto (fun t : Time => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have ht : Tendsto (fun t : Time => τ.real D + 2 * Real.exp (-ρ*t/4)) atTop (𝓝 (τ.real D)) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hc.const_mul_atTop (show 0 < ρ/4 by positivity))).const_mul 2
    simpa only [comp_def,div_mul_eq_mul_div,neg_div,neg_mul,mul_zero,add_zero] using
      (tendsto_const_nhds (x := τ.real D)).add h
  apply ge_of_tendsto ht
  exact Eventually.of_forall fun t => by
    simpa only [hπ.2 t,hτ.2 t,ρ] using time_coupling ha hg hm t π τ hd

lemma time_unique (ha : Admissible L μ) (hp : 0 < interactionMass μ)
    (hπ : TimeStationary μ π) (hτ : TimeStationary μ τ) : π = τ := by
  have : IsProbabilityMeasure π := hπ.1.1
  have : IsProbabilityMeasure τ := hτ.1.1
  refine Measure.ext fun D hd =>
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  exact le_antisymm (time_le ha hp hπ hτ hd) (time_le ha hp hτ hπ hd)

theorem invariantProfile : InvariantProfile := by
  intro L _ μ _ ha hp
  obtain ⟨π,hπ,hs⟩ := invariant_exists ha hp
  have ht := hπ.time ha
  exact ⟨π,hπ,hπ.count ha,ht,fun _ h => time_unique ha hp (h.time ha) ht,
    fun _ h => time_unique ha hp h ht,hs⟩

end TetrominoDeposition.Ring
