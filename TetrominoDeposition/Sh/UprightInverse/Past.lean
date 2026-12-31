/-
Le Chen. I9c. The common-past condition determines the pinned law. Adapted from
Goe/ConstantsProfile.lean, using the rate-free convergence of I3 in place of a quantitative
coupling estimate.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Flat
import TetrominoDeposition.Goe.ConstantsProfile
import Mathlib.MeasureTheory.Constructions.Projective

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Sh.Upright.Inverse

open Graphical Goe

universe u

/-- Both laws see the same limit for each restriction of the flat profile. -/
lemma flat_limit {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (h : Clocks P N) {σ : Measure (Profile ℝ)} [IsProbabilityMeasure σ]
    (hA : Equilibrium.Attains.{u} 0 σ) (hp : Tilts.CommonPast.{u} 0 σ) (J : Finset ℤ) :
    TendstoInDistribution (fun t ω => J.restrict (Ages.repin (xi (3/4) (N ω) t 0)))
      atTop J.restrict (fun _ => P) σ := by
  let Y := fun t (p : Profile ℝ × Ω) => Ages.repin (run (3/4) (N p.2) full 0 p.1 t)
  let F := fun t ω => Ages.repin (xi (3/4) (N ω) t 0)
  have hY : ∀ t, HasLaw (Y t) σ (σ.prod P) := hA.2.2.2.2.2 Ω P N h
  have mF (t : Time) : Measurable (F t) := by
    apply Measurable.of_eval
    intro i
    exact ((run_meas (fun x : ℤ => (0 : ℝ) * x) t i).comp h.1).sub
      ((run_meas (fun x : ℤ => (0 : ℝ) * x) t 0).comp h.1)
  let D := fun t (p : Profile ℝ × Ω) i => Equilibrium.bond N t 0 i p.2 -
    _root_.TetrominoDeposition.Speed.grad (run (3/4) (N p.2) full 0 p.1 t) i
  have step (t : Time) (p : Profile ℝ × Ω) (i : ℤ) :
      (F t p.2 (i+1) - Y t p (i+1)) - (F t p.2 i - Y t p i) = D t p i := by
    simp only [F, Y, D, Ages.repin, Equilibrium.bond, _root_.TetrominoDeposition.Speed.grad]
    ring
  have hD (i : ℤ) := hp Ω P N h 1 le_rfl ENNReal.one_ne_top i
  have sites := sites_of_steps (μ := σ.prod P) (l := atTop)
    (E := fun t p i => F t p.2 i - Y t p i)
    (fun t p => by simp only [F,Y,Ages.repin,sub_self])
    (fun i => Eventually.of_forall fun t => by
      simp only [step]
      exact ((hD i).1 t).integrable le_rfl)
    (fun i => by
      simp only [step]
      have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hD i).2
      rw [ENNReal.toReal_zero] at ht
      refine ht.congr' (Eventually.of_forall fun t => ?_)
      change (eLpNorm (fun p => D t p i) 1 (σ.prod P)).toReal = _
      have m : AEStronglyMeasurable (fun p => D t p i) (σ.prod P) := ((hD i).1 t).aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm m, ← integral_norm_eq_lintegral_eNorm m]
      rfl)
  let ρ : Profile ℝ → J → ℝ := fun Z i => Z i
  have mρ : Measurable ρ := Measurable.of_eval fun i => measurable_pi_apply (i : ℤ)
  have aY (r : ℝ≥0) : AEMeasurable (fun p => ρ (Y r p)) (σ.prod P) :=
    mρ.comp_aemeasurable (hY r).aemeasurable
  have aF (r : ℝ≥0) : AEMeasurable (fun p : Profile ℝ × Ω => ρ (F r p.2)) (σ.prod P) :=
    (mρ.comp_aemeasurable (mF r).aemeasurable).comp_snd
  have base : TendstoInDistribution (fun r p => ρ (Y r p)) atTop ρ (fun _ => σ.prod P) σ := by
    have id' (r : ℝ≥0) : IdentDistrib (fun p => ρ (Y r p)) ρ (σ.prod P) σ :=
      ⟨aY r, mρ.aemeasurable, by
        rw [← (hY r).map_eq, AEMeasurable.map_map_of_aemeasurable
          (by rw [(hY r).map_eq]; exact mρ.aemeasurable) (hY r).aemeasurable, (hY r).map_eq]
        rfl⟩
    exact tendstoInDistribution_of_identDistrib 0 (fun r => (id' 0).trans (id' r).symm) (id' 0)
  have main := tendstoInDistribution_of_tendstoInMeasure_sub
    (fun r (p : Profile ℝ × Ω) => ρ (F r p.2)) ρ base
    (tendstoInMeasure_of_coordinates
      (F := (fun r (p : Profile ℝ × Ω) => ρ (F r p.2)) - fun r p => ρ (Y r p))
      (fun r => ((aF r).sub (aY r)).aestronglyMeasurable)
      (fun j => (sites j).1) (fun j => (sites j).2)) aF
  -- back to the clock space
  refine tendsto_law_congr main fun r => ?_
  have e : IdentDistrib (@Prod.snd (Profile ℝ) Ω) id (σ.prod P) P :=
    ⟨measurable_snd.aemeasurable,measurable_id.aemeasurable,by
      rw [Measure.map_snd_prod,measure_univ,one_smul,Measure.map_id]⟩
  exact e.comp (mρ.comp (mF r))

/-- This keeps the threshold of the gradient estimate independent of the pinned law. -/
lemma past_unique {σ ν : Measure (Profile ℝ)}
    (a : Equilibrium.Attains.{u} 0 σ) (p : Tilts.CommonPast.{u} 0 σ)
    (a' : Equilibrium.Attains.{u} 0 ν) (p' : Tilts.CommonPast.{u} 0 ν) : σ = ν := by
  have := a.1
  have := a'.1
  obtain ⟨Ω,m,P,hP,N,h⟩ := clocks_exist.{u}
  refine IsProjectiveLimit.unique (P := fun J : Finset ℤ => ν.map J.restrict) (fun J => ?_)
    fun J => rfl
  exact tendstoInDistribution_unique _ (flat_limit h a p J) (flat_limit h a' p' J)

end TetrominoDeposition.Sh.Upright.Inverse
