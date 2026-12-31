/-
Le Chen. T:sh-order, I15b. The common flat limit and uniqueness of the pinned law. Book,
Chapter 20. Adapted from Sh/AnchorMixedTransfer/Common.lean (SQ2 M2).
-/
module

public import TetrominoDeposition.Sh.UprightMixedTarget
public import TetrominoDeposition.Sh.Scores
public import TetrominoDeposition.Goe.ConstantsProfile
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace TetrominoDeposition.Sh.UprightTransfer

open Graphical Speed Ages

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}

def flatField (N : Ω → Counts) (t : Time) (ω : Ω) := xi (3/4) (N ω) t 0

lemma measurable_flat (hN : Measurable N) (t : Time) : Measurable (flatField N t) := by
  refine Measurable.of_eval fun i => ?_
  obtain ⟨R, hR, e⟩ := causal (3/4) 0 t i
  unfold flatField xi run
  simp_rw [e]
  exact hR.comp (((measurable_stopped t).comp (hN.prodMk measurable_const)).prodMk
    measurable_const)

variable [IsProbabilityMeasure P] {σ ν : Gaussian.Law}

/-- At each finite collection of sites, the *same* flat process converges in
law to the indicated coordinates. Use the site and finite-dimensional
lemmas of Goe.ConstantsProfile, here on the product with the profile first. -/
lemma common_limit (hN : Clocks P N) [IsProbabilityMeasure σ]
    (hs : Upright.Equilibrium.Attains.{u} 0 σ) (hc : Upright.Tilts.CommonPast.{u} 0 σ) (J : Finset ℤ) :
    TendstoInDistribution (fun t ω (i : J) => repin (flatField N t ω) i) atTop
      (fun X : Profile ℝ => J.restrict X) (fun _ => P) σ := by
  let Y := fun t (p : Profile ℝ × Ω) => repin (run (3/4) (N p.2) full 0 p.1 t)
  let F := fun t ω => repin (flatField N t ω)
  have hy (t : Time) : HasLaw (Y t) σ (σ.prod P) := hs.2.2.2.2.2 Ω P N hN t
  have hf (t : Time) : Measurable (F t) := by
    have m := measurable_flat hN.1 t
    exact Measurable.of_eval fun i => ((measurable_pi_apply i).comp m).sub
      ((measurable_pi_apply 0).comp m)
  let E := fun t (p : Profile ℝ × Ω) (i : ℤ) => F t p.2 i - Y t p i
  let D := fun i t (z : Profile ℝ × Ω) =>
    Upright.Equilibrium.bond N t 0 i z.2 - grad (run (3/4) (N z.2) full 0 z.1 t) i
  have step (i : ℤ) (t : Time) (p : Profile ℝ × Ω) :
      E t p (i+1) - E t p i = D i t p := by
    simp only [E, F, flatField, Y, D, repin, Upright.Equilibrium.bond, grad]
    ring
  have one (i : ℤ) : (∀ t, MemLp (D i t) 1 (σ.prod P)) ∧
      Tendsto (fun t => ∫ p, |D i t p| ∂σ.prod P) atTop (𝓝 0) := by
    obtain ⟨h, ht⟩ := hc Ω P N hN 1 le_rfl ENNReal.one_ne_top i
    refine ⟨h, ?_⟩
    have lim : Tendsto (fun t => lpNorm (D i t) 1 (σ.prod P)) atTop (𝓝 0) := by
      simpa only [ENNReal.toReal_zero, Function.comp_def, lpNorm, D] using
        (ENNReal.tendsto_toReal (a := 0) ENNReal.zero_ne_top).comp ht
    have eq (t : Time) := lpNorm_one_eq_integral_norm (h t).aestronglyMeasurable
    simp only [Real.norm_eq_abs] at eq
    exact lim.congr eq
  have sites := Goe.sites_of_steps (μ := σ.prod P) (l := atTop) (E := E)
    (fun t p => by simp [E, F, Y, repin])
    (fun i => by simp_rw [step]; exact .of_forall fun t => ((one i).1 t).integrable le_rfl)
    (fun i => by simp_rw [step]; exact (one i).2)
  let ρ : Profile ℝ → J → ℝ := fun X => J.restrict X
  have mρ : Measurable ρ := Measurable.of_eval fun i => measurable_pi_apply (i : ℤ)
  have mY (t : Time) := mρ.comp_aemeasurable (hy t).aemeasurable
  have mF (t : Time) : AEMeasurable (fun p : Profile ℝ × Ω => ρ (F t p.2)) (σ.prod P) :=
    ((mρ.comp (hf t)).comp measurable_snd).aemeasurable
  have law : HasLaw ρ (σ.map ρ) σ := ⟨mρ.aemeasurable, rfl⟩
  have base : TendstoInDistribution (fun t p => ρ (Y t p)) atTop ρ (fun _ => σ.prod P) σ :=
    tendstoInDistribution_of_identDistrib 0
      (fun t => (law.comp (hy 0)).identDistrib (law.comp (hy t)))
      ((law.comp (hy 0)).identDistrib law)
  have main := tendstoInDistribution_of_tendstoInMeasure_sub
    (fun t (p : Profile ℝ × Ω) => ρ (F t p.2)) ρ base
    (Goe.tendstoInMeasure_of_coordinates
      (F := (fun t (p : Profile ℝ × Ω) => ρ (F t p.2)) - fun t p => ρ (Y t p))
      (fun t => ((mF t).sub (mY t)).aestronglyMeasurable)
      (fun j => (sites j).1) (fun j => (sites j).2)) mF
  refine Goe.tendsto_law_congr main fun t => ?_
  have fl : HasLaw (ρ ∘ F t) (P.map (ρ ∘ F t)) P := ⟨(mρ.comp (hf t)).aemeasurable, rfl⟩
  exact (fl.comp (show HasLaw Prod.snd P (σ.prod P) from measurePreserving_snd.hasLaw)).identDistrib fl

/-- Only the pinned law is unique. No joint coupling of the two limits is assumed. -/
theorem law_eq (hN : Clocks P N)
    (hν : Upright.Equilibrium.Attains.{u} 0 ν) (pν : Upright.Tilts.CommonPast.{u} 0 ν)
    (hσ : Upright.Equilibrium.Attains.{u} 0 σ) (pσ : Upright.Tilts.CommonPast.{u} 0 σ) : ν = σ := by
  let _ := hν.1
  let _ := hσ.1
  refine IsProjectiveLimit.unique (P := fun J : Finset ℤ => σ.map J.restrict)
    (fun J => ?_) fun J => rfl
  exact tendstoInDistribution_unique _ (common_limit hN hν pν J) (common_limit hN hσ pσ J)

end TetrominoDeposition.Sh.UprightTransfer
