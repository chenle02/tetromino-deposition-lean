/-
Le Chen. The independent flat restart after the first launch. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.PeakStationary
public import TetrominoDeposition.Ring.LagBound
public import TetrominoDeposition.Ring.Forget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ] {π : Measure (Surface L)}

def restarted (j : ℕ) (p : Surface L × Stream L) : ℝ :=
  delta j (0,later 1 p.2)

lemma split_head (μ : Measure Mark) [IsProbabilityMeasure μ] (π : Measure (Surface L))
    [IsProbabilityMeasure π] :
    MeasurePreserving (fun p : Surface L × Stream L => ((p.1,p.2 0),later 1 p.2))
      (π.prod (streamLaw L μ)) ((π.prod (letterLaw L μ)).prod (streamLaw L μ)) :=
  (MeasurePreserving.symm _ (measurePreserving_prodAssoc π (letterLaw L μ) (streamLaw L μ))).comp
    ((MeasurePreserving.id π).prod (split_preserving L μ))

lemma restart_independent (μ : Measure Mark) [IsProbabilityMeasure μ] (π : Measure (Surface L))
    [IsProbabilityMeasure π] (j : ℕ) :
    IndepFun (delta 0) (restarted j) (π.prod (streamLaw L μ)) := by
  have mp := split_head μ π
  have h := (indepFun_iff_hasLaw_prodMk_prod (measurePreserving_fst.comp mp).hasLaw
    (measurePreserving_snd.comp mp).hasLaw).mpr mp.hasLaw
  have mf : Measurable (fun p : Surface L × Letter L => bump (relative p.1) p.2) :=
    measurable_from_prod_countable_left fun a =>
      ((measurable_peak.comp (launch_meas a)).sub measurable_peak).comp relative_meas
  have mr : Measurable (fun z : Stream L => delta j (0,z)) :=
    (delta_meas j).comp (measurable_const.prodMk measurable_id)
  exact h.comp mf mr

lemma restart_bounds (ha : Admissible L μ) (π : Measure (Surface L)) [IsProbabilityMeasure π]
    (j : ℕ) :
    MemLp (restarted j) 2 (π.prod (streamLaw L μ)) ∧
    ∀ᵐ p ∂π.prod (streamLaw L μ), 0 ≤ restarted j p ∧ restarted j p ≤ 4 := by
  have hb : ∀ᵐ p ∂π.prod (streamLaw L μ), 0 ≤ restarted j p ∧ restarted j p ≤ 4 := by
    filter_upwards [fitting_letters ha π] with p hp
    exact bump_bounds (a := p.2 (1+j)) (hp _) _
  have hm : Measurable (restarted (L := L) j) :=
    (delta_meas j).comp (measurable_const.prodMk ((later_preserving L μ 1).measurable.comp
      measurable_snd))
  refine ⟨(memLp_const (4:ℝ) (p := 2)).mono' hm.aestronglyMeasurable ?_,hb⟩
  filter_upwards [hb] with p hp
  rw [Real.norm_eq_abs,abs_of_nonneg hp.1]
  exact hp.2

lemma restart_error (ha : Admissible L μ) {g : Mark} (hg : Cell.interacting g)
    (hm : 0 < μ.real {g}) (π : Measure (Surface L)) [IsProbabilityMeasure π] (j : ℕ) :
    |lag (π.prod (streamLaw L μ)) delta j| ≤
      16 * (1-resetChance L μ g)^(j/(2*L)) := by
  have ht : MeasurePreserving (fun p : Surface L × Stream L => later 1 p.2)
      (π.prod (streamLaw L μ)) (streamLaw L μ) := (later_preserving L μ 1).comp measurePreserving_snd
  let D := noReset L g j
  have md := noReset_meas L g j
  obtain ⟨hr,br⟩ := restart_bounds ha π j
  have he : (π.prod (streamLaw L μ)).real ((fun p => later 1 p.2) ⁻¹' D) =
      (1-resetChance L μ g)^(j/(2*L)) := by
    rw [← map_measureReal_apply ht.measurable md,ht.map_eq,noReset_mass ha hg hm]
  rw [← he]
  refine covariance_reset (delta_l2 ha π 0) (delta_l2 ha π _) hr (restart_independent μ π j)
    (delta_bounds ha π _) (delta_bounds ha π _) br (ht.measurable md) ?_
  filter_upwards [delta_shift ha π j,ht.quasiMeasurePreserving.ae (forget ha hg hm j)] with p hs hf hn
  rw [hs,comp_apply,restarted,delta,delta]
  exact congrArg (fun f => bump f (later 1 p.2 j)) (hf hn (evolve 1 p) 0)

end TetrominoDeposition.Ring
