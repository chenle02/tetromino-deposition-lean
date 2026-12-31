/- Le Chen. I2. Assembly from the affine rays. The no-clock witness is from
Sh/Equilibrium/Parts. -/
module
public import TetrominoDeposition.Sh.UprightEquilibrium.Attained
public import TetrominoDeposition.Sh.UprightEquilibrium.RaysTarget

@[expose] public section
open MeasureTheory
namespace TetrominoDeposition.Sh.Upright.Equilibrium

open Graphical Cell
universe u

/-- 1 + |x| has affine rays. It serves when no space of the universe carries the clocks. -/
theorem abs_rays : Speed.AffineRays fun x : ℝ => 1 + |x| := by
  intro a b m c hab h
  rcases le_or_gt 0 a with ha | ha
  · left
    have h1 := h a ⟨le_rfl, hab.le⟩
    have h2 := h b ⟨hab.le, le_rfl⟩
    simp only [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab.le)] at h1 h2
    have m1 : m = 1 := by
      have : (m - 1) * (b - a) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_right (by linarith)]
    subst m1
    intro x hx
    simp only [abs_of_nonneg (ha.trans hx)]
    linarith
  rcases le_or_gt b 0 with hb | hb
  · right
    have h1 := h a ⟨le_rfl, hab.le⟩
    have h2 := h b ⟨hab.le, le_rfl⟩
    simp only [abs_of_nonpos hb, abs_of_neg ha] at h1 h2
    have m1 : m = -1 := by
      have : (m + 1) * (b - a) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_right (by linarith)]
    subst m1
    intro x hx
    simp only [abs_of_nonpos (hx.trans hb)]
    linarith
  · exfalso
    have h1 := h a ⟨le_rfl, hab.le⟩
    have h2 := h b ⟨hab.le, le_rfl⟩
    have h3 := h 0 ⟨ha.le, hb.le⟩
    simp only [abs_of_neg ha, abs_of_pos hb, abs_zero] at h1 h2 h3
    have m1 : (m - 1) * b = 0 := by linarith
    have m2 : (m + 1) * a = 0 := by linarith
    have := (mul_eq_zero.1 m1).resolve_right hb.ne'
    have := (mul_eq_zero.1 m2).resolve_right ha.ne
    linarith

theorem stationary (h : BarShape.{u})
    (rays : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → Speed.AffineRays (Growth.speed P N)) :
    UprightStationary.{u} := by
  have hb := anchorBondMoment_of pathMaxima scoreMaxima h
  refine ⟨?_, anchorContraction_of pathMaxima, hb⟩
  by_cases ex : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (N : Ω → Counts), Clocks P N
  · obtain ⟨g,hg⟩ := speed_exists h
    obtain ⟨Ω, _, P, _, N, hc⟩ := ex
    have r := rays Ω P N hc
    rw [(hg Ω P N hc).1] at r
    exact ⟨g, fun Ω _ P _ N hn => (hg Ω P N hn).1, r, fun _ na =>
      slope_attained pathMaxima scoreMaxima hb hg na⟩
  · exact ⟨fun x => 1 + |x|, fun Ω m P hP N hc => absurd ⟨Ω, m, P, hP, N, hc⟩ ex,
      abs_rays, fun e _ => attained_empty _ e ex⟩

end TetrominoDeposition.Sh.Upright.Equilibrium
