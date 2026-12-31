/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium). The parts of `AnchorAttained`: the laws with
no hypothesis, the slope zero from the affine rays, and the assembly. Only the rays are left.
Book, Chapter 20, proof.
-/
module

public import TetrominoDeposition.Sh.AnchorAttainedTarget
public import TetrominoDeposition.Sh.Equilibrium.Attained

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh

open Graphical Cell

universe u

namespace Equilibrium

/-- An even function above 1 + |x| with affine rays has zero interior to no affine interval. -/
theorem zero_of_rays {g : ℝ → ℝ} (rays : Speed.AffineRays g) (even : ∀ x, g (-x) = g x)
    (low : ∀ x, 1 + |x| ≤ g x) : Speed.NotInteriorAffine g 0 := by
  rintro ⟨a, b, m, c, ha, hb, h⟩
  have g0 : g 0 = c := by rw [h 0 ⟨ha.le, hb.le⟩]; ring
  obtain ⟨d, d0, da, db⟩ : ∃ d : ℝ, 0 < d ∧ a ≤ -d ∧ d ≤ b :=
    ⟨min (-a) b, lt_min (by linarith) hb, by linarith [min_le_left (-a) b], min_le_right _ _⟩
  have m0 : m = 0 := by
    have h1 := h d ⟨by linarith, db⟩
    have h2 := h (-d) ⟨da, by linarith⟩
    rw [even] at h2
    have : m * d = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right d0.ne'
  subst m0
  rcases rays a b 0 c (ha.trans hb) h with r | l
  · have h1 := r (|c| + 1) (by linarith [abs_nonneg c])
    have h2 := low (|c| + 1)
    rw [abs_of_nonneg (by positivity)] at h2
    linarith [le_abs_self c]
  · have h1 := l (-(|c| + 1)) (by linarith [abs_nonneg c])
    have h2 := low (-(|c| + 1))
    rw [abs_neg, abs_of_nonneg (by positivity)] at h2
    linarith [le_abs_self c]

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

end Equilibrium

/-- **The laws**, with no hypothesis. -/
theorem anchorSlopeLaws : AnchorSlopeLaws.{u} := by
  intro g is e na
  by_cases ex : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (N : Ω → Counts), Clocks P N
  · obtain ⟨g', hg, h⟩ := slopeLaws.{u}
    obtain ⟨Ω, _, P, _, N, hc⟩ := ex
    obtain rfl : g' = g := (hg Ω P N hc).1.symm.trans (is Ω P N hc)
    exact h e na
  · exact Equilibrium.attained_empty _ e ex

/-- **The slope zero**, from the rays. -/
theorem anchorSpeedZero (rays : AnchorSpeedRays.{u}) : AnchorSpeedZero.{u} := by
  intro Ω _ P _ N hc
  obtain ⟨g, hg⟩ := anchorSpeeds.{u}
  obtain ⟨e, -, -, -, even, -, -, low⟩ := hg Ω P N hc
  have r := rays Ω P N hc
  rw [e] at r ⊢
  exact Equilibrium.zero_of_rays r even low

/-- **The assembly.** -/
theorem anchorAttainedAssembly : AnchorAttainedAssembly.{u} := by
  intro shape laws rays zero
  by_cases ex : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (N : Ω → Counts), Clocks P N
  · obtain ⟨g, hg⟩ := shape
    have is : AnchorSpeedIs.{u} g := fun Ω _ P _ N hc => (hg Ω P N hc).1
    obtain ⟨Ω, _, P, _, N, hc⟩ := ex
    have r := rays Ω P N hc
    have z := zero Ω P N hc
    rw [is Ω P N hc] at r z
    exact ⟨g, is, r, z, laws g is⟩
  · have is : AnchorSpeedIs.{u} fun x => 1 + |x| :=
      fun Ω m P hP N hc => absurd ⟨Ω, m, P, hP, N, hc⟩ ex
    exact ⟨_, is, Equilibrium.abs_rays, Equilibrium.zero_of_rays Equilibrium.abs_rays
      (fun x => by rw [abs_neg]) fun _ => le_rfl, laws _ is⟩

/-- **The clause of E2 from the rays alone.** -/
theorem anchorAttained_of_rays (rays : AnchorSpeedRays.{u}) : AnchorAttained.{u} :=
  anchorAttainedAssembly anchorSpeeds anchorSlopeLaws rays (anchorSpeedZero rays)

end TetrominoDeposition.Sh
