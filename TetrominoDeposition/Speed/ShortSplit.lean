/-
Le Chen. The exact short-window identity (I7, step (a)): the mean height change at y over
sticky time t is the multiple-launch part plus voidProb·ρ·((1−α)d + α E_ν q₀(y)), with ρ = t/α
physical. Book, Chapter 14 for a general initial profile.
-/
module

public import TetrominoDeposition.Speed.ShortWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u : ℝ} {ν : Measure (Profile ℝ)}

lemma q0At_integrable (hl : SlopeLimit X u ν) (y : ℤ) : Integrable (q0At X u y) ν := by
  haveI := hl.1
  exact (integrable_const X.d).sup ((((slope_grad hl y).1.add (integrable_const u))).sup
    (((slope_grad hl (y-1)).1.neg).sub (integrable_const u)))

lemma launch_true_eq (X : Diagram Ω) (u : ℝ) (y : ℤ) (P : Profile ℝ) :
    X.d * (siteLaunch 0 (y, true) (physProfile X u P) y - physProfile X u P y) = q0At X u y P := by
  have hd0 := d_pos X
  have key : ∀ a b c : ℝ, X.d * (max (a + 1) (max b c) - a) =
      max X.d (max (X.d * (b - a)) (X.d * (c - a))) := by
    intro a b c
    rw [← max_sub_sub_right, ← max_sub_sub_right, mul_max_of_nonneg _ _ hd0.le,
      mul_max_of_nonneg _ _ hd0.le]
    congr 1; ring
  simp only [siteLaunch, Function.update_self, ite_true, add_zero, sub_zero]
  rw [key]
  simp only [q0At, grad, physProfile]
  congr 2
  · field_simp; push_cast; ring
  · field_simp; push_cast; ring

lemma launch_false_eq (X : Diagram Ω) (u : ℝ) (y : ℤ) (P : Profile ℝ) :
    X.d * (siteLaunch 0 (y, false) (physProfile X u P) y - physProfile X u P y) = X.d := by
  simp [siteLaunch]

theorem bump_split (hl : SlopeLimit X u ν) (y : ℤ) (t : ℝ) :
    ∫ z, bump X u t y z ∂(ν.prod X.law) =
      (∫ z in pattern0 X ⁻¹' multipleSet (halo {y}) (X.physical t), bump X u t y z
        ∂(ν.prod X.law)) +
      voidProb (halo {y}) (X.physical t) * (X.physical t : ℝ) *
        ((1 - X.α) * X.d + X.α * ∫ P, q0At X u y P ∂ν) := by
  haveI := hl.1
  haveI := X.prob
  set ρ := X.physical t
  set K := halo {y}
  have hy : y ∈ K := self_halo _ (by simp)
  have hi : Integrable (bump X u t y) (ν.prod X.law) :=
    ((gain_integrable hl t y).add (integrable_const (X.drift * t))).congr
      (Eventually.of_forall fun z => by
        simp only [Pi.add_apply]
        have := gain0_eq_bump X u t y z
        simp only [gain0] at this
        linarith)
  have hg := search_event X.clocks.1
  have hgz : ∀ᵐ z ∂(ν.prod X.law), good (X.N z.2) :=
    Measure.quasiMeasurePreserving_snd.ae (hg.mono fun ω h => h.1)
  have hrec (z : Profile ℝ × Ω) : pattern0 X z = resumeAt 0 (X.N z.2, marks (X.B z.2)) := rfl
  rw [split_integral (pattern0_measurable X) hi K ρ]
  -- the quiet part vanishes
  have hq : ∫ z in pattern0 X ⁻¹' quietSet K ρ, bump X u t y z ∂(ν.prod X.law) = 0 := by
    rw [setIntegral_congr_ae ((pattern0_measurable X) (quiet_meas K ρ))
      (g := fun _ => (0:ℝ)) ?_]
    · simp
    filter_upwards [hgz] with z hz hzS
    have hzS' : pattern0 X z ∈ quietSet K ρ := hzS
    rw [hrec] at hzS'
    simp only [bump, flowOf]
    rw [flow_quiet_site hz ρ _ y hzS', sub_self, mul_zero]
  -- the single parts
  have hs (p : Tag) (hp : p ∈ tags K) :
      ∫ z in pattern0 X ⁻¹' singleSet K ρ p, bump X u t y z ∂(ν.prod X.law) =
        if p.1 = y then (∫ P, X.d * (siteLaunch 0 (y, p.2) (physProfile X u P) y -
          physProfile X u P y) ∂ν) * (voidProb K ρ * ρ * (intensity X.α p.2 : ℝ)) else 0 := by
    by_cases hpy : p.1 = y
    · rw [if_pos hpy]
      obtain ⟨i, e⟩ := p
      simp only at hpy
      subst hpy
      have hint : Integrable (fun P => X.d * (siteLaunch 0 (i, e) (physProfile X u P) i -
          physProfile X u P i)) ν := by
        cases e
        · exact (integrable_const X.d).congr (Eventually.of_forall fun P =>
            (launch_false_eq X u i P).symm)
        · exact (q0At_integrable hl i).congr (Eventually.of_forall fun P =>
            (launch_true_eq X u i P).symm)
      rw [setIntegral_congr_ae ((pattern0_measurable X) (single_meas K ρ (i, e)))
        (g := fun z => X.d * (siteLaunch 0 (i, e) (physProfile X u z.1) i -
          physProfile X u z.1 i)) ?_]
      · rw [setIntegral_split hl.1 hint (single_meas K ρ (i, e)),
          single_mass (cell_inputs X.clocks) hp ρ 0]
      filter_upwards [hgz] with z hz hzS
      have hzS' : pattern0 X z ∈ singleSet K ρ (i, e) := hzS
      rw [hrec] at hzS'
      simp only [bump, flowOf]
      rw [flow_single_at hz ρ _ i e hzS']
    · rw [if_neg hpy]
      rw [setIntegral_congr_ae ((pattern0_measurable X) (single_meas K ρ p))
        (g := fun _ => (0:ℝ)) ?_]
      · simp
      filter_upwards [hgz] with z hz hzS
      have hzS' : pattern0 X z ∈ singleSet K ρ p := hzS
      rw [hrec] at hzS'
      simp only [bump, flowOf]
      rw [flow_single_off hz ρ _ y hzS' hpy, sub_self, mul_zero]
  rw [hq, add_zero, Finset.sum_congr rfl hs, Finset.sum_product, Finset.sum_eq_single y]
  · rw [Fintype.sum_bool]
    simp only [ite_true]
    have h1 : ∫ P, X.d * (siteLaunch 0 (y, true) (physProfile X u P) y -
        physProfile X u P y) ∂ν = ∫ P, q0At X u y P ∂ν :=
      integral_congr_ae (Eventually.of_forall fun P => launch_true_eq X u y P)
    have h2 : ∫ P, X.d * (siteLaunch 0 (y, false) (physProfile X u P) y -
        physProfile X u P y) ∂ν = X.d := by
      rw [integral_congr_ae (Eventually.of_forall fun P => launch_false_eq X u y P)]
      simp
    rw [h1, h2, intensity_true X, intensity_false X]
    ring
  · intro i _ hiy
    exact Finset.sum_eq_zero fun e _ => if_neg hiy
  · intro h; exact absurd hy h

end TetrominoDeposition.Speed
