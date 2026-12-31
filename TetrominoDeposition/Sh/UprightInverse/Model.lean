/-
Le Chen. I9a. One inverse on positive ages, with constants for all realisations. Book,
Chapter 20. Adapted from SQ1 Q10 Sh/InverseScale/Model.lean.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Bound
public import TetrominoDeposition.Sh.UprightScales.FlatPathTest

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh

open Graphical Cell Cell.PhysicalScale Shells.Variables
universe u

namespace Upright.Inverse

theorem solvable {g : ℝ → ℝ} (hg : SpeedData.{u} g) : Solvable g := by
  have hk : Continuous (kappa g) := kappa_continuous fun x y =>
    (hg.lip x y).trans (le_mul_of_one_le_left (abs_nonneg _) (by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith))
  exact ⟨hg.gain, _, invScale_props hg.convex hk hg.gain⟩

theorem root_of {g b : ℝ → ℝ} (hg : SpeedData.{u} g)
    (hb : PhysicalScaleProps g b) : RootSpec g b := by
  have h := rootSpec hg
  have e : ∀ t : ℝ, 0 < t → b t = invScale g t :=
    fun t ht => (h.1 t ht).2.2 _ (hb.1 t ht) (hb.2.2.2.2.1 t ht)
  refine ⟨fun t ht => ?_, hb.2.1, fun s hs t ht hst => ?_, hb.2.2.2.1, fun s hs t ht hst => ?_⟩
  · rw [e t ht]
    exact h.1 t ht
  · rw [e s hs, e t ht]
    exact h.2.2.1 hs ht hst
  · change b t ^ 2 / t ≤ b s ^ 2 / s
    rw [e s hs, e t ht]
    exact h.2.2.2.2 hs ht hst

lemma flat_bounds (f : FlatMoments.{u}) :
    ∃ K : ℝ → ℝ, (∀ q, 1 ≤ q → 0 < K q) ∧ FlatBounds.{u} K := by
  unfold FlatMoments at f
  choose! K hK H using f
  exact ⟨K, hK, fun q hq n hn Ω _ P _ N h t ht => H q hq Ω P N h t ht n hn⟩

lemma both_bounds (f : FlatMoments.{u}) (p : Spatial.ProfileMoments.{u}) :
    ∃ (d : ℝ) (K : ℝ → ℝ), 0 < d ∧ (∀ q, 1 ≤ q → 0 < K q) ∧
      FlatBounds.{u} K ∧ PastBounds.{u} d K := by
  obtain ⟨A, hA, H⟩ := flat_bounds f
  obtain ⟨d, hd, hp⟩ := p
  choose! D _hD F using hp
  refine ⟨d, fun q => max (A q) (D q), hd, fun q hq => lt_max_of_lt_left (hA q hq), ?_, ?_⟩
  · intro q hq n hn Ω _ P _ N h t ht
    obtain ⟨a,b⟩ := H q hq n hn Ω P N h t ht
    exact ⟨a,b.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩
  · intro ν hν hh q hq n hn
    obtain ⟨a,b,c,k⟩ := F q hq ν hν hh n hn
    exact ⟨a,b,c,k.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))⟩

end Upright.Inverse

open Upright.Inverse

/-- I9a. The I4 path test suffices, so the later parts of I4 through I6 are unused. -/
theorem uprightTails : UprightTails.{u} := by
  intro I₁ I₂ I₃ z _ _ _ _ F Q g hs
  have hi : UprightScales.Inputs.{u} := ⟨anchorLayer, I₁, I₂, I₃, z⟩
  obtain ⟨hg,L,ν,hm⟩ := with_speed hi hs
  refine ⟨solvable hg, fun B hb => ?_⟩
  obtain ⟨_,K,_,hK,hF,hP⟩ := both_bounds F Q
  obtain ⟨C,c,t₀,hC,hc,_,H⟩ :=
    inverse_tails hi UprightScales.flatPathTest hg hm (root_of hg hb) hK hF hP
  refine ⟨C,c,max 1 t₀,hC,hc,le_max_left _ _,?_⟩
  intro Ω _ P _ N h T hT a ha
  have h' := H Ω P N h T ((le_max_right _ _).trans hT)
  refine ⟨fun J hJ => ((h' T le_rfl a ha).1 J hJ).2, fun s hst => ?_⟩
  refine le_trans (real_event_le ?_) ((h' s hst a ha).2 0).2
  filter_upwards [anchor_flat h s 0] with ω hω hh
  rw [hω] at hh
  exact hh

end TetrominoDeposition.Sh
