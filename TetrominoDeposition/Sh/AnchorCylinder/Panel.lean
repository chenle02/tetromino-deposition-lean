/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Rescale

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

open AnchorPanel

namespace Bands

variable {L R : Weights} {n : Counts} {p q : History}
  {a b c d v h g : ℝ} {I J : Set ℤ}

open LocalPrice

variable {S : Scales} {G : ℝ → ℝ} {D δ : ℝ}

/-- Section estimate with a common number of intervals before the width.
The exterior and middle exceptions live on the original sample space.
No measurable selection of a discarded set as the exterior varies. -/
theorem panel_sections (hs : S.Physical G) (hb : AnchorPanel.Bands.{u} S v)
    (hp : AnchorPanel.PairLayers.{u} S) (hD : 1 ≤ D) (hδ : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ∀ ρ : ℝ, 0 < ρ →
    ∀ᶠ M : ℕ in atTop, ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, a+T ≤ 0 → ∀ y : ℤ,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      ∃ U : Set Ω, MeasurableSet U ∧ P.real U ≤ δ/2 ∧
      ∀ ω ∉ U, good (N ω) →
      ∃ E : Set Ω, MeasurableSet E ∧ P.real E ≤ δ/2 ∧
      ∀ z ∉ E, ∀ n, Splice n (N ω) (N z) (a+T/3) (a+T/3+T/3) →
        Interior.Covered k (ρ*S.W T)
          (points n a T v (D*S.B T) (tolerance 3 M * S.B T) (siteWindow y (D*S.W T))) := by
  obtain ⟨F,hF,hprob⟩ := hb D hD
  obtain ⟨K,hK,hbig⟩ := hprob (δ/4) (by positivity)
  refine ⟨⌈2*K*K⌉₊,Nat.ceil_pos.mpr (by positivity),?_⟩
  intro ρ hρ
  have ha := middle_section hp (show 1 ≤ 3*D by linarith) hK
    (show 0 < δ/2 by positivity) (ρ/2) (by positivity)
  filter_upwards [ha] with M hM
  have hlim : Tendsto (fun t : ℝ => t/3) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [hbig,hlim.eventually hM,hlim.eventually_ge_atTop S.t₀,
    eventually_gt_atTop 0] with T hT hmid ht ht'
  intro a ha y Ω _ P _ N hn
  let I := siteWindow y (D*S.W T)
  have h₁ : a+T/8+T/8 ≤ 0 := by linarith
  have h₂ : a+3*T/4+T/8 ≤ 0 := by linarith
  let W := fun r : ℝ => fun ω => F T r y (N ω)
  let A := fun r : ℝ => {ω | K < mass (W r ω)}
  have hm (r : ℝ) (hr : r+T/8 ≤ 0) : MeasurableSet (A r) :=
    measurableSet_lt measurable_const (mass_meas.comp ((hF T r ht' hr y).1.comp hn.1))
  refine ⟨A (a+T/8) ∪ A (a+3*T/4),(hm _ h₁).union (hm _ h₂),
    (measureReal_union_le _ _).trans ?_,?_⟩
  · have hl : P.real (A (a+T/8)) ≤ δ/4 := hT _ h₁ y Ω P N hn
    have hr : P.real (A (a+3*T/4)) ≤ δ/4 := hT _ h₂ y Ω P N hn
    linarith
  intro ω hω hg
  have hl := (hF T _ ht' h₁ y).2.2 _ hg
  have hr := (hF T _ ht' h₂ y).2.2 _ hg
  have htotal := total_le hl hr
    (show mass (W (a+T/8) ω) ≤ K from not_lt.mp fun h => hω (.inl h))
    (show mass (W (a+3*T/4) ω) ≤ K from not_lt.mp fun h => hω (.inr h))
  obtain ⟨hw,hw',hh⟩ := third_scale (M := M) hs ht' ht hD hρ
  have hI : I ⊆ siteWindow y (3*D*S.W (T/3)) := fun _ hi => le_trans hi hw
  obtain ⟨E,he,hu,hcover⟩ := hmid (a+T/3) (by linarith) y I (window_fin _ _) hI
    (N ω) _ _ _ _ _ (outer_frame ht' ha hl hr) (nonneg hl hr) htotal Ω P N hn
  exact ⟨E,he,hu,fun z hz n h => to_points ht' ha h hl hr hh hw' (hcover z hz n h)⟩

end Bands

end TetrominoDeposition.Sh.AnchorCylinder
