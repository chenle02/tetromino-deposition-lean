/- Le Chen. Square V.3. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.MidTransfer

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

namespace Midpoint
open LocalPrice
variable {S : Scales} {g : ℝ → ℝ} {K δ : ℝ}

/-- The number of intervals precedes their width. The slack may then
decrease, uniformly over centres, slab starts and realizations. -/
def Cover (S : Scales) : Prop :=
  ∀ K δ : ℝ, 1 ≤ K → 0 < δ →
    ∃ k : ℕ, ∀ h : ℝ, 0 < h → ∃ b₀ : ℝ, 0 < b₀ ∧
    ∀ᶠ t : ℝ in atTop, ∀ b ≤ b₀, ∀ a : ℝ, a+t ≤ 0 → ∀ z : ℤ,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
        P.real {x | ¬ Interior.Covered k (h*S.W t) (seen a t z (K*S.W t) (b*S.B t) (N x))} ≤ δ

lemma cover (hc : AnchorSlabCosts.{u}) (hb : AnchorBandWeights.{u}) (hp : AnchorPairLayers.{u})
    (hg : Cuts.Speed.{u} g) (hs : S.Physical g) : Cover.{u} S := by
  intro K δ hk hd
  obtain ⟨M,hM,ho⟩ := cost_tail hc hg hs hk (half_pos hd)
  obtain ⟨k,_,hk'⟩ := Bands.panel_sections hs (hb g S hg hs) (hp g S hg hs)
    (show 1 ≤ K+M by linarith) (half_pos hd)
  refine ⟨k,?_⟩
  intro h hh
  obtain ⟨m,hm,hm'⟩ := ((hk' h hh).and (eventually_gt_atTop 0)).exists
  have hpos : 0 < M := by linarith
  have ht : Tendsto (fun t : ℝ => t/M) atTop atTop := tendsto_id.atTop_div_const hpos
  refine ⟨min (tolerance 3 m) (1/Real.sqrt M),
    lt_min (tolerance_pos (by decide) hm') (by positivity),?_⟩
  filter_upwards [ho,hm,ht.eventually_ge_atTop S.t₀,eventually_gt_atTop 0] with t h₁ h₂ ht₀ ht'
  intro b hb' a ha z Ω _ P _ N hn
  obtain ⟨U,hu,hU,hE⟩ := h₂ a ha z Ω P N hn
  refine transfer (s := a+t/3) (t := a+t/3+t/3) hn (by linarith) (by linarith)
    hd (cover_meas a t z (K*S.W t) (b*S.B t) k (h*S.W t)).compl
    (B := fun n => bad n a t (g 0) S M K z) (h₁ a ha z _ (P.prod P)) hu hU ?_
  intro x hx hgood
  obtain ⟨E,_,he,he'⟩ := hE x hx hgood
  refine ⟨E,he,?_⟩
  intro y hy n hsp hn' hfail
  apply hfail
  obtain ⟨L,hL⟩ := he' y hy n hsp
  refine ⟨L,?_⟩
  intro i hi
  have hsmall : b*S.B t ≤ S.B (t/M) := by
    have hr := (hs.ratios _ _ ht₀ (div_le_self ht'.le (by linarith : 1 ≤ M))).2.2
    rw [show t/(t/M) = M by field_simp] at hr
    have hh' := (div_le_iff₀ (hs.pos _ (by positivity))).mp hr
    refine (mul_le_mul_of_nonneg_right (hb'.trans (min_le_right _ _)) (hs.pos _ ht').le).trans ?_
    rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < Real.sqrt M)]
    exact hh'
  obtain ⟨p,hp',heq⟩ := (mem_seen hsp.1).mp hi
  have hnear : Bands.EligibleMid a t z (K*S.W t) (S.B (t/M)) n p :=
    ⟨⟨hp'.1.1,fun q hq h₃ h₄ => (hp'.1.2 q hq h₃ h₄).trans (by gcongr)⟩,hp'.2⟩
  have hr : PanelLayers.RangeCost S (g 0) (t/M) M p :=
    by_contra fun hno => hn' ⟨p,hnear,hno⟩
  exact hL _ ⟨p,ready hs hM hk ht' hp'
    (mul_le_mul_of_nonneg_right (hb'.trans (min_le_left _ _)) (hs.pos _ ht').le) hr,heq⟩

end Midpoint

end TetrominoDeposition.Sh.AnchorCylinder
