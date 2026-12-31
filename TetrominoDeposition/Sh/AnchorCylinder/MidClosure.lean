/- Le Chen. Square V.3. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.MidCover
public import TetrominoDeposition.Sh.AnchorCylinder.MidShift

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
open Interior
variable {S : Scales} {g : ℝ → ℝ} {K δ : ℝ}

lemma hits (hs : S.Physical g) (hc : Cover.{u} S) (hk : 1 ≤ K) (hd : 0 < δ) :
    ∃ h b₀ : ℝ, 0 < h ∧ 0 < b₀ ∧
    ∀ᶠ t : ℝ in atTop, ∀ b ≤ b₀, ∀ a : ℝ, a+t ≤ 0 → ∀ z x : ℤ,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
        P.real {ω | hit a t z (K*S.W t) (b*S.B t) (h*S.W t) x (N ω)} ≤ δ := by
  obtain ⟨k,hk'⟩ := hc (K+1) _ (by linarith) (half_pos hd)
  obtain ⟨w,hw,hbound⟩ := sep_small k (half_pos hd)
  have hh : 0 < w/9 := by positivity
  obtain ⟨b₀,hb,hu⟩ := hk' _ hh
  refine ⟨w/9,b₀,hh,hb,?_⟩
  filter_upwards [hu,sep_width hs hh,eventually_gt_atTop 0] with t ht h₁ h₂
  intro b hb' a ha z x Ω _ P _ N hn
  have hr := ht b hb' a ha z Ω P N hn
  rw [add_mul,one_mul] at hr
  refine (single (k := k) hn (hs.W_pos h₂) h₁ x).trans ?_
  linarith only [hr,hbound]

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {a t r b h η : ℝ} {z : ℤ}

lemma product (hn : Clocks P N) {k : ℕ} (hd : 0 < δ)
    (he : P.real {x | ¬ Covered k h (seen a t z r b (N x))} ≤ δ/2)
    (hh : ∀ i, P.real {y | hit a t z r b h i (N y)} ≤ η) (hk : k*η ≤ δ/2) :
    (P.prod P).real {ω | ∃ p q, Bands.EligibleMid a t z r b (N ω.1) p ∧
      Bands.EligibleMid a t z r b (N ω.2) q ∧
      |(p.site (before (a+t/2)):ℝ) - q.site (before (a+t/2))| ≤ h} ≤ δ := by
  let A := {w : Ω × Ω | Near h (seen a t z r b (N w.1)) (seen a t z r b (N w.2))}
  have hm : MeasurableSet A :=
    test_exists fun i => ((hn.1.comp measurable_fst) (seen_meas a t z r b i)).inter
      (test_exists fun j => ((hn.1.comp measurable_snd) (seen_meas a t z r b j)).inter
        (test_const _))
  have hg := (depth_and_good hn).2
  refine le_trans (b := (P.prod P).real A) ?_ (sections hd hm
    (hn.1 (cover_meas a t z r b k h)).compl he ?_)
  · refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [Measure.quasiMeasurePreserving_fst (ν := P) |>.ae hg,
      Measure.quasiMeasurePreserving_snd (μ := P) |>.ae hg] with w h₁ h₂ hw
    obtain ⟨p,q,hp,hq,hdist⟩ := hw
    exact ⟨_,(mem_seen h₁).mpr ⟨p,hp,rfl⟩,_,(mem_seen h₂).mpr ⟨q,hq,rfl⟩,hdist⟩
  filter_upwards with x hx
  obtain ⟨L,hL⟩ := not_not.mp hx
  let E := fun i => {y | hit a t z r b h (L i) (N y)}
  have hu : P.real (⋃ i, E i) ≤ k*η := by
    refine (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum fun i _ => hh (L i)).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (measureReal_mono ?_).trans (hu.trans hk)
  rintro y ⟨i,hi,j,hj,hij⟩
  obtain ⟨m,hl,hr⟩ := hL i hi
  refine mem_iUnion.mpr ⟨m,j,hj,?_⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp hij
  rw [abs_le]
  constructor <;> linarith only [hl,hr,h₁,h₂]

end Midpoint
end TetrominoDeposition.Sh.AnchorCylinder

namespace TetrominoDeposition.Sh
open AnchorCylinder
universe u

/-- Two independent square fields, allowing every near winner with its own endpoints. -/
theorem anchorMidpoint_of (hc : AnchorSlabCosts.{u}) (hb : AnchorBandWeights.{u})
    (hp : AnchorPairLayers.{u}) : AnchorMidpoint.{u} := by
  intro g S hg hs K δ hk hd
  have hv := Midpoint.cover hc hb hp hg hs
  obtain ⟨k,hk'⟩ := hv K _ hk (half_pos hd)
  obtain ⟨η,hη,he⟩ := Shells.Interior.sep_small k (half_pos hd)
  obtain ⟨h,b₀,hh,hb₀,h₂⟩ := Midpoint.hits hs hv hk hη
  obtain ⟨b₁,hb₁,h₁⟩ := hk' h hh
  refine ⟨h,min b₀ b₁,hh,lt_min hb₀ hb₁,?_⟩
  filter_upwards [h₁,h₂] with t ht₁ ht₂
  intro a ha z Ω _ P _ N hn
  exact Midpoint.product hn hd (ht₁ _ (min_le_right _ _) a ha z Ω P N hn)
    (fun i => ht₂ _ (min_le_left _ _) a ha z i Ω P N hn) he

end TetrominoDeposition.Sh
