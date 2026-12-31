/-
Le Chen. I8a. Book, Chapter 20. Adapted from SQ1 Q9a, Sh/Spatial/CountClosure.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Positions.Sites
import TetrominoDeposition.Sh.UprightSpatial.Positions.CountReduction
import TetrominoDeposition.Sh.UprightSpatial.Positions.CountSuccess
import TetrominoDeposition.Sh.UprightSpatial.Positions.CountFailures
import TetrominoDeposition.Sh.UprightSpatial.Positions.CountScales

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Positions

open Upright
open Upright.Spatial (sites count)
open Graphical

universe u

/-- Uniform choice of saving exponent from the bar tests. -/
theorem countFromTests (growth : UprightGrowth.{u}) (tests : BarTests.{u}) :
    Spatial.Positions.{u} := by
  have hp := pathMaxima
  have hs := scoreMaxima
  obtain ⟨v,hv,hvel⟩ := IntegerContacts.physical_speed growth
  obtain ⟨sp,seg,⟨I,hI,hret⟩,conn⟩ := tests
  obtain ⟨lam,hl,hl',hsites⟩ := IntegerContacts.site_supply hvel hv seg conn hI hret
    (ρ := 1) (A := 10^7) zero_lt_one le_rfl (by norm_num)
  let ω := lam/8
  have ho : 0 < ω := by unfold ω; positivity
  have ho' : ω < lam/4 := by unfold ω; linarith only [hl]
  have ho₁ : ω < 1/4 := by linarith only [ho',hl']
  let p := 16/ω + 1
  have hp₀ : 0 ≤ p := by unfold p; positivity
  have hQ : 1 ≤ p+4 := by linarith only [hp₀]
  obtain ⟨C₀,C,K,c,H₁,_,_,hK,hc,_,hsite⟩ := hsites ω ho ho'
  obtain ⟨δ,K₀,c₀,H₂,hδ,hK₀,hc₀,_,hscreen⟩ :=
    IntegerContacts.screen_supply hp hs sp ho ho₁ (p := p) (by unfold p; linarith) hK hc
  obtain ⟨E,D,c',hE,hD,hc',hfail⟩ := failures hp hs (Replay.barRange sp)
    ω ho (by linarith only [ho₁]) δ K₀ c₀ (p+4) hδ hK₀ hc₀ hQ
  let A := max 1500 (max (2*(p+4)) (2*C₀))
  have ha : 1500 ≤ A := le_max_left _ _
  have ha₁ : 1 ≤ A := by linarith only [ha]
  have ha₂ : 2*(p+4) ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have ha₃ : 2*C₀ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨lam/2,by positivity,by linarith only [hl'],?_⟩
  suffices ∃ G : ℝ → ℝ, (∀ q, 1 ≤ q → 0 < G q) ∧ CountMoments.{u} (lam/2) G by
    obtain ⟨G,hG,h⟩ := this
    exact fun q hq => ⟨G q,hG q hq,h q hq⟩
  refine count_of_charges wordLaw hp hs anchorLayer.1 anchorLayer.2.2.2.1 hl hl'
    (ω := ω) (by linarith only [hl,ho']) ?_
  intro j
  refine ⟨A,E,10^8,D,c',max 296 (max H₁ H₂),1,p+4,ha₁,hE,by norm_num,hD,hc',
    (by norm_num : (1:ℝ) ≤ 296).trans (le_max_left _ _),zero_le_one,zero_le_one.trans hQ,?_⟩
  intro Ω _ μ _ N hN t r hr h hh hlong
  obtain ⟨hh,h₁,h₂⟩ := (show 296 ≤ h ∧ H₁ ≤ h ∧ H₂ ≤ h by simpa only [max_le_iff] using hh)
  have hh₁ : 1 ≤ h := by linarith only [hh]
  obtain ⟨b,w,l,hlen,hlow,hu,htests⟩ := hsite h h₁
  let m := ⌈h^p⌉₊
  let R := h.toNNReal + (m:Time)*(l:Time)
  let S := t-r+R
  have hlℓ : h ≤ ((l:Time):ℝ) := by simpa using hlow
  have huℓ : ((l:Time):ℝ) ≤ h^3 := by simpa using hu
  obtain ⟨hm,hm₁,hm₂,hR,hd,hd'⟩ := menu_lengths (m := m) (R := R) hp₀
    (by linarith only [hh]) huℓ rfl rfl ha ha₂
  obtain ⟨ht,hgap⟩ := room hr hR hlong
  have hmark := IntegerContacts.mark_full hN
  have hready := hscreen (s := S) (R := R) hmark hh h₂ hlℓ huℓ hm₁ hm₂ rfl le_add_self
    (htests Ω μ N hmark)
  obtain ⟨htol,hprice⟩ := menu_cost hlen (zero_le_one.trans hh₁) ha₁ ha₃
  obtain ⟨hb,hb',_,_,hw,_,hbig,_⟩ := hlen
  have hbig' : 10^7*h ≤ b*((l:Time):ℝ) := by simpa using hbig
  obtain ⟨W,hW,hwin⟩ := winner_rule t r
  refine ⟨W ∘ N,fun i => ?_⟩
  obtain ⟨G,lev,u,z,F,hG,hF,hcover,hcost⟩ :=
    successes hp hs hmark (depth_and_good hN).2 hW hwin hm rfl rfl ht hh hlℓ hw
      hv hb hb' hbig' htol hd hd' (hready i) j
  obtain ⟨T,hT,hbad,hbound⟩ := hfail Ω μ N hmark t r S i h hh₁ hgap lev u z F hF
  refine ⟨G,T,fun q => (hG q).nullMeasurableSet,hT,?_,?_,?_⟩
  · filter_upwards [hcover,hbad] with x hx he
    rw [← he]
    exact ⟨fun hi => (hx.2 hi).imp_right fun hf => ⟨hi,hf⟩,fun h => h.elim hx.1 And.left⟩
  · exact fun q => (hcost q).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hprice) _)
  · simpa only [neg_mul] using hbound j

end TetrominoDeposition.Sh.UprightSpatial.Positions
