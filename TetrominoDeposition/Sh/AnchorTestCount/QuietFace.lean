/- Le Chen. Square A4, compare the two right faces only under the clock law. -/
module

public import TetrominoDeposition.Sh.AnchorTestCount.Reader
public import TetrominoDeposition.Sh.AnchorTestCount.Redraw
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function TopologicalSpace
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorTestCount

open Graphical Shells Anchor Exchange Cuts Cuts.Parts Cuts.Parts.Supply
open Cuts.Parts.Supply.Packed
open Shells.Variables (Scales)
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {m n : Counts} {J : Set ℤ} {a b : Time} {Q : Refill.Box}

variable {d : Data} {z : Point} {r v K D : ℝ} {S : Scales}

open Shells.CuttingPlanarity (site_piece restrict_across)

lemma quietSlice {t : Time} {p : History} {l h : Layer}
    (hn : regular n) (hq : ∀ i, ¬ring n i t) (hp : path n l h p)
    (hl : l ≤ pre t) (hh : post t ≤ h) :
    p.site (post t) = p.site (pre t) ∧ pay (p.restrict (pre t) (post t)) = 0 := by
  obtain ⟨ha,hb,hc,_⟩ := span_instant t
  have hu := restrict_across hp.1 ha hb ⟨hp.2.1.trans_le hl,hc,hh.trans_eq hp.2.2.symm⟩
  have he := instant_only hn hu
  rw [ite_eq_right (hq _)] at he
  have hs := he.1
  change (p.restrict (pre t) (post t)).site (post t) = _ at hs
  rw [site_piece hp.1.2.2.2.1 ⟨hc,le_rfl⟩] at hs
  exact ⟨hs,he.2⟩

lemma quietConnect {i k y : ℤ} {t : Time} {l : Layer} {R H : ℝ}
    (hn : regular n) (hq : ∀ i, ¬ring n i t) (hl : l ≤ pre t)
    (hc : Connect n v R H y l (post t) i k) : Connect n v R H y l (pre t) i k := by
  obtain ⟨p,hp,hs,hf,he,hw⟩ := hc
  obtain ⟨ha,_,hb,_⟩ := span_instant t
  obtain ⟨hl',_,h₁,h₂,_⟩ := cut_path hp ha ⟨hl,hb⟩
  obtain ⟨heq,hzero⟩ := quietSlice hn hq hp hl le_rfl
  have hp' := pay_split hp (on_path hp ha ⟨hl,hb⟩)
  rw [hzero,add_zero] at hp'
  rw [History.finish,hp.2.2,heq] at hf
  refine ⟨_,hl',h₂.trans hs,h₁.trans hf,?_,?_⟩
  · rw [← hp']; exact he
  rintro c ⟨h₀,(hc' : c ∈ Icc l (pre t))⟩
  rw [site_piece hp.1.2.2.2.1 hc']
  exact hw _ (on_path hp h₀ ⟨hc'.1,hc'.2.trans hb⟩)

lemma quietCentre {p : History} {A : Sources} (hn : regular n) (hr : 0 < r)
    (hz : Inside d r z) (hq : ∀ i, ¬ring n i (d.T - (z.1+2*r).toNNReal))
    (hc : PostCentre S d n v K r z.1 z.2 A p) :
    AtCentre S d n v K r z.1 z.2 A p := by
  have hp := hc.1.1
  obtain ⟨h₁,h₂,h₃,_⟩ := room hr hz
  have h₄ : rightFace d z r ≤ post 0 := post_zero _
  have h₅ : hi d z r ≤ rightFace d z r := pre_le_post _
  have ha := (layer_on d (z.1-2*r) false).1
  have hb := (layer_on d (z.1+2*r) false).1
  have hb' := (layer_on d (z.1+2*r) true).1
  have he : p.site (rightFace d z r) = p.site (hi d z r) :=
    (quietSlice hn hq hp (h₁.trans h₂) h₄).1
  refine ⟨hc.1,hc.2.1,?_,?_⟩
  · have k₁ := Site.split_three hp ha hb h₁ h₂ h₃
    have k₂ := Site.split_three hp ha hb' h₁ (h₂.trans h₅) h₄
    have k₃ := Site.split_three hp hb hb' (h₁.trans h₂) h₅ h₄
    have k₄ := pay_split hp (on_path hp hb ⟨h₁.trans h₂,h₃⟩)
    have k₅ : 0 ≤ pay (p.restrict (hi d z r) (rightFace d z r)) := Nat.cast_nonneg _
    unfold lo hi rightFace at *
    linarith only [hc.2.2.1,k₁,k₂,k₃,k₄,k₅]
  intro t ht e i hi'
  obtain ⟨hl,hu⟩ := hc.2.2.2 t ht e i hi'
  change Connect _ _ _ _ _ _ (rightFace d z r) _ (p.site (rightFace d z r)) at hu
  rw [he] at hu
  refine ⟨hl,quietConnect hn hq ?_ hu⟩
  have h : time (atLayer d t e) < time (atLayer d (z.1+2*r) false) := by
    obtain ⟨hx,hy⟩ := hz
    obtain ⟨ht,ht'⟩ := ht
    rw [layer_time ⟨by linarith,by linarith⟩,layer_time ⟨by linarith,by linarith⟩]
    linarith
  exact Prod.Lex.toLex_le_toLex.mpr (.inl h)

lemma post_ae (hn : Clocks P N) (hr : 0 < r) (hz : Inside d r z) :
    ∀ᵐ ω ∂P, N ω ∈ postPass S d v K r z → N ω ∈ passes S d v K r z := by
  filter_upwards [(depth_and_good hn).2,ae_all_iff.mpr fun i =>
    Cell.quiet_at hn i (d.T - (z.1+2*r).toNNReal)] with ω hg hq
  intro h
  obtain ⟨_,p,q,hp,hq',ha⟩ := (postPass_iff hg hr hz).mp h
  exact (passes_iff hg hr hz).mpr ⟨hz,p,q,quietCentre hg.1 hr hz hq hp,
    quietCentre hg.1 hr hz hq hq',ha⟩

end TetrominoDeposition.Sh.AnchorTestCount
