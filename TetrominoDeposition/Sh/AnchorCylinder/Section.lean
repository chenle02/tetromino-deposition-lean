/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.SplitClock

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

open Shells.CuttingPlanarity

variable {s t l r : Layer}

/-- Every allowed competitor has the same two endpoints. -/
def Own (n : Counts) (s t : Layer) (h : ℝ) (p : History) :=
  path n s t p ∧ ∀ q, path n s t q → q.start = p.start → q.finish = p.finish →
    pay q ≤ pay p + h

lemma split (hp : path n s t p) (hl : p.On none l) (hr : p.On none r) (hle : l ≤ r) :
    ∃ u w z, path n s l u ∧ path n l r w ∧ path n r t z ∧ u.start = p.start ∧
      u.finish = p.site l ∧ w.start = p.site l ∧ w.finish = p.site r ∧
      z.start = p.site r ∧ z.finish = p.finish ∧
      pay p = pay u + pay w + pay z ∧ ∀ c ∈ Icc l r, w.site c = p.site c := by
  have hlo : l ∈ Icc s t := by rw [← hp.2.1,← hp.2.2]; exact hl.2
  have hhi : r ∈ Icc s t := by rw [← hp.2.1,← hp.2.2]; exact hr.2
  obtain ⟨h₁,h₂,he,hs,hf⟩ := cut_path hp hl.1 hlo
  obtain ⟨h₃,h₄,hf',hg,he'⟩ := cut_path h₂ hr.1 ⟨hle,hhi.2⟩
  have ht (c : Layer) (hv : c ∈ Icc l t) : (p.restrict l t).site c = p.site c :=
    site_piece hp.1.2.2.2.1 hv
  have hright := ht r ⟨hle,hhi.2⟩
  refine ⟨_,_,_,h₁,h₃,h₄,hs,he,hg,hf'.trans hright,hright,he'.trans hf,?_,?_⟩
  · rw [pay_split hp hl,pay_split h₂ (on_path h₂ hr.1 ⟨hle,hhi.2⟩)]
    ring
  · intro c hc
    exact (site_piece h₂.1.2.2.2.1 hc).trans (ht c ⟨hc.1,hc.2.trans hhi.2⟩)

lemma own_part (hp : Own n s t h p) (hl : p.On none l) (hr : p.On none r)
    (hle : l ≤ r) :
    ∃ w, Own n l r h w ∧ w.start = p.site l ∧ w.finish = p.site r ∧
      ∀ c ∈ Icc l r, w.site c = p.site c := by
  obtain ⟨u,w,z,hu,hw,hz,hs,he,ha,hb,hc,hf,ht,hsites⟩ := split hp.1 hl hr hle
  refine ⟨w,⟨hw,?_⟩,ha,hb,hsites⟩
  intro q hq h₁ h₂
  obtain ⟨huq,hf',_⟩ := glue hu hq (he.trans (h₁.trans ha).symm)
  obtain ⟨hv,he',_⟩ := glue huq hz (hf'.trans ((h₂.trans hb).trans hc.symm))
  have hh := hp.2 _ hv hs (he'.trans hf)
  rw [pay_join,pay_join] at hh
  linarith

end Bands

end TetrominoDeposition.Sh.AnchorCylinder
