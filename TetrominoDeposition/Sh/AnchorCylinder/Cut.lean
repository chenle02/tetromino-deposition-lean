/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Outer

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

open Shells.CuttingPlanarity

namespace LocalPrice

variable {Q : Box} {n : Counts} {J : Bool} {a b : Layer} {x y : ℤ}
  {p q : History} {v h : ℝ}

lemma in_span (hr : 0 < Q.r) (hz : Active Q.d Q.r Q.b)
    {c : Layer} (hc : band Q.d Q.b.1 (6*Q.r) c) :
    c ∈ Icc (pre Q.d.T) (post 0) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hc.2
  unfold age at hl hu
  have h₁ : -(Q.d.T:ℝ) < time c := by linarith [hz.1]
  have h₂ : time c < -(↑(0:Time):ℝ) := by rw [NNReal.coe_zero];linarith [hz.2]
  exact ⟨Prod.Lex.le_iff.mpr (.inl h₁),Prod.Lex.le_iff.mpr (.inl h₂)⟩

/-- Split at both faces. Only the original band is constrained on the
two outer paths. Both sites of each decision inside the cut survive. -/
lemma slice (hr : 0 < Q.r) (hz : Active Q.d Q.r Q.b)
    (ha : band Q.d Q.b.1 (6*Q.r) a) (hb : band Q.d Q.b.1 (6*Q.r) b) (hab : a ≤ b)
    (hp : Scored Q n J p v) :
    ∃ u z, path n a b u ∧ u.start = p.site a ∧ u.finish = p.site b ∧
      (∀ c ∈ Icc a b, u.site c = p.site c) ∧
      z ∈ outside Q n J a b (p.site a) (p.site b) ∧ v = z + pay u := by
  obtain ⟨h,⟨i,hi,hv⟩,hc⟩ := hp
  have hl := in_span hr hz ha
  have hu := in_span hr hz hb
  let l := p.restrict (pre Q.d.T) a
  let t := p.restrict a (post 0)
  let r := t.restrict b (post 0)
  let u := t.restrict a b
  obtain ⟨h₁,h₂,he,hs,_⟩ := cut_path h ha.1 hl
  obtain ⟨h₃,h₄,hf,hg,_⟩ := cut_path h₂ hb.1 ⟨hab,hu.2⟩
  have ht (c : Layer) (hv : c ∈ Icc a (post 0)) : t.site c = p.site c :=
    site_piece h.1.2.2.2.1 hv
  have hr' : r.start = p.site b := ht b ⟨hab,hu.2⟩
  refine ⟨u,(listOf Q.d J).offer i + pay l + pay r,h₃,hg,hf.trans hr',?_,?_,?_⟩
  · intro c hv
    exact (site_piece h₂.1.2.2.2.1 hv).trans (ht c ⟨hv.1,hv.2.trans hu.2⟩)
  · refine ⟨l,r,_,h₁,h₄,⟨i,hs.trans hi,rfl⟩,he,hr',rfl,?_,?_⟩
    · intro c hband hca
      have hh : l.site c = p.site c :=
        site_piece h.1.2.2.2.1 ⟨(in_span hr hz hband).1,hca⟩
      rw [hh]
      exact hc c hband
    · intro c hband hbc
      have hend := (in_span hr hz hband).2
      have hh : r.site c = p.site c :=
        (site_piece h₂.1.2.2.2.1 ⟨hbc,hend⟩).trans (ht c ⟨hab.trans hbc,hend⟩)
      rw [hh]
      exact hc c hband
  · rw [hv,pay_split h (on_path h ha.1 hl),
      pay_split h₂ (on_path h₂ hb.1 ⟨hab,hu.2⟩)]
    unfold l r u t
    ring

end LocalPrice

end TetrominoDeposition.Sh.AnchorCylinder
