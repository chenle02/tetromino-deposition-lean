/- Le Chen. A4. Cut a new, sufficiently high scoring path at its first and last added decisions. Its middle cannot escape. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Change
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Addition (gain Segment)
open Shells.Count.Exc (Portion)
open Shells.CuttingPlanarity (cutting site_initial)

variable {n m : Counts} {d : Data} {v K r b h L : ℝ} {S : Scales} {z : Point}
  {A : Sources} {p q : History}

def CorePiece (d : Data) (z : Point) (b W : ℝ) (m : Counts) (q : History) : Prop :=
  Segment d.T z b (3*W) m q ∧ q.start ∈ siteWindow z.2 (W+1) ∧ q.finish ∈ siteWindow z.2 (W+1)

def Embedded (p q : History) : Prop :=
  ∀ a, q.On none a → p.On none a ∧ p.site a = q.site a

namespace Change

variable (C : Change S d n m v K r b h L z)
include C

lemma extract {w : History} (hc : AtCentre S d n v K r z.1 z.2 A w)
    (hp : path m (pre d.T) (post 0) p)
    {i : Fin A.size} (hs : p.start = A.site i)
    (ht : value n d v A + 4*(K*S.B r) < A.offer i + gain v p) :
    ∃ q, CorePiece d z b (S.W r) m q ∧ Embedded p q ∧
      A.offer i + gain v p ≤ value n d v A + 4*(K*S.B r) + gain v q := by
  have D := C.bounds hc
  rcases Exc.exc_decompose D.cutY D.keep D.added hp.1 with ho|⟨a,c,ha,hc',hw,ha',hc₁,h₁,h₂,hl,hu⟩
  · have he := top_bound (A := A) (d := d) (p := p) C.old ⟨ho,hp.2⟩ hs v
    linarith only [he,ht,C.pos]
  let x := p.restrict a c
  obtain ⟨hx,hx₀,hx₁⟩ := Diameter.splice_restrict D.cutY hp.1 ha hc' hw
  have hpo : Portion (axis m) (z.1-d.T) b x := ⟨hx.1,ha',hc₁⟩
  obtain ⟨_,h₃,h₄⟩ := C.portion hpo
  have hb : p.Within a c := hw
  change p.first ≤ a ∧ a ≤ c ∧ c ≤ p.last at hb
  rw [hp.2.1,hp.2.2] at hb
  rw [hp.2.1] at hl
  rw [hp.2.2] at hu
  obtain ⟨_,_,hl₁,hl₂,_⟩ := cut_path hp ha ⟨hb.1,hb.2.1.trans hb.2.2⟩
  have low : path n (pre d.T) a (p.restrict (pre d.T) a) := ⟨hl,rfl,rfl⟩
  have up : path n c (post 0) (p.restrict c (post 0)) := ⟨hu,rfl,rfl⟩
  have hwid : S.W r+1 ≤ 4*S.W r := by linarith only [C.hw]
  have H := pieces C.old C.hr C.hz hc low up
    ⟨(C.face ha h₃).1,by rw [hl₁]; exact le_trans h₁ hwid⟩
    ⟨(C.face hc' h₄).1,le_trans h₂ hwid⟩ (hl₂.trans hs)
  have H' : A.offer i + gain v p ≤ value n d v A + 4*(K*S.B r) + gain v x := by
    change _ ≤ _ + gain v (p.restrict a c)
    rw [gain_eq low,gain_eq up] at H
    rw [gain_eq hp,gain_eq (n := m) hx]
    linarith only [H,Site.split_three hp ha hc' hb.1 hb.2.1 hb.2.2]
  have hi₀ : x.start ∈ siteWindow z.2 (S.W r+1) := hx₀.symm ▸ h₁
  have hi₁ : x.finish ∈ siteWindow z.2 (S.W r+1) := hx₁.symm ▸ h₂
  have hconf : x.Confined none (siteWindow z.2 (3*S.W r)) := by
    by_contra he
    have hneg := D.escape (D.short x.steps.length) hpo le_rfl hi₀ hi₁ he
    linarith only [ht,H',hneg]
  refine ⟨x,⟨C.segment ⟨hx.1,ha',hc₁,hconf⟩,hi₀,hi₁⟩,?_,H'⟩
  intro y hy
  exact ⟨⟨hy.1,hw.1.trans hy.2.1,hy.2.2.trans hw.2.2⟩,
    (Shells.CuttingPlanarity.site_piece hp.1.2.2.2.1 (show y ∈ Icc a c from hy.2)).symm⟩

end Change

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
