/- Le Chen. A4. Attach the replayed outer witnesses. The two witnesses may come from different lists. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Centre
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

open Shells.CuttingPlanarity (site_piece)

namespace Change

variable (C : Change S d n m v K r b h L z)
include C

lemma attach (hc : AtCentre S d n v K r z.1 z.2 A p)
    (hq : CorePiece d z b (S.W r) m q) (hh : h ≤ gain v q)
    (hv : value m d v A ≤ value n d v A + 4*(K*S.B r) + gain v q) :
    value n d v A + h - 4*(K*S.B r) ≤ value m d v A ∧
    ∃ w, d.nearWinner m A (8*(K*S.B r)) w ∧
      Trace (pre d.T) (lo d z r) p w ∧ Narrow d r (S.W r) K z w := by
  obtain ⟨hl,hl₀,hl₁,hu,hu₀,i,hi₀,hg⟩ := outer C.hr C.hz hc
  obtain ⟨s,hs,hs₀,hs₁,hs₂,hs₃⟩ := C.centre hc hq
  obtain ⟨_,hw,ho,_⟩ := room C.hr C.hz
  obtain ⟨l,hl',htl,hl₂,hl₃,hl₄⟩ := replay C.old.1 C.new.1 C.add.1 hl (hw.trans ho)
  obtain ⟨u,hu',htu,hu₂,_,hu₄⟩ := replay C.old.1 C.new.1 C.add.1 hu le_rfl
  obtain ⟨hx,hx',h₁,h₂⟩ := glue hl' hs ((hl₃.trans hl₁).trans hs₀.symm)
  obtain ⟨hy,_,h₃,h₄⟩ := glue hx hu' ((hx'.trans hs₁).trans (hu₂.trans hu₀).symm)
  let w := (l.join s).join u
  have hw₀ : w.start = A.site i := hl₂.trans (hl₀.trans hi₀)
  have htop := top_bound (A := A) C.new hy hw₀ v
  have hlow : value n d v A + gain v q - 4*(K*S.B r) ≤ A.offer i + gain v w := by
    change _ ≤ _ + gain v ((l.join s).join u)
    rw [gain_join hx hu',gain_join hl' hs,gain_eq hl',gain_eq hu']
    rw [gain_eq hl,gain_eq hu] at hg
    linarith only [hg,hs₂,hl₄,hu₄]
  have ht : Trace (pre d.T) (lo d z r) p w := by
    intro a ha ht
    unfold w
    rw [h₃ a (ht.2.trans hw),h₁ a ht.2,htl a ha ht,site_piece hc.1.1.1.2.2.2.1 ht]
  refine ⟨le_trans (b := A.offer i + gain v w) (by linarith only [hh,hlow]) htop,
    w,⟨hy,_,⟨i,hw₀,rfl⟩,?_,?_⟩,ht,?_⟩
  · exact sub_nonneg.mpr ((Site.maximum_eq C.new A d.T).2 ⟨_,hy,i,hw₀,rfl⟩)
  · change _ ≤ _ + Addition.gain v ((l.join s).join u) at hlow
    rw [gain_eq hy] at hlow
    unfold value at hv hlow
    unfold w
    linarith only [hlow,hv]
  · intro t h e
    obtain ⟨ha,ha'⟩ := layer_on d t e
    have h₀ := hc.2.1 t h e
    rcases le_total (atLayer d t e) (lo d z r) with hle|hle
    · rw [ht _ ha ⟨ha'.1,hle⟩]
      exact h₀
    unfold w
    rcases le_total (atLayer d t e) (hi d z r) with hh'|hh'
    · rw [h₃ _ hh',h₂ _ hle]
      exact hs₃ _ (on_path hs ha ⟨hle,hh'⟩)
    · have hh₀ := show atLayer d t e ∈ Icc (hi d z r) (post 0) from ⟨hh',ha'.2⟩
      rw [h₄ _ hh',htu _ ha hh₀,site_piece hc.1.1.1.2.2.2.1 hh₀]
      exact h₀

end Change

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
