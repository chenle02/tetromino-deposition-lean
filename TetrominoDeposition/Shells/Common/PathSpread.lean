/-
Le Chen. Two cuts control the distance between any two visits. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.Target
public import TetrominoDeposition.Shells.Interior.CylConfined
public import TetrominoDeposition.Shells.Diameter.SpliceCut
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Diameter (splice_cost splice_restrict)

variable {u b y w v W L : ℝ} {X : AxisZ} {p : History} {c d : Layer}

lemma Segment.restrict (hp : Segment u b y w X p) (hc : Cutting X)
    (h₁ : IsLayer none c) (h₂ : IsLayer none d) (hw : p.Within c d) :
    Segment u b y w X (p.restrict c d) :=
  ⟨(hc.1 p none hp.1 c d h₁ h₂ hw).1.1,hp.2.1.trans hw.1,hw.2.2.trans hp.2.2.1,
    Interior.cyl_restrict hc hp.1 hp.2.2.2 h₁ h₂ hw⟩

namespace Path

private lemma price (q : History) (v : ℝ) : q.cost v = -q.centered v := by
  rw [History.cost,History.centered,neg_sub]

lemma ordered_distance (hc : Cutting X) (hL : 0 < L)
    (hu : ∀ q, Segment u b y (3*W) X q → q.centered v ≤ L)
    (hd : ∀ q, Segment u b y (3*W) X q →
      W ≤ |(q.displacement:ℝ)| → q.centered v ≤ -4*L)
    (hp : Segment u b y (3*W) X p) (hx : 0 < p.centered v)
    (h₁ : p.On none c) (h₂ : p.On none d) (hle : c ≤ d) :
    |(p.site d:ℝ)-p.site c| < W := by
  by_contra! hfar
  have hw : p.Within c d := ⟨h₁.2.1,hle,h₂.2.2⟩
  have hleft := hu _ (hp.restrict hc hp.1.1 h₁.1 ⟨le_rfl,h₁.2⟩)
  have hright := hu _ (hp.restrict hc h₂.1 hp.1.2.1 ⟨h₂.2.1,h₂.2.2,le_rfl⟩)
  obtain ⟨_,hs,hf⟩ := splice_restrict hc hp.1 h₁.1 h₂.1 hw
  have hmid := hd _ (hp.restrict hc h₁.1 h₂.1 hw) (by
    rw [History.displacement,hs,hf,Int.cast_sub]
    exact hfar)
  have hsum := splice_cost hc hp.1 h₁.1 h₂.1 hw v
  simp only [price] at hsum
  linarith only [hL,hx,hleft,hright,hmid,hsum]

lemma distance (hc : Cutting X) (hL : 0 < L)
    (hu : ∀ q, Segment u b y (3*W) X q → q.centered v ≤ L)
    (hd : ∀ q, Segment u b y (3*W) X q →
      W ≤ |(q.displacement:ℝ)| → q.centered v ≤ -4*L)
    (hp : Segment u b y (3*W) X p) (hx : 0 < p.centered v)
    (h₁ : p.On none c) (h₂ : p.On none d) : |(p.site d:ℝ)-p.site c| < W := by
  rcases le_total c d with h|h
  · exact ordered_distance hc hL hu hd hp hx h₁ h₂ h
  rw [abs_sub_comm]
  exact ordered_distance hc hL hu hd hp hx h₂ h₁ h

end Path

end TetrominoDeposition.Shells.Common
