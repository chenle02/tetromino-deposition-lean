/-
Le Chen. Transferring diameter and meetings from the pieces. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylCover
public import TetrominoDeposition.Shells.Interior.CylCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {m : ℕ} {n : ℕ} {a T y W w s l b h β H : ℝ} {X : AxisZ}
  {e : Fin m → ℤ × ℤ} {r : Fin m → ℝ}

def Together (a T y W w b s l h : ℝ) (e : Fin m → ℤ × ℤ)
    (r : Fin m → ℝ) (X : AxisZ) : Prop :=
  ∀ p q, Retained a T y W w b e r X p → Retained a T y W w b e r X q →
    (cylPiece s l p).Close (cylPiece s l q) none h ∧
    ¬ (cylPiece s l p).Apart (cylPiece s l q) none

lemma edge_slice (a : ℝ) (hl : 0 < l) (hn : n*l = T) (i : Fin n) :
    Slice a T (edge a l i) l :=
  ⟨(edge_range hl.le hn i).1,hl,(edge_range hl.le hn i).2⟩

lemma cyl_together (hc : Cutting X) (hl : 0 < l) (hn : n*l = T) (hn' : 0 < n)
    (hb : 2*l < β*T) (hh : h ≤ H)
    (he : ∀ i : Fin n, Together a T y W w b (edge a l i) l h e r X) :
    ¬ Fail a T y W w b H (β*T) e r X := by
  rintro ⟨p,q,hp,hq,hf⟩
  have hs := cyl_slab hp
  have ht := cyl_slab hq
  apply hf
  constructor
  · intro c hu _
    obtain ⟨h₁,h₂,h₃⟩ := (slab_on hs).mp hu
    obtain ⟨i,hi⟩ := cyl_edge hn hn' (t := time c) (a := a) ⟨time_mono h₂,time_mono h₃⟩
    have hv := cyl_edge_layer h₁ hi
    have hd := edge_slice a hl hn i
    have hw := ((he i p q hp hq).1 c ⟨h₁,hv⟩ ⟨h₁,hv⟩).trans hh
    rwa [hd.site hc hs hv,hd.site hc ht hv] at hw
  intro x z hx hz hg
  obtain ⟨i,hi,hj⟩ := edge_meets hl hn hb hx hz hg
  have hd := edge_slice a hl hn i
  have hm := (he i p q hp hq).2
  unfold History.Apart at hm
  push Not at hm
  obtain ⟨c,h₁,h₂,h₃⟩ := hm
  have hv : c ∈ Icc (before (edge a l i)) (after (edge a l i+l)) := h₁.2
  refine ⟨c,⟨hi.trans_le (time_mono hv.1),(time_mono hv.2).trans_lt hj⟩,
    cyl_on hd hs h₁,cyl_on hd ht h₂,?_⟩
  rwa [hd.site hc hs hv,hd.site hc ht hv] at h₃

end TetrominoDeposition.Shells.Interior
