/-
Le Chen. Passing the original slack to any complete piece. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylLower
public import TetrominoDeposition.Shells.Diameter.Association

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {m : ℕ} {a T y W w s l b : ℝ} {X : AxisZ}
  {ends : Fin m → ℤ × ℤ} {r : Fin m → ℝ} {p : History}

lemma cyl_slab (hp : Retained a T y W w b ends r X p) : slab a T X p := by
  obtain ⟨⟨_,⟨_,_,_,hs,_⟩,_⟩,_⟩ := hp
  exact hs.1.1

lemma cyl_ledger (hs : Slice a T s l) (hc : Cutting X) (hf : FiniteSearch X)
    (he : ExitPiece s l y W w X) :
    ∃ U V, CylLedger a T y W w s l X U V := by
  obtain ⟨U,hU⟩ := table_exists (a := before a) (b := before s) hc hf (site_finite y W)
  obtain ⟨V,hV⟩ := table_exists (a := after (s+l)) (b := after (a+T)) hc hf (site_finite y W)
  exact ⟨U,V,hc,hf,hs,hU,hV,he⟩

lemma cyl_control {K H : ℝ} (hw : w ≤ K) (hb : b ≤ H)
    (hs : Slice a T s l) (hc : Cutting X) (hf : FiniteSearch X)
    (he : ExitPiece s l y W w X) (hp : Retained a T y W w b ends r X p) :
    Own s l y K H X (cylPiece s l p) := by
  obtain ⟨_,_,h⟩ := cyl_ledger hs hc hf he
  obtain ⟨hi,hj⟩ := hs.window hc (cyl_slab hp) hp.2
  have ho := cyl_own hf (h.retain hp) hi hj
  obtain ⟨i,j,d,hd,hd'⟩ := ho
  exact ⟨le_trans i hw,le_trans j hw,d,hd,hd'.trans hb⟩

end TetrominoDeposition.Shells.Interior
