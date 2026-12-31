/-
Le Chen. A frequent joint midpoint test along a low-variation list. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinWindow
public import TetrominoDeposition.Shells.Interior.TwinDistance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab spliceFace splicePanel)
open Variables (Scales)

def TwinNear (a t W U b h : ℝ) (j : ℕ) (i : ℤ) (Z : Cell.Copies) : Prop :=
  let Y := Mid (a+j*t) t (binCenter W i) (twinRadius U * W) b
  Near h (Y Z.1) (Y Z.2)

def TwinRecord (m : ℕ) (I : Finset ℤ) (U : ℝ) (A : ℕ → ℤ → Prop) : Prop :=
  ∃ b, b 0 ∈ I ∧ variation m b ≤ U*m ∧ ∃ J : Finset ℕ,
    J ⊆ Finset.range m ∧ m ≤ 2*J.card ∧ ∀ j ∈ J, A j (b j)

def TwinReady (X : AxisZ) (a t v R L : ℝ) (m : ℕ) : Prop :=
  Cutting X ∧ FiniteSearch X ∧ PanelFloor X a (m*t) v R L ∧
    ∀ j : ℕ, j < m → ∀ z, ¬ Launch X (a+j*t+t) z

variable {a t v W U b h w R L H : ℝ} {X Y : AxisZ} {p q : History} {m : ℕ}

lemma twin_record (ht : 0 < t) (hm : 0 < m) (hw : 0 < W) (hU : 0 < U) (hb : 0 < b)
    (hP : TwinReady X a t v R L m) (hQ : TwinReady Y a t v R L m)
    (hp : panel a (m*t) X p) (hq : panel a (m*t) Y q)
    (hs : p.start ∈ siteWindow 0 R) (ht' : q.start ∈ siteWindow 0 R)
    (hc : p.cost v ≤ H) (hd : q.cost v ≤ H) (hL : H+L ≤ m/8*b)
    (he : p.Close q none w) (hx : w ≤ W) (hy : w ≤ h) {I : Finset ℤ}
    (hi : twinBins a t W p 0 ∈ I) (hu : variation m (twinBins a t W p) ≤ U*m) :
    TwinRecord m I U (fun j i => TwinNear a t W U b h j i (X,Y)) := by
  obtain ⟨u,hu',h₁⟩ := twin_losses hP.1 hP.2.1 ht hm hP.2.2.1 hp hs hc
  obtain ⟨z,hz',h₂⟩ := twin_losses hQ.1 hQ.2.1 ht hm hQ.2.2.1 hq ht' hd
  obtain ⟨ha,hjoin,_⟩ := twin_panel_sum hP.1 ht hp v
  have ha' := (twin_panel_sum hQ.1 ht hq v).1
  obtain ⟨J,hJ,hsize,hgood⟩ := twin_choice hU hb hu
    (fun j hj => (hu' j hj).nonneg (ha j hj) v)
    (fun j hj => (hz' j hj).nonneg (ha' j hj) v) (h₁.trans hL) (h₂.trans hL)
  refine ⟨_,hi,hu,J,hJ,hsize,fun j hj => ?_⟩
  have hj' := Finset.mem_range.mp (hJ hj)
  obtain ⟨hs',hf',hm'⟩ := twin_distances hP.1 hQ.1 hp hq he ht hj'
  obtain ⟨hg,hf,hl⟩ := hgood j hj
  obtain ⟨hu₁,hu₂,hz₁,hz₂⟩ := twin_window hw hU hj' hjoin hg (hs'.trans hx) (hf'.trans hx)
  exact ⟨_,(hu' j hj').mid (ha j hj') hP.1 ht (hP.2.2.2 j hj') hu₁ hu₂ hf,
    _,(hz' j hj').mid (ha' j hj') hQ.1 ht (hQ.2.2.2 j hj') hz₁ hz₂ hl,hm'.trans hy⟩

end TetrominoDeposition.Shells.Interior
