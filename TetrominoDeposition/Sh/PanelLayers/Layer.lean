/-
Le Chen. Square V.3 Chapter 20. One listed price belongs to both endpoints. Every replacement
in A1 retains the same index, even when several prices use that pair.
-/
module

public import TetrominoDeposition.Sh.PanelLayers.MotionDefs
public import TetrominoDeposition.Sh.PanelBands.Sample
public import TetrominoDeposition.Shells.Diameter.Mesh

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace TetrominoDeposition.Sh.PanelLayers
open Graphical Shells
open Cell (AxisZ)
open Variables (Scales)

variable {m : ℕ} {ends : Fin m → ℤ × ℤ} {r : Fin m → ℝ}
  {n : Counts} {a T b w : ℝ} {p : History}

def Spot (n : Counts) (a T b w : ℝ) (c : Layer) (ends : Fin m → ℤ × ℤ) (r : Fin m → ℝ) :=
  ∃ p q, AnchorPanel.Near n a T ends r b p ∧ AnchorPanel.Near n a T ends r b q ∧
    p.On none c ∧ q.On none c ∧ w < |(p.site c:ℝ)-q.site c|

lemma on_slab (hp : AnchorPanel.Near n a T ends r b p) :
    Diameter.slab a T (Anchor.axis n) p :=
  let ⟨_,_,h,_⟩ := hp
  h.1

lemma wide_mono {b' w' : ℝ} (hb : b ≤ b') (hw : w' ≤ w)
    (h : AnchorPanel.Wide n a T b w ends r) : AnchorPanel.Wide n a T b' w' ends r := by
  have step {q : History} (hq : AnchorPanel.Near n a T ends r b q) :
      AnchorPanel.Near n a T ends r b' q := by
    obtain ⟨x,u,hx,hu,h⟩ := hq
    exact ⟨x,u,hx,hu,h.trans hb⟩
  obtain ⟨p,q,c,hp,hq,hc,hc',hd⟩ := h
  exact ⟨p,q,c,step hp,step hq,hc,hc',hw.trans_lt hd⟩

lemma charge {Ω : Type*} (N : Ω → Counts) (ω : Ω × Ω) (v : ℝ) (ha : a+T ≤ 0)
    {I : Set ℤ} (hf : ∀ i, (ends i).1 ∈ I ∧ (ends i).2 ∈ I)
    (hp : AnchorPanel.Near (N ω.2) a T ends r b p) :
    p.start ∈ I ∧ p.finish ∈ I ∧
      Near (PanelBands.sample N ω) (before a) (after (a+T)) v b p := by
  obtain ⟨x,M,⟨hu,i,hi,rfl⟩,hM,hd⟩ := hp
  have he := hf i
  rw [← hi] at he
  refine ⟨he.1,he.2,(PanelBands.sample_across ha).mpr hu,?_⟩
  intro q hq hs ht
  have heq : (q.start,q.finish) = ends i := by rw [hs,ht,hi]
  have h₁ : r i + Anchor.pay q ≤ M :=
    hM.2 ⟨q,(PanelBands.sample_across ha).mp hq,i,heq,rfl⟩
  rw [SlabCost.cost,SlabCost.cost,History.duration,History.duration,
    hu.2.1,hu.2.2,hq.2.1,hq.2.2]
  linarith only [hd,h₁]

end TetrominoDeposition.Sh.PanelLayers
