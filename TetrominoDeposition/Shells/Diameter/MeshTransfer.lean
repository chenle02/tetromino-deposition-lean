/-
Le Chen. Move both contenders to a common deterministic mesh face. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.MeshLayer
public import TetrominoDeposition.Shells.Diameter.Intervals
public import TetrominoDeposition.Shells.Diameter.WideProbe
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

variable {S : Scales} {v s A a T L b w W : ℝ} {n N : ℕ}
  {X : AxisZ} {l : Layout n} {r : Fin n → ℝ}

lemma mesh_transfer (hN : 1 ≤ N) (hL : 0 < L) (hT : N*L = T) (hs : s ≤ L)
    (hw : w + 2*(A*S.W L) ≤ W)
    (h : ∀ p, Contender (slab a T X) (l.price r) b p → RangeCost S v s A p)
    (he : Wide a T b W l r X) :
    ∃ j < N, WideAt a T b w (meshLeft a L j) l r X ∨ WideAt a T b w (meshRight a L j) l r X := by
  obtain ⟨c,p,q,hp,hq,hpc,hqc,hd⟩ := he
  obtain ⟨j,hj,hc⟩ := mesh_cover hN hT ((slab_on (contender_slab hp)).mp hpc).2
  obtain ⟨hl,hg,hu⟩ := mesh_faces a hL hT hj
  have move (z : History) (hz : Contender (slab a T X) (l.price r) b z) (hzc : z.On none c)
      (f : Layer) (hf : IsLayer none f) (hf' : f ∈ Icc (meshLeft a L j) (meshRight a L j)) :
      z.On none f ∧ |(z.site c:ℝ) - z.site f| ≤ A*S.W L := by
    have ho := (slab_on (contender_slab hz) (c := f)).mpr ⟨hf,hl.trans hf'.1,hf'.2.trans hu⟩
    have h₁ : z.On none (meshLeft a L j) :=
      (slab_on (contender_slab hz)).mpr ⟨.inl rfl,hl,hg.trans hu⟩
    have h₂ : z.On none (meshRight a L j) :=
      (slab_on (contender_slab hz)).mpr ⟨.inr (.inl rfl),hl.trans hg,hu⟩
    have hb := h z hz _ _ h₁ h₂ hg
    rw [mesh_span] at hb
    exact ⟨ho,(hb hs).2 c f hzc ho hc hf'⟩
  have lift (f : Layer) (hf : IsLayer none f) (hf' : f ∈ Icc (meshLeft a L j) (meshRight a L j)) :
      WideAt a T b w f l r X := by
    obtain ⟨h₁,hu₁⟩ := move p hp hpc f hf hf'
    obtain ⟨h₂,hu₂⟩ := move q hq hqc f hf hf'
    refine ⟨p,q,hp,hq,h₁,h₂,?_⟩
    rw [abs_sub_comm] at hu₂
    linarith only [hw,hd,hu₁,hu₂,abs_sub_le (p.site c:ℝ) (p.site f) (q.site c),
      abs_sub_le (p.site f:ℝ) (q.site f) (q.site c)]
  refine ⟨j,hj,?_⟩
  by_cases he : c = meshRight a L j
  · exact .inr (lift _ (.inr (.inl rfl)) ⟨hg,le_rfl⟩)
  · exact .inl (lift _ (.inl rfl) ⟨le_rfl,hg⟩)

end TetrominoDeposition.Shells.Diameter
