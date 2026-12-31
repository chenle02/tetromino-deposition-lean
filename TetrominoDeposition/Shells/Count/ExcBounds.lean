/-
Le Chen. Uniform bounds on paths with endpoints in the small window. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ExcClip

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (splice_restrict splice_start splice_before_lt_after)

namespace Exc

structure Bounds (X Y : AxisZ) (v W L u b y : ℝ) : Prop where
  cutX : Cutting X
  cutY : Cutting Y
  keep : ∀ t z, Launch X t z → Launch Y t z
  added : ∀ t z, Launch Y t z → ¬ Launch X t z →
    t ∈ Ioo u (u+b) ∧ z.1 ∈ siteWindow y W
  width : 2 ≤ W
  pos : 0 < L
  loss : Loss Y v W L u b y
  stay : ∀ q, Common.Segment u b y (3*W) Y q → q.centered v ≤ L
  old : ∀ q, Portion X u b q → q.start ∈ siteWindow y (4*W) →
    q.finish ∈ siteWindow y (4*W) → q.centered v ≤ L

def Short (Y : AxisZ) (v W L u b y : ℝ) (n : ℕ) : Prop :=
  ∀ p : History, p.steps.length < n → Portion Y u b p → p.start ∈ siteWindow y (W+1) →
    p.finish ∈ siteWindow y (W+1) → p.centered v ≤ L

variable {X Y : AxisZ} {v W L u b y : ℝ} {p q : History}

lemma Bounds.join (D : Bounds X Y v W L u b y)
    (hp : Portion X u b p) (hq : Portion X u b q)
    (ha : p.last = q.first) (he : p.finish = q.start)
    (hi : p.start ∈ siteWindow y (4*W)) (hj : q.finish ∈ siteWindow y (4*W)) :
    p.centered v + q.centered v ≤ L := by
  have hp' : p.Across X none p.first p.last := ⟨hp.1,rfl,rfl⟩
  have hq' : q.Across X none p.last q.last := ⟨hq.1,ha.symm,rfl⟩
  obtain ⟨hr,hf⟩ := Diameter.splice_two D.cutX hp' hq' he
  rw [← add_join ha]
  exact D.old (p.join q) ⟨hr.1,hp.2.1,hq.2.2⟩ hi (hf.symm ▸ hj)

end Exc

end TetrominoDeposition.Shells.Count
