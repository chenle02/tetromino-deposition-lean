/-
Le Chen. The change of a whole collection against the changes of its single boxes. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Actual
public import TetrominoDeposition.Shells.Lines.Returns
public import TetrominoDeposition.Shells.Lines.Pieces

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (Region)
open Insertion

variable {I : Type} {read : Reader} {k : Request → Rule} {r : I → Request}
  {o : I → Origin} {Q : Region} {J : Finset I} {u : Seeds I} {X : Clock}

/-- At a place that no other box of the collection contains, the change of the collection
has the launches of the change of the box i alone. -/
theorem joint_launch (h : Applies read k r o J X.1 u) {i : I} (hi : i ∈ J)
    (h₁ : Applies read k r o {i} X.1 u) {t : ℝ} {z : Tag}
    (hz : ∀ j ∈ J, j ≠ i → ¬ Inside (r j).band (o j) t z.1) :
    Launch (act read k r o X (u,J)).1 t z ↔ Launch (act read k r o X (u,{i})).1 t z := by
  rw [h.act,h₁.act,(h.adds X.2).2.2,(h₁.adds X.2).2.2]
  refine or_congr_right ⟨fun ⟨j,hj,hp⟩ => ?_,fun ⟨j,hj,hp⟩ => ?_⟩
  · have : j = i := by
      by_contra hne
      exact hz j hj hne ((h.adds X.2).2.1 j hj t z hp).2
    exact ⟨j,Finset.mem_singleton.mpr this,hp⟩
  · rw [Finset.mem_singleton] at hj
    exact ⟨j,hj ▸ hi,hp⟩

/-- The changed clocks have the launches of X and the finitely many added points. -/
theorem Change.more {V : Type} [MeasurableSpace V] {pts : Clock → V → Set (ℝ × Tag)}
    {c : Clock → V → Clock} (h : Change Q pts c) {x : V} (ha : Adds (pts X x) X (c X x)) :
    More X.1 (c X x).1 (pts X x) :=
  ⟨(h.inside X x).1,ha.2,(c X x).2⟩

/-- Every added point is in a box of the collection. -/
theorem points_inside {p : ℝ × Tag} (hp : p ∈ points Q read k r o X (u,J)) :
    ∃ i ∈ J, Inside (r i).band (o i) p.1 p.2.1 := by
  obtain ⟨hs,⟨i,hi,h⟩,-⟩ := hp
  exact ⟨i,hi,added_inside (hs.1 i) h⟩

/-- A return reads only the launches of its time interval in its window. -/
theorem return_agree {v t h w g : ℝ} {i : ℤ} {X Y : AxisZ}
    (he : ∀ y ∈ Icc t (t+h), ∀ z : Tag, z.1 ∈ siteWindow (i:ℝ) w → (Launch X y z ↔ Launch Y y z))
    (hx : Return v t h w g i X) : Return v t h w g i Y := by
  obtain ⟨p,hp,h₁,h₂,hc,h₃⟩ := hx
  exact ⟨p,Interior.cyl_persist hp hc fun y hy z hz => he y hy z hz,h₁,h₂,hc,h₃⟩

end TetrominoDeposition.Shells.Lines
