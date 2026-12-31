/-
Le Chen. Spatial translation and the deterministic statement at all cuts. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.AxisShift.Signed
public import TetrominoDeposition.Graphical.Space

@[expose] public section
noncomputable section

open Function
open scoped NNReal

namespace TetrominoDeposition.Shells.AxisShift

open Cell (Axis ClockField AxisZ moveForward storeField fieldOf)
open Graphical (regular ring Counts Time)

def spatial (d : ℤ) (x : Axis) : Axis :=
  (fun p => x.1 (p.1+d,p.2), fun p => x.2 (p.1+d,p.2))

lemma spatial_regular {x : Axis} (h : RegularAxis (sealedPair x)) (d : ℤ) :
    RegularAxis (sealedPair (spatial d x)) := by
  obtain ⟨n,m,b,c,hn,hm,rfl⟩ := present h
  refine ⟨Graphical.shift d n,Graphical.shift d m,
    fun p => b (p.1+d,p.2), fun p => c (p.1+d,p.2),
    Graphical.regular_shift hn d,Graphical.regular_shift hm d,rfl⟩

lemma spatial_launch (d : ℤ) (x : Axis) (t : ℝ) (i : ℤ) (e : Bool) :
    Launch (sealedPair (spatial d x)) t (i,e) ↔ Launch (sealedPair x) t (i+d,e) := by
  by_cases ht : 0 < t
  · simp only [Launch,ite_eq_left ht]
    rfl
  · simp only [Launch,ite_eq_right ht]
    rfl

lemma motion (a : ℝ) (d : ℤ) (x : Axis)
    (hr : RegularAxis (storeField x.1,storeField x.2)) :
    RegularAxis (storeField (Cell.recenter a d x).1,storeField (Cell.recenter a d x).2) ∧
    ∀ t i e, Launch (storeField (Cell.recenter a d x).1,storeField (Cell.recenter a d x).2)
      t (i,e) ↔ t ≠ 0 ∧ Launch (storeField x.1,storeField x.2) (t+a) (i+d,e) := by
  obtain ⟨hs,hl⟩ := signed (x := x) hr a
  refine ⟨spatial_regular hs d,fun t i e => ?_⟩
  exact (spatial_launch d (temporal a x) t i e).trans (hl t (i+d) e)

end TetrominoDeposition.Shells.AxisShift
