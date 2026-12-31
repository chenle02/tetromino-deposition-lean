/-
Le Chen. On one support event every window has a regular representative. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Common

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (RecordZ AxisZ Copies Tag)

/-- Equality of the restrictions on both launch colours at each
site of the window, throughout the whole shell. -/
def Matches (I : Band) (w : ℝ) (X Y : AxisZ) :=
  ∀ p : Tag, |(p.1:ℝ)| ≤ w → readHalf I X p = readHalf I Y p

lemma half_band (I : Band) (z : Copies) (i : Bool) :
    side i (readBand I z) = readHalf I (side i z) := by cases i <;> rfl

/-- The representative receives an ordinary slab estimate on the
whole line. Outside the tested window the two records may differ. -/
def Windows (S : Scales) (v : ℝ) (F : Shape) (ε C : ℝ) (m : ℕ)
    (I : Band) (V : ℝ) (X : AxisZ) : Prop :=
  RegularAxis X ∧ Clear I X ∧
    ∃ n : ℕ, (n:ℝ)+1 ≤ V ∧ ∀ k, ∃ Y, RegularAxis Y ∧ Clear I Y ∧
      Matches I (reach S I k) X Y ∧ Slab S v F ε C m I (precision n k) Y

theorem assigned_windows {Q S v F ε C m E} (hs : Scales.Physical S v)
    (he : Supplied Q S (v 0) F ε C m E) {D : ℝ} (hD : 1 ≤ D) {z : Copies}
    (hz : z ∈ support S.B E D) {j : ℕ} {ρ Z : ℝ}
    (hg : z ∈ good (reader S.B E) ρ Z D j) (I : Band) (L : List ℕ) (i : Bool) :
    Windows S (v 0) F ε C m I (allowance ρ Z I j) (side i (assign S.B D L z)) := by
  let n := ticket S.B E D I (readBand I z)
  have hp : readBand I z ∈ orbit S.B D I (trials S.B D I E n) := hz.2 I
  obtain ⟨M,hM⟩ := (orbit_read _ _ _ _ _).mp hp
  let w := assign S.B D M z
  let A := M.reverse ++ L
  have hA : assign S.B D A w = assign S.B D L z := by
    unfold w A
    rw [assign_append, undo]
  refine ⟨(hz.1 L i).1,(hz.1 L i).2 I,n,hg I,?_⟩
  intro k
  let s := signature I k A
  let R := representative I k s
  let Y := side i (assign S.B D R w)
  have hY : RegularAxis Y ∧ ∀ J, Clear J Y := by
    have := hz.1 (M ++ R) i
    rw [assign_append] at this
    exact this
  refine ⟨Y,hY.1,hY.2 I,?_,he.paths I n k Y hY.1 (hY.2 I) ?_⟩
  · intro p hp
    rw [← hA]
    exact (agreement hs hD I k A w i hp).symm
  · have hm := hM k s i
    rw [act_eq,half_band] at hm
    exact hm

end TetrominoDeposition.Shells.Variables
