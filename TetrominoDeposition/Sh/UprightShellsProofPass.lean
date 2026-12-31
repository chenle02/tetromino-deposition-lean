/-
Le Chen. T:sh-order, I10g, P:sh-bar-count IV.2. Book, Chapter 20. All windows of all
assignments on one full-measure set. Adapted from Shells.Variables, modules
RepresentativeSlab.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofPrices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

section RepresentativeSlab

open Cell (RecordZ AxisZ Copies Tag)

/-- The representative receives an ordinary slab estimate on the
whole line. Outside the tested window the two records may differ. -/
def Windows (S : Scales) (v : ℝ) (F : Shape) (ε C : ℝ) (m : ℕ)
    (I : Band) (V : ℝ) (X : AxisZ) : Prop :=
  RegularAxis X ∧ Clear I X ∧
    ∃ n : ℕ, (n:ℝ)+1 ≤ V ∧ ∀ k, ∃ Y, RegularAxis Y ∧ Clear I Y ∧
      Matches I (reach S I k) X Y ∧ Slab S v F ε C m I (precision n k) Y

/-- Every representative is one of the countably many assigned axes.
The last clause is required there only, so no measurability of path
validity on the coordinate sigma algebra is necessary. -/
def certified (S : Scales) (v : ℝ) (F : Shape) (ε C : ℝ) (m : ℕ) (E : Tests)
    (D : ℝ) : Set Copies :=
  {z | Sound S.B D z ∧ Pass S.B D E z ∧
    ∀ L i I n k, let Y := side i (assign S.B D L z)
                 readHalf I Y ∈ E I n k → Slab S v F ε C m I (precision n k) Y}

theorem assigned_windows {S v F ε C m E} (hs : Scales.Physical S v)
    {D : ℝ} (hD : 1 ≤ D) {z : Copies}
    (hz : z ∈ certified S (v 0) F ε C m E D) {j : ℕ} {ρ Z : ℝ}
    (hg : z ∈ good (reader S.B E) ρ Z D j) (I : Band) (L : List ℕ) (i : Bool) :
    Windows S (v 0) F ε C m I (allowance ρ Z I j) (side i (assign S.B D L z)) := by
  let n := ticket S.B E D I (readBand I z)
  have hp : readBand I z ∈ orbit S.B D I (trials S.B D I E n) := hz.2.1 I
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
  have ht := hz.2.2 (M ++ R) i I n k
  rw [assign_append] at ht
  refine ⟨Y,hY.1,hY.2 I,?_,ht ?_⟩
  · intro p hp
    rw [← hA]
    exact (agreement hs hD I k A w i hp).symm
  · have hm := hM k s i
    rw [act_eq,half_band] at hm
    exact hm

end RepresentativeSlab

end TetrominoDeposition.Shells.Variables.BarSwap
