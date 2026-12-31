/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.ChangeDetectionTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y : Pair} {Z : Board} {h f : Profile ℝ} {y i j k : ℤ} {u a : ℝ}
  {P A B Q C D : List Letter} {z w : Letter} {p : ℤ → Bool}

def distant (z w : Letter) : Prop := z.1+2 < w.1 ∨ w.1+2 < z.1

lemma distant.symm (g : distant z w) : distant w z := Or.symm g

lemma row_away (h : Profile ℝ) (w : Letter) (hi : i ≠ w.1) :
    readRow w h i = h i := by
  simp [readRow,hi]

lemma row_local (z : Letter) (h f : Profile ℝ)
    (g : ∀ j, z.1-1 ≤ j → j ≤ z.1+1 → h j = f j) :
    readRow z h z.1 = readRow z f z.1 := by
  simp only [readRow,ite_true,g z.1 (by omega) (by omega),
    g (z.1-1) le_rfl (by omega),g (z.1+1) (by omega) le_rfl]

lemma distant.read (g : distant z w) (h : Profile ℝ) :
    readRow z (readRow w h) = readRow w (readRow z h) := by
  unfold distant at g
  funext j
  by_cases hj : j = z.1
  · subst j
    rw [row_away _ w (by omega : z.1 ≠ w.1)]
    exact row_local _ _ _ fun _ _ _ => row_away _ _ (by omega)
  by_cases hk : j = w.1
  · subst j
    rw [row_away _ z hj]
    exact (row_local _ _ _ fun _ _ _ => row_away _ _ (by omega)).symm
  rw [row_away _ z hj,row_away _ w hk,row_away _ w hk,row_away _ z hj]

lemma offer_away (Z : Board) (w : Letter) (hi : i < w.1-1 ∨ w.1+1 < i) :
    spread Z w.1 w.2 i = Z i := by
  simp [spread,show i ≠ w.1 by omega,show i ≠ w.1-1 by omega,show i ≠ w.1+1 by omega]

lemma offer_local (z : Letter) (Z W : Board) (j : ℤ)
    (hi : Z z.1 = W z.1) (hj : Z j = W j) :
    spread Z z.1 z.2 j = spread W z.1 z.2 j := by
  simp only [spread,hi,hj]

lemma distant.offer (g : distant z w) (Z : Board) :
    spread (spread Z z.1 z.2) w.1 w.2 = spread (spread Z w.1 w.2) z.1 z.2 := by
  unfold distant at g
  funext j
  by_cases hj : j < w.1-1 ∨ w.1+1 < j
  · rw [offer_away _ w hj]
    exact (offer_local z _ Z j (offer_away _ w (by omega)) (offer_away _ w hj)).symm
  have hi : j < z.1-1 ∨ z.1+1 < j := by omega
  rw [offer_away _ z hi]
  exact offer_local w _ Z j (offer_away _ z (by omega)) (offer_away _ z hi)

lemma distant.pair (g : distant z w) (Y : Pair) :
    act (act Y z.1 z.2) w.1 w.2 = act (act Y w.1 w.2) z.1 z.2 := by
  simp only [act,g.offer]

end Competition

end TetrominoDeposition.Cell
