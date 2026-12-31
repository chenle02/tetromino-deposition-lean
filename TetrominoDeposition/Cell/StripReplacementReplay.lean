/-
Le Chen. Replay in both directions for films with the same exterior. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripReplacementSafe
public import TetrominoDeposition.Cell.StripReplacementRamp
public import TetrominoDeposition.Cell.AvoidExterior

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripReplacement

variable {T a l : Time} {ν u r : ℝ} {W K j i : ℕ} {f g : Film}

lemma replay (hf : readyFilm f) (hg : readyFilm g) (hi : i < j)
    (hj : (j:Time)*l = T) (ha : (i:Time)*l = a) (hr : r < (K:ℝ)*W)
    (hb : bounded T a l u ν r j i f)
    (he : sameExterior T (outside T a l ν W K) (record f) (record g)) :
    recordScore T u (frames f,marks (flags f)) ≤
      recordScore T u (frames g,marks (flags g)) := by
  have hw := stays hf hi hj ha hr hb
  have hg' := avoiding_value (exterior_avoid he le_rfl hw)
  exact (avoid_path_spec (X := record f) T u hf.1 hf.2).2.symm.trans_le
    (avoid_pay_le (b := flags g) hg.1 hg.2 hg' u)

lemma unchanged (hf : readyFilm f) (hg : readyFilm g) (hi : i < j)
    (hj : (j:Time)*l = T) (ha : (i:Time)*l = a) (hr : r < (K:ℝ)*W)
    (hb : bounded T a l u ν r j i f) (hc : bounded T a l u ν r j i g)
    (he : sameExterior T (outside T a l ν W K) (record f) (record g))
    (b : Bool) (m z q : ℝ) : reader T u b m z q f = reader T u b m z q g := by
  have he' : sameExterior T (outside T a l ν W K) (record g) (record f) :=
    fun x t ht ho e => (he x t ht ho e).symm
  have h := le_antisymm (replay hf hg hi hj ha hr hb he) (replay hg hf hi hj ha hr hc he')
  rw [reader,reader,rampReader_eq _ _ _ _ _ _ _ hf.1 hf.2,
    rampReader_eq _ _ _ _ _ _ _ hg.1 hg.2]
  exact congrArg (rampTail b m z q) h

end StripReplacement

end TetrominoDeposition.Cell
