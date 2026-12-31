/- Le Chen. T:sh-order (U2). -/
module

public import TetrominoDeposition.Sh.Envelope
public import TetrominoDeposition.Sh.Physical
public import TetrominoDeposition.Sh.Bar

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell

variable {n : Counts} {b : Bits} {s r t : Time} {w : Set Time}
  {x y z q : ℤ} {cs : List ℤ} {ρ u v : ℝ}

namespace Square

lemma start (u : ℝ) :
    env (-(2 * max (-u) 0)) (fun x => u * x) = fun x : ℤ => 2 * u * x := by
  funext x
  simp only [env, Int.cast_sub, Int.cast_one, mul_sub, mul_one, max_def]
  split_ifs <;> linarith

lemma tilted (hn : good n) (t : Time) (u : ℝ) (i : ℤ) :
    2 * max (xi 1 n t u (i-1)) (xi 1 n t u i) =
      flow realStep n M 0 (fun x => 2*u*x) t i + 2 * max (-u) 0 := by
  have eq := envelope hn (-(2 * max (-u) 0)) (fun x => u * x) 0 t i
  rw [start] at eq
  rw [eq]
  simp [env,xi]

end Square

theorem squareConversion : SquareConversion := by
  intro n hn
  constructor
  · intro s h t _ i
    have ez : Square.env 0 h = fun j => 2 * max (h (j-1)) (h j) := by
      funext x; simp [Square.env]
    have e := Square.envelope hn 0 h s t i
    rw [ez] at e
    simpa [Square.env] using e
  intro t u i
  refine ⟨Square.tilted hn t u i,?_⟩
  rw [← affine_height hn, ← incoming hn, ← incoming hn]
  change flow realStep n Square.M 0 (fun x => 2*u*x) t i - 2*u*i =
    2 * (max (xi 1 n t u (i-1) - u*((i-1:ℤ):ℝ) - u)
      (xi 1 n t u i - u*i) - max (-u) 0)
  have hl : xi 1 n t u (i-1) - u*((i-1:ℤ):ℝ) - u = xi 1 n t u (i-1) - u*i := by
    push_cast
    ring
  rw [hl, max_sub_sub_right]
  linarith [Square.tilted hn t u i]

theorem flatColumns : FlatColumns := by
  intro n hn t i
  rw [flat_real hn,flat_real hn]
  constructor
  · simpa [Square.M,Square.sq] using (Square.tilted hn t 0 i).symm
  · simpa [xi] using (barConversion.2 n hn).1 0 (fun _ => 0) t bot_le i

end TetrominoDeposition.Sh
