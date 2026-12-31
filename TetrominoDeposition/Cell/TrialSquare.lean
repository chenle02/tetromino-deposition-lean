/-
Le Chen. A stopped change of Bernoulli retention probabilities. For the fixed-fraction meeting
bound, Chapter 13. Finite trial representation.
-/
module

public import TetrominoDeposition.Cell.TrialChange

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell.Retention

variable {δ : ℝ} {x : State} {L : List Rule} {l : List Trial}

def squared (x : State) := (x.density - 1)^2

def cost (x : State) := (x.eligible:ℝ)

/-- The density square gains δ² times the old density squared at
an active trial. The old density is less than two there. -/
lemma square_step (δ : ℝ) (e : Rule) (hx : 0 ≤ x.density) :
    let a := advance δ e x true
    let b := advance δ e x false
    squared a + squared b ≤ 2 * squared x + 4*δ^2 * (cost a + cost b - 2 * cost x) := by
  by_cases he : e x.past = true
  · by_cases hh : x.density < 2
    · have hm : (x.density)^2 ≤ 4 := by nlinarith
      have hb := mul_le_mul_of_nonneg_right hm (sq_nonneg δ)
      simp [advance,active,he,hh,cost,squared]
      linarith
    · simp [advance,active,he,hh,cost,squared]
      nlinarith [sq_nonneg δ]
  · simp [advance,active,he,cost,squared]
    linarith

lemma square_run (hd : 0 ≤ δ) (hd' : δ ≤ 1) (L : List Rule)
    (hx : 0 ≤ x.density ∧ x.density ≤ 4) :
    expect δ false L x squared ≤ squared x + 4*δ^2 * (expect δ false L x cost - cost x) := by
  induction L generalizing x with
  | nil => simp [expect,run,average]
  | cons e L ih =>
    have ha := ih (advance_bound hd hd' hx e true)
    have hb := ih (advance_bound hd hd' hx e false)
    have hm := square_step δ e hx.1
    rw [expect_ordinary,expect_ordinary]
    linarith only [ha,hb,hm]

lemma squared_estimate (hd : 0 ≤ δ) (hd' : δ ≤ 1) (L : List Rule) :
    expect δ false L initial squared ≤ 4*δ^2 * expect δ false L initial cost := by
  have he := square_run hd hd' L (x:=initial) (by norm_num [initial])
  simpa [squared,cost,initial] using he

end TetrominoDeposition.Cell.Retention
