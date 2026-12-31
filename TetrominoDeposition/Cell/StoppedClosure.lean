/-
Le Chen. A stopped change of Bernoulli retention probabilities. For the fixed-fraction meeting
bound, Chapter 13. Finite trial representation.
-/
module

public import TetrominoDeposition.Cell.TrialPath
public import TetrominoDeposition.Cell.TrialSquare

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell.Retention

variable {δ : ℝ} {x : State} {L : List Rule} {l : List Trial}

def stopped (x : State) : ℝ := if 2 ≤ x.density then 1 else 0

lemma stopped_bound (x : State) : x.density * stopped x ≤ 4 * squared x := by
  unfold stopped squared
  split
  · rename_i h
    nlinarith [sq_nonneg (x.density-2)]
  · nlinarith [sq_nonneg (x.density-1)]

lemma stop_estimate (hd : 0 ≤ δ) (hd' : δ ≤ 1) (L : List Rule) :
    expect δ true L initial stopped ≤ 16 * δ^2 * expect δ false L initial cost := by
  rw [density_rule]
  have ht : expect δ false L initial (fun y => y.density * stopped y) ≤
      4 * expect δ false L initial squared := by
    unfold expect
    rw [← average_scale]
    exact average_mono hd hd' _ (fun _ _ => stopped_bound _)
  exact ht.trans (by linarith only [squared_estimate hd hd' L])

theorem stoppedTrials : StoppedTrials := by
  intro δ hd hd' L O A E C
  exact ⟨fun _ hl => trial_path hd hd' hl,density_rule δ L,density_mean δ L,
    squared_estimate hd hd' L,stop_estimate hd hd' L⟩

end TetrominoDeposition.Cell.Retention
