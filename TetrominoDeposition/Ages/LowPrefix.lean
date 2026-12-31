/-
Le Chen. High scores on the prefix before a low suffix. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.BoxTail
public import TetrominoDeposition.Ages.ReadScore

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

open Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {Y : Ω → ClockField} {a s : ℝ}

def prefixHigh (X : Diagram Ω) (a s u l B A d : ℝ) : Set Ω :=
  {ω | ∃ x : ℤ, A*B/4 + l/8 * |(x:ℝ)-d| < X.score a s u x ω - s*X.speed u}

lemma prefixHigh_reads (hs : X.Sees Y a s) (hk : X.KernelInput) (ha : 0 ≤ a) (ht : 0 ≤ s)
    (u l B A d : ℝ) : X.Reads Y (X.prefixHigh a s u l B A d) := by
  unfold prefixHigh
  refine reads_exists fun x => hs.score hk ha ht u x
    (fun b => A*B/4 + l/8 * |(x:ℝ)-d| < b - s*X.speed u) ?_
  exact fun _ _ h h' => h'.trans_le (sub_le_sub h le_rfl)

end TetrominoDeposition.Ages.Diagram
