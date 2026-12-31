/-
Le Chen. Admissible pairs of starts to the origin. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RecordPairRead

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {r : ℝ}

/-- Both starts pay at most C times D in loss. At least one attains
the central maximum, including the case of a tie. -/
def StartPair (X : Diagram Ω) (c C u r D w : ℝ) (x y : ℤ) (ω : Ω) : Prop :=
  c*w ≤ (y : ℝ)-x ∧ (y : ℝ)-x ≤ C*w ∧
  (∃ q, X.HasScore 0 r u x 0 ω q ∧ X.score 0 r u 0 ω - C*D ≤ q) ∧
  (∃ q, X.HasScore 0 r u y 0 ω q ∧ X.score 0 r u 0 ω - C*D ≤ q) ∧
  (X.HasScore 0 r u x 0 ω (X.score 0 r u 0 ω) ∨
    X.HasScore 0 r u y 0 ω (X.score 0 r u 0 ω))

def pairEvent (X : Diagram Ω) (c C u r D w : ℝ) : Set Ω :=
  {ω | ∃ x y, X.StartPair c C u r D w x y ω}

lemma startPair_reads (hk : X.KernelInput) (hr : 0 ≤ r) (c C u D w : ℝ) (x y : ℤ) :
    X.Reads (X.record r) {ω | X.StartPair c C u r D w x y ω} := by
  have hc (P : Prop) : X.Reads (X.record r) {_ω : Ω | P} :=
    ⟨{_a : ClockField | P},test_const P,Eventually.of_forall fun _ => Iff.rfl⟩
  have hl := record_loss_reads hk hr u (C*D)
  have hw := record_winner_reads hk hr u
  exact (hc (c*w ≤ (y : ℝ)-x)).inter ((hc ((y : ℝ)-x ≤ C*w)).inter
    ((hl x).inter ((hl y).inter ((hw x).union (hw y)))))

lemma pairEvent_reads (hk : X.KernelInput) (hr : 0 ≤ r) (c C u D w : ℝ) :
    X.Reads (X.record r) (X.pairEvent c C u r D w) := by
  unfold pairEvent
  exact reads_exists fun x => reads_exists fun y => startPair_reads hk hr c C u D w x y

end TetrominoDeposition.Ages.Diagram
