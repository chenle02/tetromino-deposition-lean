/-
Le Chen. The least passing threshold and its off-support value. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Windows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (RecordZ)
open scoped Classical

def admits (p : ℕ → Prop) (n : ℕ) := p n ∨ ¬∃ k, p k

lemma admit_some (p : ℕ → Prop) : ∃ n, admits p n := by
  by_cases h : ∃ n, p n
  · exact ⟨_,Or.inl h.choose_spec⟩
  · exact ⟨0,Or.inr h⟩

def least (p : ℕ → Prop) : ℕ := Nat.find (admit_some p)

lemma least_spec {p : ℕ → Prop} (h : ∃ k, p k) : p (least p) :=
  (Nat.find_spec (admit_some p)).resolve_right (not_not.mpr h)

lemma least_le {p : ℕ → Prop} {k : ℕ} (h : p k) : least p ≤ k :=
  Nat.find_min' (admit_some p) (Or.inl h)

lemma least_meas {A : Type*} [MeasurableSpace A] {p : A → ℕ → Prop}
    (hp : ∀ n, MeasurableSet {x | p x n}) :
    Measurable (fun x => least (p x)) := by
  refine measurable_find (p := fun x => admits (p x)) (fun x => admit_some _) ?_
  intro n
  have hm : MeasurableSet {x | ∃ k, p x k} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion hp
  exact (hp n).union hm.compl

/-- Use one threshold for all radii. It tests all finite words, an
allowed strengthening of testing the exchanges through each radius. -/
def ticket (B : ℝ → ℝ) (E : Tests) (D : ℝ) (I : Band) (x : RecordZ × RecordZ) :=
  least fun n => x ∈ ready B D I E n

def reader (B : ℝ → ℝ) (E : Tests) : Readers := fun D I _ x =>
  (ticket B E D I x : ℝ) + 1

lemma reader_meas {Q S v F ε C m E} (he : Supplied Q S v F ε C m E)
    (D : ℝ) (I : Band) (j : ℕ) : Measurable (reader S.B E D I j) := by
  have hm : Measurable (ticket S.B E D I) := least_meas (p := fun x n =>
    x ∈ ready S.B D I E n) (fun n => ready_meas he D I n)
  exact (measurable_of_countable (fun n : ℕ => (n:ℝ) + 1)).comp hm

lemma reader_invariant (B : ℝ → ℝ) (E : Tests) (D : ℝ) (I : Band) (j l : ℕ)
    (z : Cell.Copies) :
    value (reader B E) D I j (Cell.exchangeAt (cylinder B D l) z) =
      value (reader B E) D I j z := by
  have e : (fun n => readBand I (Cell.exchangeAt (cylinder B D l) z) ∈ ready B D I E n) =
      (fun n => readBand I z ∈ ready B D I E n) :=
    funext fun n => propext (orbit_exchange _ _ _ _ _ _)
  unfold value reader ticket
  rw [e]

end TetrominoDeposition.Shells.Variables
