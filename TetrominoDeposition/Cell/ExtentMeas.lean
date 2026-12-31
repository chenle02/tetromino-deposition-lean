/-
Le Chen. Book, Chapters 4 and 16. Uses the companion's graphical search and clock APIs.
-/
module

public import TetrominoDeposition.Cell.DepthTarget
public import TetrominoDeposition.Graphical.Selection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Use a countable test of failure, with the same value zero on
unbounded inputs as in the definition of extent. -/
lemma measurable_extent : Measurable extent := by
  classical
  let p := fun (e : ℕ → Prop) (k : ℕ) => ¬e (k+1) ∨ ¬∃ l, ¬e (l+1)
  have hp (e : ℕ → Prop) : ∃ k, p e k := by
    by_cases h : ∃ k, ¬e (k+1)
    · exact ⟨h.choose,.inl h.choose_spec⟩
    · exact ⟨0,.inr h⟩
  have eq : extent = fun e => Nat.find (hp e) := by
    funext e
    rw [extent]
    split
    · next h =>
      have h' := (Nat.find_spec (hp e)).resolve_right (not_not.mpr h)
      exact le_antisymm (Nat.find_min' h h')
        (Nat.find_min' (hp e) (.inl (Nat.find_spec h)))
    · next h =>
      exact le_antisymm (Nat.zero_le _) (Nat.find_min' (hp e) (.inr h))
  rw [eq]
  have hm (k : ℕ) : MeasurableSet {e : ℕ → Prop | ¬e (k+1)} := by
    simpa only [preimage_singleton_true, ← Set.compl_ofPred] using
      ((measurable_pi_apply (k+1) : Measurable (fun e : ℕ → Prop => e (k+1)))
        (measurableSet_singleton True)).compl
  exact measurable_find hp fun k => (hm k).union (test_exists hm).compl

lemma extent_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {e : Ω → ℕ → Prop}
    (h : ∀ k, NullMeasurableSet {ω | e ω k} P) :
    AEMeasurable (fun ω => extent (e ω)) P := by
  refine measurable_extent.comp_aemeasurable (aemeasurable_pi_iff.mpr fun k => ?_)
  apply aemeasurable_to_prop
  simpa only [preimage_singleton_true] using h k

end TetrominoDeposition.Cell
