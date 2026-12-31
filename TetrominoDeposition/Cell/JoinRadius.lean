/-
Le Chen. Finite-time bias for one cell on the line. Book, Chapters 4 and 14.
-/
module

public import TetrominoDeposition.Cell.Midpoint

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {M : Ω → Marks}
  {u U θ D : ℝ} {z : ℤ} {s t : Time}

def joinRadius (N : Ω → Counts) (M : Ω → Marks) (z : ℤ) (t : Time) :=
  inputRadius (initialWindow t) z ∘ afterRecord N M t

omit [IsProbabilityMeasure P] in
lemma joinRadius_meas (h : MarkedClocks α P N B) (z : ℤ) (t : Time) :
    Measurable (joinRadius N (marks ∘ B) z t) :=
  (inputRadius_meas _ _).comp (after_meas (cell_inputs h) _)

lemma joinRadius_mean (h : MarkedClocks α P N B) (z : ℤ) (t : Time) :
    let R := fun ω => (joinRadius N (marks ∘ B) z t ω:ℝ)
    Integrable R P ∧ (∫ ω, R ω ∂P) ≤ 96 * Real.exp 1 * t := by
  have hh := (split_records (cell_inputs h) t).2.comp
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      ((inputRadius_meas (initialWindow t) z).comp measurable_fst))
  obtain ⟨hi,he⟩ := radius_mean (cell_inputs h) (initialWindow t) z
  simp only [initialWindow,NNReal.coe_zero,sub_zero] at he
  exact ⟨hh.integrable_iff.mpr hi,hh.integral_eq.trans_le he⟩

def incomingField (N : Ω → Counts) (M : Ω → Marks) (u : ℝ) (t : Time) (ω : Ω) (i : ℤ) :=
  scoreFromZero N M .output u i t ω

lemma joinRadius_indep (h : MarkedClocks α P N B) (z : ℤ) (u : ℝ) (t : Time) :
    IndepFun (joinRadius N (marks ∘ B) z t) (incomingField N (marks ∘ B) u t) P := by
  have hi := profile_indep h u (t:ℝ)
  rw [Real.toNNReal_coe,show scoreProfile N B u (t:ℝ) = incomingField N (marks ∘ B) u t by
    funext ω i; simp only [scoreProfile,incomingField,Real.toNNReal_coe]] at hi
  exact hi.comp (inputRadius_meas _ _) measurable_id

end TetrominoDeposition.Cell
