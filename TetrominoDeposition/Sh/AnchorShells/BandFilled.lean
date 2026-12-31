/-
Le Chen. Square IV.2. Moment for all deterministic boxes using the same fresh system. Book,
Chapter 20. The three independent axes are the original clocks, their replacement, and an
unused partner in the test. This uses the band law and independence calculation of
Exchange.OptionsBands.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.BandMoment
public import TetrominoDeposition.Sh.AnchorShells.Frequency
public import TetrominoDeposition.Sh.AnchorShells.Projection
public import TetrominoDeposition.Exchange.OptionsBands

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorShell

open Cell (Copies AxisZ)
open Shells Shells.Variables Exchange

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Graphical.Counts} {B : Ω → Cell.Bits}
  {r Z A : ℝ} {U : Readers}

/-- One failure, with the two spliced axes in the first pair. -/
def fillFailure (U : Readers) (r Z : ℝ) (lo hi : ℕ → ℝ) (F : ℕ → Set ℤ)
    (j : ℕ) : Set (Copies × AxisZ) :=
  {w | filled (lo j) (hi j) (F j) w ∉ good U r Z 1 j}

lemma fillFailure_measurable (h : MarkedClocks α P N B)
    (hm : ∀ I j, Measurable (U 1 I j)) (r Z : ℝ) (lo hi : ℕ → ℝ) (F : ℕ → Set ℤ)
    (j : ℕ) : MeasurableSet (fillFailure U r Z lo hi F j) :=
  (filled_law h _ _ _).measurable (tests_measurable hm r Z j).compl

/-- A single threshold works for every choice of boxes and every finite
set of indices. The use of a shared replacement system is essential here. -/
theorem filled_moment (h : MarkedClocks α P N B) (hr : 0 < r) (hA : 0 < A)
    (hm : ∀ I j, Measurable (U 1 I j)) :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    Exponential (μ.prod μ) U →
    ∃ Z₀ : ℝ, 1 ≤ Z₀ ∧ ∀ Z, Z₀ ≤ Z →
      ∀ (lo hi : ℕ → ℝ) (F : ℕ → Set ℤ) (R : Finset ℕ),
        (∫⁻ w, failureExp A R (fillFailure U r Z lo hi F) w ∂(μ.prod μ).prod μ) ≤
          ENNReal.ofReal (Real.exp R.card) := by
  intro Q μ he
  have : IsProbabilityMeasure Q := stored_probability h
  obtain ⟨C,c,hC,hc,ht⟩ := filled_tail h he
  obtain ⟨Z₀,hZ₀,hb⟩ := exponential_failures.{0} hC hc hr hA
  refine ⟨Z₀,hZ₀,?_⟩
  intro Z hZ lo hi F R
  have hv := hb Z hZ (Copies × AxisZ) ((μ.prod μ).prod μ)
    (fun I j w => value U 1 I j (filled (lo j) (hi j) (F j) w))
    (fun I j => (value_measurable hm I j).comp (filled_law h _ _ _).measurable)
    (filled_independent h hm lo hi F)
    (fun I j y hy => ht 1 le_rfl (value_measurable hm) _ _ _ I j y hy) R
  have eq (w : Copies × AxisZ) (j : ℕ) : w ∈ fillFailure U r Z lo hi F j ↔
      ∃ I, allowance r Z I j < value U 1 I j (filled (lo j) (hi j) (F j) w) := by
    simp only [fillFailure,good,test,Set.mem_ofPred_eq,not_forall,not_le]
  simp only [failureExp,eq]
  exact hv

end TetrominoDeposition.Sh.AnchorShell
