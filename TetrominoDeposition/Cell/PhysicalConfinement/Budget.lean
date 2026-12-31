/-
Le Chen. Measurable covers for simultaneous path tests. Book, Chapter 16 (E:tt-strip).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.Mesh
public import TetrominoDeposition.Cell.ScoreMGF

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical PhysicalScaleRatio

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε δ : ℝ} {p q : Ω → Prop}

/-- An outer probability budget for the failure of a pointwise assertion. -/
def Budget (P : Measure Ω) (ε : ℝ) (p : Ω → Prop) : Prop :=
  P.real {ω | ¬ p ω} ≤ ε

lemma Budget.mono (h : Budget P ε p) (he : ε ≤ δ) (hp : ∀ ω, p ω → q ω) :
    Budget P δ q :=
  (measureReal_mono (show {ω | ¬ q ω} ⊆ {ω | ¬ p ω} from
    fun ω hn hx => hn (hp ω hx))).trans (le_trans h he)

lemma Budget.both (h : Budget P ε p) (k : Budget P δ q) :
    Budget P (ε+δ) (fun ω => p ω ∧ q ω) := by
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le {ω | ¬ p ω} {ω | ¬ q ω}).trans (add_le_add h k))
  exact fun ω hn => or_iff_not_imp_left.mpr fun hp hq => hn ⟨not_not.mp hp,hq⟩

lemma budget_range {g : ℕ → Ω → Prop} {m : ℕ} (h : ∀ i < m, Budget P ε (g i)) :
    Budget P ((m:ℝ)*ε) (fun ω => ∀ i < m, g i ω) := by
  let E := fun i => {ω | ¬ g i ω}
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le (Finset.range m) E).trans ?_)
  · intro ω hn
    change ¬ ∀ i < m, g i ω at hn
    push Not at hn
    obtain ⟨i,hi,hu⟩ := hn
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, hu⟩
  · calc
      _ ≤ ∑ _i ∈ Finset.range m, ε :=
        Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)
      _ = _ := by simp [nsmul_eq_mul]

omit [IsProbabilityMeasure P] in
lemma Budget.cover (h : Budget P ε p) :
    ∃ E : Set Ω, MeasurableSet E ∧ P.real E ≤ ε ∧ ∀ ω ∉ E, p ω := by
  let E := {ω | ¬ p ω}
  refine ⟨toMeasurable P E,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [measureReal_def,measure_toMeasurable]
    exact h
  exact fun ω hn => Classical.byContradiction fun hp => hn (subset_toMeasurable P E (show ω ∈ E from hp))

end TetrominoDeposition.Cell.PhysicalConfinement
