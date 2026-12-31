/-
Le Chen. Positive association of the shortfall tests and the distant-visit test. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLow.Tests
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Shortfall

open Graphical Confined Box Lift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval}
    {s : Time} {k : ℕ} {v b D d W h p : ℝ}

lemma decreasing (s t : Time) (W d h : ℝ) (P : Measure Ω) (α : unitInterval)
    (X : Ω → Cell.ClockField) : Cell.MonotoneByInsertion P α X false (low s t W d h) := by
  intro pt _
  exact Eventually.of_forall fun u => Eventually.of_forall fun ω =>
    by simpa using low_insert s t W d h pt u.toNNReal (X ω)

def family (s : Time) (k : ℕ) (v b D d W h : ℝ) : Option (Fin k) → Set Cell.ClockField
  | none => low 0 s (D*b^2) (d*b^2) (v*(s:ℝ)-(1/8)*d*b)
  | some i => low (cut s k i.val) (cut s k (i.val+1)) W 0 h

/-- Use a single finite list of decreasing events. None denotes the
distant-visit test. The other indices are the k equal time pieces. -/
lemma joint (hm : MarkedClocks α P N M) (hp : 0 < p)
    (hf : (1/2:ℝ) ≤ P.real {ω | ¬ Escape.far 0 s v b 0 D d (N ω) (M ω)})
    (hc : ∀ i < k, p ≤ P.real {ω | blocked (cut s k i) (cut s k (i+1)) W h (N ω) (M ω)}) :
    (1/2:ℝ) * p^k ≤ P.real {ω | ¬ Escape.far 0 s v b 0 D d (N ω) (M ω) ∧
      ∀ i < k, blocked (cut s k i) (cut s k (i+1)) W h (N ω) (M ω)} := by
  let X := fun ω => Cell.fieldOf (N ω) (M ω)
  let E := family s k v b D d W h
  have he : ∀ i, MeasurableSet (E i) := by
    intro i
    cases i <;> apply low_meas
  have hd : ∀ i, Cell.MonotoneByInsertion P α X false (E i) := by
    intro i
    cases i <;> apply decreasing
  have he₀ : {ω | X ω ∈ E none} =ᵐ[P] {ω | ¬ Escape.far 0 s v b 0 D d (N ω) (M ω)} := by
    filter_upwards [regular_ae hm.1] with ω hn
    exact low_near hn v b D d
  have he₁ (i : Fin k) : {ω | X ω ∈ E (some i)} =ᵐ[P]
      {ω | blocked (cut s k i.val) (cut s k (i.val+1)) W h (N ω) (M ω)} := by
    filter_upwards [regular_ae hm.1] with ω hn
    exact low_blocked hn (cut_mono s k (Nat.le_succ i.val)) W h
  have assoc := (Cell.association α Ω P N M hm).2 (Option (Fin k)) false E he hd
  change (∏ i, P.real {ω | X ω ∈ E i}) ≤ P.real {ω | ∀ i, X ω ∈ E i} at assoc
  refine le_trans (b := (∏ i, P.real {ω | X ω ∈ E i})) ?_ (assoc.trans ?_)
  · rw [Fintype.prod_option,measureReal_congr he₀]
    apply mul_le_mul hf _ (pow_nonneg hp.le k) ENNReal.toReal_nonneg
    have prod : (∏ _i : Fin k, p) = p^k := by simp
    rw [← prod]
    refine Finset.prod_le_prod₀ (fun _ _ => hp.le) fun i _ => ?_
    rw [measureReal_congr (he₁ i)]
    exact hc i.val i.isLt
  · apply ENNReal.toReal_mono (measure_ne_top P _)
    apply measure_mono_ae
    filter_upwards [regular_ae hm.1] with ω hn
    intro all
    exact ⟨(low_near hn v b D d).mp (all none),fun i hi =>
      (low_blocked hn (cut_mono s k (Nat.le_succ i)) W h).mp (all (some ⟨i,hi⟩))⟩

end TetrominoDeposition.Ring.Shortfall
