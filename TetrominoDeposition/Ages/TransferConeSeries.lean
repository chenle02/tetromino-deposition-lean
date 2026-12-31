/-
Le Chen. Summing the decreasing tails on a grid of positive thresholds. Book, Chapter 14.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

variable {z t : ℝ}

lemma transfer_cone_count (hz : 0 < z) (ht : 0 < t) {v : ℝ} (hv : 0 ≤ v)
    (I : Finset ℕ) :
    (∑ j ∈ I, if z + (j:ℝ)*t < v then (1:ℝ) else 0) ≤ (1/z + 1/t)*v := by
  rw [Finset.sum_boole]
  let S := I.filter (fun j : ℕ => z + (j:ℝ)*t < v)
  change (S.card:ℝ) ≤ _
  by_cases hn : S.Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero]
    positivity
  let k := S.max' hn
  have hk : z + (k:ℝ)*t < v := (Finset.mem_filter.mp (S.max'_mem hn)).2
  have hs : S ⊆ Finset.range (k+1) :=
    fun _ h => Finset.mem_range.mpr (Nat.lt_succ_of_le (S.le_max' _ h))
  have hcard : (S.card:ℝ) ≤ (k:ℝ)+1 := by
    have h := Finset.card_le_card hs
    rw [Finset.card_range] at h
    exact_mod_cast h
  have h₀ : 1 ≤ v/z := (le_div_iff₀ hz).mpr
    (by linarith only [hk, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ht.le])
  have h₁ : (k:ℝ) ≤ v/t := (le_div_iff₀ ht).mpr (by linarith only [hz, hk])
  exact (hcard.trans (add_le_add h₁ h₀)).trans_eq (by ring)

/-- Count thresholds pointwise before integrating. The score need only be
measurable up to a null set. -/
lemma transfer_cone_series {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hi : Integrable f P) (hf : ∀ᵐ ω ∂P, 0 ≤ f ω)
    (hz : 0 < z) (ht : 0 < t) :
    Summable (fun j : ℕ => P.real {ω | z + j*t < f ω}) ∧
      (∑' j : ℕ, P.real {ω | z + j*t < f ω}) ≤ (1/z + 1/t) * ∫ ω, f ω ∂P := by
  let E (j : ℕ) := {ω | z + j*t < f ω}
  let U (j : ℕ) := (E j).indicator (fun _ => (1:ℝ))
  have hm (j : ℕ) : NullMeasurableSet (E j) P :=
    hi.aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
  have hu (j : ℕ) : Integrable (U j) P := (integrable_const _).indicator₀ (hm j)
  have he (j : ℕ) : (∫ ω, U j ω ∂P) = P.real (E j) := by
    unfold U
    rw [integral_indicator₀ (hm j), setIntegral_const, smul_eq_mul, mul_one]
  have hsum (I : Finset ℕ) : (∑ j ∈ I, P.real (E j)) ≤ (1/z + 1/t) * ∫ ω, f ω ∂P := by
    simp_rw [← he]
    rw [← integral_finsetSum I (fun j _ => hu j), ← integral_const_mul]
    apply integral_mono_ae (integrable_finsetSum I (fun j _ => hu j)) (hi.const_mul _)
    filter_upwards [hf] with ω hω
    simpa only [U, E, indicator_apply, mem_ofPred_eq] using transfer_cone_count hz ht hω I
  have hs := summable_of_sum_le (fun _ => measureReal_nonneg) hsum
  exact ⟨hs, hs.tsum_le_of_sum_le hsum⟩

end TetrominoDeposition.Ages.Diagram
