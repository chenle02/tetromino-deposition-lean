/-
Le Chen. Facts about the words between deterministic cuts. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.LateUpper.Words
public import TetrominoDeposition.Ring.FreshIntervals.Closure
public import TetrominoDeposition.Ring.ConditionalReturn.Interval
public import TetrominoDeposition.Ring.PoissonBounds
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

open Graphical Lift

attribute [local instance] Lift.wordSpace Lift.wordSingleton

namespace LateUpper

section Comp

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {f : α → β} {g : β → ℝ}

/-- A measure-preserving map keeps the fourth norm. -/
lemma lp_comp (hf : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) (p : ENNReal) :
    (MemLp (g ∘ f) p μ ↔ MemLp g p ν) ∧ lpNorm (g ∘ f) p μ = lpNorm g p ν := by
  refine ⟨?_, ?_⟩
  · have hg' : AEStronglyMeasurable g (Measure.map f μ) := by rw [hf.map_eq]; exact hg
    have e := memLp_map_measure_iff (p := p) hg' hf.measurable.aemeasurable
    rw [hf.map_eq] at e
    exact e.symm
  · rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_comp_measurePreserving hg hf]

end Comp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval}

/-- Every slice fits on a ring of at least three sites. -/
lemma slice_fits {L : ℕ} [NeZero L] (hL : 3 ≤ L) (n : Counts) (b : Cell.Bits) (s t : Time) :
    Fits (Returns.sliceWord L n b s t) :=
  Returns.window_fits hL n b s t

/-- The length of a slice is integrable: it is at most the number of rings up to t. -/
lemma length_integrable (hm : MarkedClocks α P N M) (L : ℕ) [NeZero L] (s t : Time) :
    Integrable (fun ω => ((Returns.sliceWord L (N ω) (M ω) s t).length : ℝ)) P := by
  have hN := hm.1
  have hsite : ∀ i : ZMod L, Integrable (fun ω => (N ω i.val t : ℝ)) P := by
    intro i
    have hmeas : Measurable (fun ω => N ω i.val t - N ω i.val 0) := by
      have h1 : Measurable (fun ω => N ω i.val t) :=
        (measurable_pi_apply t).comp ((measurable_pi_apply (i.val : ℤ)).comp hN.1)
      have h0 : Measurable (fun ω => N ω i.val 0) :=
        (measurable_pi_apply 0).comp ((measurable_pi_apply (i.val : ℤ)).comp hN.1)
      exact (measurable_of_countable (fun q : ℕ × ℕ => q.1 - q.2)).comp (h1.prodMk h0)
    have hlaw := hN.2.2.2.2 (i.val : ℤ) 0 t zero_le
    have hint := (poisson_memLp hmeas hlaw).integrable (by norm_num)
    refine hint.congr ?_
    filter_upwards [hN.2.1] with ω hω
    rw [(hω (i.val : ℤ)).1, Nat.sub_zero]
  have hsum : Integrable (fun ω => ∑ i : ZMod L, (N ω i.val t : ℝ)) P :=
    integrable_finsetSum _ fun i _ => hsite i
  refine hsum.mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · exact ((measurable_from_top (f := fun w : List (Letter L) => (w.length : ℝ))).comp
      (Returns.slice_meas L hm s t)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have hl : (Returns.sliceWord L (N ω) (M ω) s t).length ≤ total (sites L (N ω)) t := by
      unfold Returns.sliceWord
      rw [List.length_drop]
      have : (word L (N ω) (M ω) t).length = total (sites L (N ω)) t := by simp [word]
      omega
    calc ((Returns.sliceWord L (N ω) (M ω) s t).length : ℝ)
        ≤ (total (sites L (N ω)) t : ℝ) := by exact_mod_cast hl
      _ = ∑ i : ZMod L, (N ω i.val t : ℝ) := by simp [total, sites]

/-- The blocks between monotone cuts concatenate to the slice from the
first cut to the last, almost surely (5D). -/
lemma prefix_flatten (hm : MarkedClocks α P N M) (L : ℕ) [NeZero L] (cut : ℕ → Time)
    (hc : Monotone cut) (m : ℕ) :
    ∀ᵐ ω ∂P, (List.ofFn (fun j : Fin m =>
        Returns.sliceWord L (N ω) (M ω) (cut j) (cut (j + 1)))).flatten =
      Returns.sliceWord L (N ω) (M ω) (cut 0) (cut m) := by
  have h := ((freshIntervals α).2 Ω P N M hm L m (fun j : Fin (m + 1) => cut j)
    (fun a b hab => hc hab)).2.2.2.1
  simpa using h

end LateUpper

end TetrominoDeposition.Ring
