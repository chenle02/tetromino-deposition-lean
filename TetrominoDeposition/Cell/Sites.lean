module

public import TetrominoDeposition.Cell.Products
public import Mathlib.Probability.Process.FiniteDimensionalLaws

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure S} {Q : Measure T}
  {N : S → Counts} {M : T → Counts} {B : S → Bits} {D : T → Bits} {α : unitInterval}

lemma recover_schedule (hn : RateOne P N) (i : ℤ)
    {t : ℕ → Time} (h₀ : t 0 = 0) (ht : Monotone t)
    (s : Finset Time) (idx : s → ℕ) (he : ∀ u : s, t (idx u) = u) :
    (fun ω => s.restrict (N ω i)) =ᵐ[P]
      (fun ω u => reconstruct (increments t (N ω i)) (idx u)) := by
  filter_upwards [hn.2.1] with ω h
  funext u
  rw [reconstruct_eq h₀ ht (h i).1 (h i).2.1, he]
  rfl

lemma restricted_law (hn : RateOne P N) (hm : RateOne Q M) (i j : ℤ)
    (s : Finset Time) :
    P.map (fun ω => s.restrict (N ω i)) = Q.map (fun ω => s.restrict (M ω j)) := by
  obtain ⟨t,h₀,ht,hr⟩ := schedule s
  choose idx he using hr
  let f : (ℕ → ℕ) → s → ℕ := fun x u => reconstruct x (idx u)
  have hf : Measurable f := by
    refine Measurable.of_eval fun u => ?_
    unfold f reconstruct
    fun_prop
  rw [Measure.map_congr (recover_schedule hn i h₀ ht s idx he),
    Measure.map_congr (recover_schedule hm j h₀ ht s idx he)]
  exact ((increments_law hn hm i j ht).comp hf).map_eq

/-- The projective uniqueness argument compares the two spaces through
their common finite-dimensional marginals. -/
lemma site_law [IsProbabilityMeasure P] (hn : RateOne P N) (hm : RateOne Q M) (i j : ℤ) :
    P.map (fun ω => N ω i) = Q.map (fun ω => M ω j) := by
  have h : IsProjectiveLimit (P.map (fun ω => N ω i))
      (fun s : Finset Time => P.map (fun ω => s.restrict (N ω i))) :=
    isProjectiveLimit_map (X := fun t ω => N ω i t) hn.1.eval.aemeasurable
  apply h.unique
  intro s
  rw [Measure.map_map (Finset.measurable_restrict s) hm.1.eval]
  exact (restricted_law hn hm i j s).symm

end TetrominoDeposition.Cell
