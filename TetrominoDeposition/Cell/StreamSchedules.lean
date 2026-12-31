module

public import TetrominoDeposition.Cell.QuietCut
public import TetrominoDeposition.Cell.StreamSteps
public import TetrominoDeposition.Cell.IndependentArray
public import TetrominoDeposition.Cell.Observe
public import Mathlib.Probability.Independence.Process.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

def channel (N : Ω → Counts) (B : Ω → Bits) (i : ℤ) (e : Bool) (ω : Ω) :=
  stream e (N ω) (B ω) i

omit [IsProbabilityMeasure P] in
lemma channel_meas (h : MarkedClocks α P N B) (i : ℤ) (e : Bool) :
    Measurable (channel N B i e) :=
  ((stream_measurable e).comp (h.1.1.prodMk h.2.1)).eval

lemma independent_steps (h : MarkedClocks α P N B) (i : ℤ)
    {t : ℕ → Time} (ht : Monotone t) :
    IndepFun (fun ω => increments t (channel N B i true ω))
      (fun ω => increments t (channel N B i false ω)) P := by
  have m (e : Bool) : Measurable (fun ω => increments t (channel N B i e ω)) :=
    Measurable.of_eval fun k => (channel_meas h i e).eval.sub (channel_meas h i e).eval
  exact separate_rows (m true) (m false) ((paired_steps h i).nat ht)
    (fun k => step_indep h i (ht (Nat.le_succ k)))

lemma channel_at (h : MarkedClocks α P N B) (i : ℤ) (e : Bool)
    {t : ℕ → Time} (h₀ : t 0 = 0) (ht : Monotone t)
    (s : Finset Time) (idx : s → ℕ) (he : ∀ u, t (idx u) = u.val) :
    (fun ω u => reconstruct (increments t (channel N B i e ω)) (idx u)) =ᵐ[P]
      (fun ω u => channel N B i e ω u.val) := by
  filter_upwards [regular_ae h.1] with ω hn
  have hc := (decomposition (N ω) hn (B ω) |>.2 e).1 i
  funext u
  unfold channel
  rw [reconstruct_eq h₀ ht hc.1 hc.2.1, he]

/-- Recover both finite observation lists from schedules using the
same increments. The process lemma only assumes coordinate measurability. -/
lemma channel_indep (h : MarkedClocks α P N B) (i : ℤ) :
    IndepFun (channel N B i true) (channel N B i false) P := by
  refine IndepFun.process_indepFun_process
    (X := fun t ω => channel N B i true ω t)
    (Y := fun t ω => channel N B i false ω t)
    (fun _ => (channel_meas h i true).eval) (fun _ => (channel_meas h i false).eval) ?_
  intro s u
  obtain ⟨t,h₀,ht,hr⟩ := schedule (s ∪ u)
  choose a ha using fun j : s => hr ⟨j,Finset.mem_union_left _ j.property⟩
  choose b hb using fun j : u => hr ⟨j,Finset.mem_union_right _ j.property⟩
  have m (v : Finset Time) (l : v → ℕ) :
      Measurable (fun x : ℕ → ℕ => fun j => reconstruct x (l j)) := by
    unfold reconstruct
    fun_prop
  exact ((independent_steps h i ht).comp (m s a) (m u b)).congr
    (channel_at h i true h₀ ht s a ha) (channel_at h i false h₀ ht u b hb)

end TetrominoDeposition.Cell
