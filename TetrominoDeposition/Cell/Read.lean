module

public import TetrominoDeposition.Cell.Recursion
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

lemma reader_exists : ∃ U, Reader U := by
  obtain ⟨U, V, hc, _, h⟩ := graphicalConstruction.{0}.2.2.2
  refine ⟨U, hc, ?_⟩
  intro n hn b
  obtain ⟨he, hf, _⟩ := h n hn (marks b)
  refine ⟨he, hf, ?_⟩
  intro f
  rw [recursion hn.1]
  obtain ⟨hs, hu⟩ := he.1 0 0
  constructor
  · intro sol
    exact funext fun i => funext fun t => congrFun (congrFun (hu _ sol) t) i
  · rintro rfl
    exact hs

def liftBits (p : Counts × Bits) : (Counts × Marks) × Profile ℕ :=
  ((p.1, marks p.2), 0)

lemma measurable_lift : Measurable liftBits :=
  (measurable_fst.prodMk (Measurable.of_eval fun j =>
    measurable_const.prodMk ((measurable_pi_apply j).comp measurable_snd))).prodMk measurable_const

def past (t : Time) (p : Counts × Bits) : Counts × Bits :=
  (fun i s => p.1 i (min s t), fun j => if j.2 < p.1 j.1 t then p.2 j else false)

lemma past_lift (n : Counts) (b : Bits) (t : Time) :
    (stopped n (marks b) t, (0 : Profile ℕ)) = liftBits (past t (n,b)) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext j
  by_cases h : j.2 < n j.1 t <;> simp [liftBits, past, marks, stopped, cell, h]

lemma past_measurable (t : Time) : Measurable (past t) := by
  refine (Measurable.of_eval fun i => Measurable.of_eval fun u =>
    ((measurable_pi_apply (min u t)).comp ((measurable_pi_apply i).comp measurable_fst))).prodMk
    (Measurable.of_eval fun j => ?_)
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst.eval.eval)
    measurable_snd.eval measurable_const

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
  {U : Flow ℕ}

lemma read_flat (hu : Reader U) (hn : Measurable N) (hb : Measurable B) (i : ℤ) (t : Time) :
    Measurable (fun ω => flat U (N ω) (B ω) i t) ∧
    UsesPast N B t (fun ω => flat U (N ω) (B ω) i t) := by
  obtain ⟨read, hm, he⟩ := hu.1 0 t i
  have hl := hm.comp measurable_lift
  have eq (ω : Ω) : flat U (N ω) (B ω) i t =
      (read ∘ liftBits) (past t (N ω,B ω)) := by
    rw [flat, he, past_lift]
    rfl
  refine ⟨?_, read ∘ liftBits, hl, eq⟩
  simp_rw [eq]
  exact hl.comp ((past_measurable t).comp (hn.prodMk hb))

end TetrominoDeposition.Cell
