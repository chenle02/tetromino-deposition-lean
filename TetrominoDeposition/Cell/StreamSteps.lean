module

public import TetrominoDeposition.Cell.PairedGrid

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

lemma paired_steps (h : MarkedClocks α P N B) (i : ℤ) :
    HasIndepIncrements (pairPath N B i) P :=
  fun _ t ht => (paired_grid h i t ht).1

lemma pair_law (h : MarkedClocks α P N B) (i : ℤ) {s t : Time} (hst : s ≤ t) :
    HasLaw (fun ω => pairPath N B i t ω - pairPath N B i s ω) (pairLaw α (t-s)) P := by
  let u : Fin (1+1) → Time := fun j => if j = 0 then s else t
  have hu : Monotone u := by
    intro a b hab
    unfold u
    split <;> split <;> first | exact le_rfl | exact hst | simp_all
  exact (paired_grid h i u hu).2 0

lemma pick_law (α : unitInterval) (r : Time) (e : Bool) :
    HasLaw (pick e) (poissonMeasure (intensity α e * r)) (pairLaw α r) := by
  cases e
  · exact ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  · exact ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩

lemma stream_steps (h : MarkedClocks α P N B) (i : ℤ) (e : Bool) :
    HasIndepIncrements (fun t ω => stream e (N ω) (B ω) i t) P := by
  intro m t ht
  have hs := (paired_steps h i m t ht).comp (fun _ => pick e)
    (fun _ => measurable_of_countable _)
  cases e <;> exact hs

lemma stream_law (h : MarkedClocks α P N B) (i : ℤ) (e : Bool) {s t : Time} (hst : s ≤ t) :
    HasLaw (fun ω => stream e (N ω) (B ω) i t - stream e (N ω) (B ω) i s)
      (poissonMeasure (intensity α e * (t-s))) P := by
  have hl := (pick_law α (t-s) e).comp (pair_law h i hst)
  cases e <;> exact hl

lemma step_indep (h : MarkedClocks α P N B) (i : ℤ) {s t : Time} (hst : s ≤ t) :
    IndepFun (fun ω => stream true (N ω) (B ω) i t - stream true (N ω) (B ω) i s)
      (fun ω => stream false (N ω) (B ω) i t - stream false (N ω) (B ω) i s) P := by
  have hE := stream_law h i true hst
  have hS := stream_law h i false hst
  apply (indepFun_iff_map_prod_eq_prod_map_map hE.aemeasurable hS.aemeasurable).mpr
  rw [hE.map_eq, hS.map_eq]
  exact (pair_law h i hst).map_eq

end TetrominoDeposition.Cell
