/-
Le Chen. Joint independence on a deterministic time partition. Book L:rc-late, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FreshIntervals.Blocks
public import TetrominoDeposition.Ring.FreshIntervals.Mixture

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring.Intervals

open Graphical Lift Returns

attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- The count path is independent of the complete stream of ranked
marks. The count increments, including any zero increments, are
independent. Together these facts give independence of all slices. -/
lemma joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval}
    (L : ℕ) [NeZero L] (hm : MarkedClocks α P N M)
    {k : ℕ} {t : Fin (k+1) → Time} (ht : Monotone t) :
    iIndepFun (fun (i : Fin k) ω => sliceWord L (N ω) (M ω) (t i.castSucc) (t i.succ)) P := by
  let K := total ∘ (sites L ∘ N)
  let Z := fun ω => colourRanks L (N ω) (M ω)
  obtain ⟨mk,hz,hi⟩ := colourRanks_law L hm
  let index (g : Time → ℕ) (i : Fin (k+1)) := g (t i)
  have mi : Measurable index := Measurable.of_eval fun i => measurable_pi_apply (t i)
  let f (i : Fin k) (d : Fin (k+1) → ℕ) := readBlock (L:=L) (d i.castSucc) (sizeAt i d)
  have hind : iIndepFun (fun i : Fin k => sizeAt i ∘ (index ∘ K)) P :=
    total_steps L hm.1 k t ht
  have h : ∀ᵐ ω ∂P, iIndepFun (fun i => f i (index (K ω)) ∘ Z) P := by
    filter_upwards [regular_ae hm.1] with ω hn
    exact fixed_blocks hz (d := index (K ω)) fun _ _ he => total_mono L hn (ht he)
  have hj := mixture (mi.comp mk) hz.1 (hi.comp mi measurable_id) sizeAt hind f
    (fun i d => readBlock_meas L _ _) h (fun a => readBlock 0 a ∘ Z)
    (fun i d => block_law hz _ _)
  exact hj.congr fun i => Eventually.of_forall fun ω =>
    block_slice L (N ω) (M ω) (t i.castSucc) (t i.succ)

end TetrominoDeposition.Ring.Intervals
