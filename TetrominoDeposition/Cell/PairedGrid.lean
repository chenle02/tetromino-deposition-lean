module

public import TetrominoDeposition.Cell.Colour
public import TetrominoDeposition.Cell.SplitClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

def pairPath (N : Ω → Counts) (B : Ω → Bits) (i : ℤ) (t : Time) (ω : Ω) :=
  splitAt (N ω) (B ω) i t

omit [IsProbabilityMeasure P] in
lemma pairPath_meas (h : MarkedClocks α P N B) (i : ℤ) (t : Time) :
    Measurable (pairPath N B i t) := by
  have m (e : Bool) : Measurable (fun ω => stream e (N ω) (B ω) i t) :=
    ((stream_measurable e).comp (h.1.1.prodMk h.2.1)).eval.eval
  exact (m true).prodMk (m false)

/-- Include a zero observation to allow grids starting at a positive time. -/
lemma paired_grid (h : MarkedClocks α P N B) (i : ℤ) {m : ℕ} (t : Fin (m+1) → Time)
    (ht : Monotone t) :
    let Z := fun (k : Fin m) ω => pairPath N B i (t k.succ) ω - pairPath N B i (t k.castSucc) ω
    iIndepFun Z P ∧ ∀ k, HasLaw (Z k) (pairLaw α (t k.succ - t k.castSucc)) P := by
  let u : Fin (m+1+1) → Time := Fin.cons 0 t
  have hu : Monotone u := by
    intro j k
    induction j using Fin.cases with
    | zero => exact fun _ => bot_le
    | succ j =>
      induction k using Fin.cases with
      | zero => exact fun hj => False.elim ((Fin.succ_pos j).not_ge hj)
      | succ k => simpa [u] using (show j ≤ k → t j ≤ t k from fun h => ht h)
  let D := fun (k : Fin (m+1)) ω => pairPath N B i (u k.succ) ω - pairPath N B i (u k.castSucc) ω
  let μ k := pairLaw α (u (Fin.succ k) - u k.castSucc)
  have hd : HasLaw (fun ω k => D k ω) (Measure.infinitePi μ) P := by
    rw [Measure.infinitePi_eq_pi]
    exact finiteSplit.2 α Ω P N B h i (m+1) u hu rfl
  have hl : ∀ k, HasLaw (D k) (μ k) P := fun k =>
    HasLaw.comp (show HasLaw (fun y => y k) (μ k) (Measure.infinitePi μ) from
      ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval μ k⟩) hd
  have hi := (iIndepFun_iff_hasLaw_Pi_infinitePi hl hd.aemeasurable).mpr hd
  have he : ∀ k : Fin m, D k.succ =
      fun ω => pairPath N B i (t k.succ) ω - pairPath N B i (t k.castSucc) ω := by
    intro k
    simp [D, u, Fin.castSucc_succ]
  constructor
  · simpa only [he] using hi.precomp (Fin.succ_injective m)
  · intro k
    simpa only [he, μ, u, Fin.castSucc_succ, Fin.cons_succ] using hl k.succ

end TetrominoDeposition.Cell
