module

public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Cell.FlatClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure S} {Q : Measure T} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {N : S → Counts} {M : T → Counts} {B : S → Bits} {D : T → Bits} {α : unitInterval}

variable {H : S → Heights} {G : T → Heights} {U : Flow ℕ}

/-- On any input space every solution agrees almost surely as an entire
trajectory with the same deterministic map of marked counts. -/
lemma trajectory_eq (hu : Reader U) (hn : MarkedClocks α P N B) (hh : FlatSolution P N B H) :
    H =ᵐ[P] fun ω => flat U (N ω) (B ω) := by
  filter_upwards [hh.2, (reader_solution hu hn).2] with ω hω h
  exact h.2.2 _ hω.2.1

def attach (U : Flow ℕ) (x : Counts × Bits) := (x, flat U x.1 x.2)

lemma measurable_attach (hu : Reader U) : Measurable (attach U) := by
  exact measurable_id.prodMk (Measurable.of_eval fun i => Measurable.of_eval fun t =>
    (read_flat hu measurable_fst measurable_snd i t).1)

lemma flat_shift (hu : Reader U) {n : Counts} (hn : good n) (b : Bits) (d : ℤ) :
    flat U (shift d n) (b ∘ bitShift d) = shift d (flat U n b) := by
  funext i t
  have he := (hu.2 n hn b).1.2.2.1 d 0 0 t
  exact congrFun he i

lemma translated_trajectory (hu : Reader U) (hn : MarkedClocks α P N B)
    (hh : FlatSolution P N B H) (d : ℤ) :
    (attach U ∘ fun ω => translate d (N ω) (B ω)) =ᵐ[P]
      (fun ω => (translate d (N ω) (B ω), shift d (H ω))) := by
  filter_upwards [trajectory_eq hu hn hh, (depth_and_good (P := P) (N := N) hn.1).2]
    with ω he hw
  rw [he]
  exact Prod.ext rfl (flat_shift hu hw (B ω) d)

lemma joint_trajectory (hu : Reader U) (hn : MarkedClocks α P N B)
    (hm : MarkedClocks α Q M D) (hh : FlatSolution P N B H) (hg : FlatSolution Q M D G)
    (d : ℤ) :
    IdentDistrib (fun ω => (translate d (N ω) (B ω), shift d (H ω)))
      (fun ω => ((M ω,D ω), G ω)) P Q := by
  have hp := (input_law (shifted_inputs hn d) hm).comp (measurable_attach hu)
  have hl := IdentDistrib.of_ae_eq hp.aemeasurable_fst (translated_trajectory hu hn hh d)
  have he : (attach U ∘ fun ω => (M ω,D ω)) =ᵐ[Q] fun ω => ((M ω,D ω), G ω) :=
    (trajectory_eq hu hm hg).mono fun ω h => Prod.ext rfl h.symm
  exact hl.symm.trans (hp.trans (IdentDistrib.of_ae_eq hp.aemeasurable_snd he))

end TetrominoDeposition.Cell
