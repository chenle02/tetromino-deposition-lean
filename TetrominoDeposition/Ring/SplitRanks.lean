/-
Le Chen. Ordered colours and jar marks on the ring. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SplitJoin
public import TetrominoDeposition.Ring.RankedArray
public import TetrominoDeposition.Ring.Uniform
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Ring

open Graphical

private lemma site_ranks_meas (M : ℕ) [NeZero M] :
    Measurable (fun n : Counts => fun k => ((anchor (sites M n) k).val : ℤ)) := by
  have mv : Measurable (fun i : ZMod M => (i.val : ℤ)) := measurable_of_countable _
  exact Measurable.of_eval fun _ => mv.comp ((anchor_meas M).comp (sites_meas M)).eval

lemma colourRanks_meas (M : ℕ) [NeZero M] :
    Measurable (fun p : Counts × Cell.Bits => colourRanks M p.1 p.2) := by
  have ma : Measurable (fun p : Counts × Cell.Bits => anchor (sites M p.1)) :=
    ((anchor_meas M).comp (sites_meas M)).comp measurable_fst
  have mb : Measurable (fun p : Counts × Cell.Bits =>
      readRow (fun k => ((anchor (sites M p.1) k).val : ℤ)) p.2) :=
    (readRow_meas (D := ℤ) (E := Bool)).comp
      (((site_ranks_meas M).comp measurable_fst).prodMk measurable_snd)
  exact Measurable.of_eval fun _ => ma.eval.prodMk mb.eval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Cell.Bits} {θ : unitInterval}

/-- The bit at each successive site arrival has the original Bernoulli
law independently of the entire base clock record. -/
lemma colourRanks_law (M : ℕ) [NeZero M] (h : MarkedClocks θ P N B) :
    let K := total ∘ (sites M ∘ N)
    let X := fun ω => colourRanks M (N ω) (B ω)
    Measurable K ∧
      IID P ((uniformOn (univ : Set (ZMod M))).prod (bernoulliMeasure true false θ)) X ∧
      IndepFun K X P := by
  have mk := (total_meas M).comp (sites_meas M)
  have ma := (anchor_meas M).comp (sites_meas M)
  obtain ⟨ha,ia⟩ := uniform_anchors M (Cell.cell_inputs h)
  obtain ⟨hb,ib⟩ := readRow_law h.1.1 (site_ranks_meas M) h.2.1
    h.2.2.2.1 h.2.2.2.2 h.2.2.1
  exact ⟨mk.comp h.1.1, split_join (mk.comp h.1.1) ha hb ia
    (ib.comp (mk.prodMk ma) measurable_id)⟩

variable {M : ℕ} [NeZero M] {μ : Measure Mark} [IsProbabilityMeasure μ] {U : Ω → JarRows M}

/-- Read a fresh mark from the source selected by the site and its bit.
All ranks, including any ignored proposals, remain independent of K. -/
lemma choices_law (h : SplitInputs θ μ P N B U) :
    let K := total ∘ (sites M ∘ N)
    let Y := fun ω => choices (N ω) (B ω) (U ω)
    Measurable K ∧ IID P (slotLaw M θ μ) Y ∧ IndepFun K Y P := by
  obtain ⟨mk,ha,ia⟩ := colourRanks_law M h.1
  have ma := colourRanks_meas M
  have mt : Measurable (fun p : Counts × Cell.Bits => total (sites M p.1)) :=
    ((total_meas M).comp (sites_meas M)).comp measurable_fst
  obtain ⟨hu,iu⟩ := readRow_law (h.1.1.1.prodMk h.1.2.1) ma h.2.1
    h.2.2.1 h.2.2.2.1 h.2.2.2.2
  exact ⟨mk, split_join mk ha hu ia (iu.comp (mt.prodMk ma) measurable_id)⟩

end TetrominoDeposition.Ring
