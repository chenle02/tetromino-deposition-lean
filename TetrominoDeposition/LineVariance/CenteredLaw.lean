/-
Le Chen. The centered word with actual site marks is IID and independent of the total
count. Book, Chapter 5.
-/
module

public import TetrominoDeposition.LineVariance.CenteredRanks
public import TetrominoDeposition.Ring.SplitJoin
public import TetrominoDeposition.Ring.RankedArray
public import TetrominoDeposition.Ring.Uniform

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring G2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
/-- Only the clocks need relabeling for the uniform anchor theorem.
The original array remains independent of the relabeled counts. -/
lemma G2.perm_inputs (σ : Equiv.Perm ℤ) (h : Inputs μ P N B) :
    Inputs μ P (fun ω => N ω ∘ σ) B := by
  have mc : Measurable (fun n : Counts => n ∘ σ) := Measurable.of_eval fun _ =>
    measurable_pi_apply _
  obtain ⟨⟨hm,hr,hx,hj,hl⟩,hb,hnb,hu,hv⟩ := h
  exact ⟨⟨mc.comp hm,hr.mono fun ω hw i => hw (σ i),hx.precomp σ.injective,
    fun i => hj (σ i),fun i => hl (σ i)⟩,hb,hnb.comp mc measurable_id,hu,hv⟩

theorem centeredLaw (h : Inputs μ P N B) (L : ℕ) [NeZero L] (t : Time) :
    CenteredLaw μ P N B L t := by
  obtain ⟨σ,hσ⟩ := perm_exists L
  have h' := perm_inputs σ h
  have ec : sites L ∘ (fun ω => N ω ∘ σ) = centeredClocks L ∘ N :=
    funext fun ω => perm_sites hσ (N ω)
  obtain ⟨ha,ia⟩ := uniform_anchors L h'
  rw [ec] at ha ia
  have mc : Measurable (centeredClocks L) :=
    Measurable.of_eval fun i => measurable_pi_apply (centerRep L i)
  have mk := (total_meas L).comp mc
  have ma := (anchor_meas L).comp mc
  have mr : Measurable (fun n : Counts => fun k => centerRep L (anchor (centeredClocks L n) k)) :=
    Measurable.of_eval fun _ => (measurable_of_countable (centerRep L)).comp ma.eval
  obtain ⟨hb,ib⟩ := readRow_law h.1.1 mr h.2.1 h.2.2.2.1 h.2.2.2.2 h.2.2.1
  obtain ⟨hz,iz⟩ := split_join (mk.comp h.1.1) ha hb ia (ib.comp (mk.prodMk ma) measurable_id)
  refine ⟨(mk.comp h.1.1).eval, ?_, hz, iz.comp (measurable_pi_apply t) measurable_id⟩
  simpa only [perm_sites hσ] using total_law L h'.1 t

end TetrominoDeposition.LineVariance
