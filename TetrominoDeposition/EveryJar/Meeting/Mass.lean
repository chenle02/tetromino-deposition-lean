/-
Le Chen. T:line-variance (c), L:jar-meeting. Book, Chapter 13. Expectations under the ordinary
law.
-/
module

public import TetrominoDeposition.EveryJar.Meeting.Readers
public import TetrominoDeposition.Cell.CombineLaws
public import TetrominoDeposition.Cell.MarkIndex
public import TetrominoDeposition.Cell.FreshSlot
public import TetrominoDeposition.Graphical.Space
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.EveryJar.Meeting

open Graphical Cell Cell.Retention

universe u

variable {μ : Measure Mark} [IsProbabilityMeasure μ] {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Marks}
  {t : Time}

/-- The ordinary sample and the two independent sources of rejected letters.
We work with two copies of the original space, so goodness in each follows
directly from the clock law. -/
lemma independent_draws (hp : JarProposalLaw.{u}) (hi : Inputs μ P N M)
    (δ : unitInterval) {F : Draw → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ p, F (jarProposal (N p.1,M p.1) p.2) ∂P.prod (fieldLaw δ)) =
      ∫⁻ ω, ∫⁻ q, F (((N ω,M ω),(N q.1,M q.1)),q.2) ∂P.prod (coinLaw δ) ∂P := by
  let X := fun ω => (N ω,M ω)
  have hX : MeasurePreserving X P (P.map X) := ⟨hi.1.1.prodMk hi.2.1, rfl⟩
  have hY := ((hX.prod hX).prod (MeasurePreserving.id (coinLaw δ))).comp
    (Cell.left_assoc P P (coinLaw δ))
  refine ((hp μ δ Ω P N M hi).lintegral_comp hf).trans ?_
  exact (hY.lintegral_comp hf).symm.trans
    (lintegral_prod _ (hf.comp hY.measurable).aemeasurable)

lemma ordinary_law (hp : JarProposalLaw.{u}) (hi : Inputs μ P N M)
    (δ : unitInterval) {F : JarHistory → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ p, F (jarProposal (N p.1,M p.1) p.2).1.1 ∂P.prod (fieldLaw δ)) =
      ∫⁻ ω, F (N ω,M ω) ∂P := by
  refine (independent_draws hp hi δ (F := fun p => F p.1.1)
    (hf.comp measurable_fst.fst)).trans ?_
  simp

namespace Reader

variable (R : Reader t)

lemma mass_int (hd : JarDescendantLaw.{u}) (hi : Inputs μ P N M)
    {S : Set JarHistory} (hs : MeasurableSet S) :
    (∫⁻ ω, R.mass S (N ω,M ω) ∂P) = P {ω | (N ω,M ω) ∈ S} := by
  let U := S.indicator fun _ => (1 : ℝ≥0∞)
  have hU : Measurable U := measurable_const.indicator hs
  obtain ⟨_, h₁, h₂, h₃⟩ := ((hd μ Ω P N M hi).2 t true).2.1 U hU
  have he : (∫⁻ ω, R.mass S (N ω,M ω) ∂P) =
      ∫⁻ ω, jarIncoming true t U (N ω,M ω) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [(depth_and_good hi.1).2] with ω hg
    exact R.mass_eq S hg
  rw [he, h₁, tsum_congr h₂, h₃]
  exact lintegral_indicator_one ((hi.1.1.prodMk hi.2.1) hs)

def total (d : ℕ) (O : JarHistory) := ∑' y, share d (R.Z O) y

lemma measurable_total (d : ℕ) : Measurable (R.total d) :=
  Measurable.tsum fun y => (measurable_share d y).comp R.measurable_Z

lemma total_int (hd : JarDescendantLaw.{u}) (hi : Inputs μ P N M) (d : ℕ) :
    (∫⁻ ω, R.total d (N ω,M ω) ∂P) =
      P {ω | jarAncestor (N ω) (M ω) true t 0 ≠ jarAncestor (N ω) (M ω) true t d} := by
  obtain ⟨hf, hm⟩ := hd μ Ω P N M hi
  obtain ⟨_, hInt, hEq⟩ := (hm t true).2.2.2.2 d
  have he := ofReal_integral_eq_lintegral_ofReal hInt
    (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _)
  rw [hEq, ofReal_measureReal] at he
  rw [he]
  apply lintegral_congr_ae
  filter_upwards [hf, (depth_and_good hi.1).2] with ω hw hg
  obtain ⟨_, hfin⟩ := hw t
  rw [total, R.Z_eq hg, total_share d _ (hfin t le_rfl true).1, ENNReal.ofReal_natCast]
  rfl

end Reader

end TetrominoDeposition.EveryJar.Meeting
