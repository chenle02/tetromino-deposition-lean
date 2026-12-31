/-
Le Chen. The flat maximum on one output interval and its translated law. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapSetup
public import TetrominoDeposition.Ages.PinnedInputRead
public import TetrominoDeposition.Ages.ScoreLaw
public import TetrominoDeposition.Ages.TransferLayers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

def boxMax (X : Diagram Ω) (a t : ℝ) (F : Finset ℤ) (hF : F.Nonempty) (ω : Ω) :=
  F.sup' hF (fun i => X.score a t 0 i ω)

namespace GapSetup

variable (G : X.GapSetup ν cap)

include G in
lemma box_max_law (a t : ℝ) (F : Finset ℤ) (hF : F.Nonempty) :
    IdentDistrib (X.boxMax a t F hF) (X.boxMax 0 t F hF) X.law X.law := by
  let f (i : ℤ) (z : ℝ → ℝ → ℤ → ℝ) := z t 0 i
  have hm := Finset.measurable_sup' hF (f := f) (fun _ _ => measurable_id.eval.eval.eval)
  unfold boxMax
  simpa only [comp_def,Finset.sup'_apply,f,add_zero] using
    (X.score_field_law G.line a 0).comp hm

include G in
lemma box_max_integrable (a t : ℝ) (F : Finset ℤ) (hF : F.Nonempty) :
    Integrable (X.boxMax a t F hF) X.law :=
  transfer_sup_integrable (X.score_integrable G.line a t 0) F hF

include G in
lemma box_reader {a t : ℝ} {Y : Ω → ClockField} (hs : X.Sees Y a t)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (F : Finset ℤ) (hF : F.Nonempty) :
    ∃ f : ClockField → ℝ, Measurable f ∧ X.boxMax a t F hF =ᵐ[X.law] f ∘ Y := by
  choose g hg he using hs.score_reader G.kernel ha ht 0
  refine ⟨F.sup' hF g,Finset.measurable_sup' hF fun i _ => hg i,?_⟩
  have he' : ∀ᵐ ω ∂X.law, ∀ i, X.score a t 0 i ω = g i (Y ω) := ae_all_iff.mpr he
  filter_upwards [he'] with ω hh
  simp only [comp_apply,Finset.sup'_apply,boxMax,hh]

end GapSetup

end TetrominoDeposition.Ages.Diagram
