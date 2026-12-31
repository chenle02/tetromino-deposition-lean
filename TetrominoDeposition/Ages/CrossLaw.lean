/-
Le Chen. Translating all suffix tests by a common deterministic time. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreLaw
public import TetrominoDeposition.Ages.SlabCut
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Ages.Diagram

open Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω) {e r p : ℝ} {G : Finset ℝ}

def highAt (e w V B : ℝ) (F : Finset ℤ) (p : ℝ) : Set Ω :=
  {ω | ∃ y ∈ F, B < X.score (e-p) p w y ω - p*V}

lemma move_suffix_slab (hp : p ≤ e) (hr : 0 ≤ r) :
    moveWindow (X.physical r) (X.slab (e-p) p) = X.slab (e+r-p) p := by
  rw [show e+r-p = r+(e-p) by ring]
  apply Subtype.ext
  simp only [slab, moveWindow, X.physical_add hr (sub_nonneg.mpr hp), add_assoc]

/-- Restart the entire field once, keeping the joint law across the grid. -/
lemma cross_field_law (h : LineInput.{v}) (hg : ∀ p ∈ G, p ∈ Icc 0 e)
    (hr : 0 ≤ r) (w : ℝ) :
    IdentDistrib (fun ω (p : G) (y : ℤ) => X.score (e-p) p w y ω)
      (fun ω (p : G) (y : ℤ) => X.score (e+r-p) p w y ω) X.law X.law := by
  let T := fun (S : ScoreField) (p : G) (y : ℤ) =>
    X.d * (S y (X.slab (e-p) p) .output (w / X.d)).1 - X.drift * p
  have mt : Measurable T :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
      (measurable_const.mul measurable_id.eval.eval.eval.eval.fst).sub measurable_const
  have hj := (h.2.2.2.2.1.2 (cellLaw X.α) Ω X.law X.N (marks ∘ X.B)
    (cell_inputs X.clocks) (X.physical r)).2.comp (mt.comp measurable_snd)
  have he : (fun ω (p : G) (y : ℤ) => X.score (e+r-p) p w y ω) =
      fun ω => T (laterScores (X.physical r) (scores (X.N ω) (marks (X.B ω)))) := by
    funext ω p y
    dsimp only [score, T, laterScores, scores]
    rw [X.move_suffix_slab (hg p p.property).2 hr]
  rw [he]
  exact hj.symm

lemma cross_law (h : LineInput.{v}) (hg : ∀ p ∈ G, p ∈ Icc 0 e)
    (hr : 0 ≤ r) (w V B : ℝ) (F : Finset ℤ) :
    X.law.real (⋃ p : G, X.highAt e w V B F p) =
      X.law.real (⋃ p : G, X.highAt (e+r) w V B F p) := by
  let A := {Z : G → ℤ → ℝ | ∃ p : G, ∃ y ∈ F, B < Z p y - p*V}
  have hm : MeasurableSet A := by
    simp only [A, ofPred_exists, ofPred_and]
    exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun y =>
      (MeasurableSet.const _).inter (measurableSet_lt measurable_const (by fun_prop))
  have he (t : ℝ) : (⋃ p : G, X.highAt t w V B F p) =
      (fun ω (p : G) (y : ℤ) => X.score (t-p) p w y ω) ⁻¹' A := by
    ext ω
    simp only [highAt, A, mem_iUnion, mem_preimage, mem_ofPred_eq]
  rw [he, he]
  exact congrArg ENNReal.toReal ((X.cross_field_law h hg hr w).measure_mem_eq hm)

end TetrominoDeposition.Ages.Diagram
