/-
Le Chen. The later winner and its score are independent of each fixed earlier score. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreLaw
public import TetrominoDeposition.Ages.SlabSuffix
public import TetrominoDeposition.Ages.JoinEvents

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

open Cell

def joinPair (X : Diagram Ω) (a q w : ℝ) (ω : Ω) : ℝ × ℤ :=
  (X.score a q w 0 ω,
    (scores (X.N ω) (marks (X.B ω)) 0 (X.slab a q) .output (w/X.d)).2)

lemma joinPair_wins {ω : Ω} (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (a q w : ℝ) :
    X.HasScore a q w (X.joinPair a q w ω).2 0 ω (X.joinPair a q w ω).1 := by
  obtain ⟨k,hk,he⟩ := (least_winner (b := marks (X.B ω)) (w := X.slab a q)
    (z := 0) (side := .output) (u := w / X.d) hn hd).1
  let i := (X.joinPair a q w ω).2
  change X.HasScore a q w i 0 ω (X.score a q w 0 ω)
  change passage _ _ _ _ (0+i) (0:ℤ) = _ at hk
  rw [zero_add] at hk
  refine ⟨k,hk,?_⟩
  rw [score,← he,pay,← offset_tilt .output 0]
  simp only [EndFixed.start,EndFixed.finish,zero_add]
  exact X.scaled_pay q w i 0 k

lemma joinPair_indep (X : Diagram Ω) (h : LineInput.{v})
    {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (q w : ℝ) :
    AEMeasurable (X.joinPair (a+p) q w) X.law ∧
    ∀ i, IndepFun (X.score a p w i) (X.joinPair (a+p) q w) X.law := by
  let t := X.physical (a+p)
  let Y := fun (b : (Counts × Marks) × ScoreField) =>
    b.2 0 (initialWindow (X.physical q)) .output (w/X.d)
  let F := fun b => (X.d * (Y b).1 - X.drift*q, (Y b).2)
  have hy : Measurable Y := measurable_snd.eval.eval.eval.eval
  have hf : Measurable F :=
    ((measurable_const.mul hy.fst).sub measurable_const).prodMk hy.snd
  have hr := h.2.2.2.2.1.2 (cellLaw X.α) Ω X.law X.N (marks ∘ X.B)
    (cell_inputs X.clocks) t
  refine ⟨hf.comp_aemeasurable hr.2.aemeasurable_fst,fun i => ?_⟩
  let I : {v : Window // v.val.2 ≤ t} := ⟨X.slab a p,(X.slab_finish ha hp).le⟩
  let G := fun b : (Counts × Marks) × History t =>
    X.d * (b.2 i I .output (w/X.d)).1 - X.drift*p
  have hg : Measurable G :=
    (measurable_const.mul measurable_snd.eval.eval.eval.eval.fst).sub measurable_const
  exact hr.1.comp hg hf

end Diagram

end TetrominoDeposition.Ages
