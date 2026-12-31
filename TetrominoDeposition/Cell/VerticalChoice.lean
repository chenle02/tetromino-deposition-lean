/-
Le Chen. Marked descendants on the line. Book, Chapters 13 and 14.
-/
module

public import TetrominoDeposition.Cell.AncestorReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {B R : Ω → Bits} {α β : unitInterval} {r t : Time}
  {p : ParentHistory} {y : ℤ}

variable {n : Counts} {b : Bits} {h : Profile ℝ}

lemma prior_answer (hn : good n) (b : Bits) (h : Profile ℝ) (t : Time) (y : ℤ) :
    Answer realStep n (marks b) 0 h y (Ioo 0 t)
      (leftLim (fun v => flow realStep n (marks b) 0 h v y) t) := by
  rcases lt_or_ge (0:Time) t with ht|ht
  · exact left_answer reads_real hn _ _ ht _
  rw [before_initial hn b h y ht]
  exact .leaf fun _ hv => (hv.1.not_ge (hv.2.le.trans ht)).elim

lemma prior_add (hn : good n) (b : Bits) (h : Profile ℝ) (a : ℝ) (t : Time) (y : ℤ) :
    leftLim (fun v => flow realStep n (marks b) 0 (fun i => h i + a) v y) t =
      leftLim (fun v => flow realStep n (marks b) 0 h v y) t + a := by
  obtain ⟨⟨p,hp,ep⟩,mp⟩ := max_real (prior_answer hn b h t y) hn.1
  obtain ⟨⟨q,hq,eq⟩,mq⟩ := max_real (prior_answer hn b (fun i => h i + a) t y) hn.1
  rw [←ep] at mp
  rw [←eq] at mq
  rw [←ep,←eq]
  have hp' : offer (fun i => h i + a) p ≤ offer (fun i => h i + a) q :=
    mq (mem_image_of_mem _ hp)
  have hq' : offer h q ≤ offer h p := mp (mem_image_of_mem _ hq)
  simp only [offer] at hp' hq' ⊢
  linarith

lemma bestMove_add (E S A : Bool) (h : Profile ℝ) (a : ℝ) :
    bestMove E S A (fun i => h i + a) = bestMove E S A h := by
  simp only [bestMove,show h 0 + a + 1 = h 0 + 1 + a by ring,add_le_add_iff_right]

lemma parents_vertical (hn : good n) (b : Bits) (t : Time) (h : Profile ℝ)
    (a : ℝ) (R : Bits) :
    bestParents n b 0 t (fun i => h i + a) true R = bestParents n b 0 t h true R := by
  funext i
  simp only [bestParents,prior_add hn b h a]
  exact bestMove_add _ _ _ (fun c => leftLim
    (fun v => flow realStep n (marks b) 0 h v (i.1+c)) (arrival n i.1 t i.2)) a

end TetrominoDeposition.Cell
