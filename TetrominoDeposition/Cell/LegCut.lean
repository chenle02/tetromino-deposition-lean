/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.CutRecord

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {m : Marks} {side : EndFixed} {b T : ℕ} {i x y z : ℤ}
  {u θ p : ℝ} {s t a : Time}

lemma leg.cut (hl : leg n m 0 (s+t) x y u p) (hn : good n) :
    ∃ z p₁ p₂, leg n m 0 s x z u p₁ ∧ leg n m s (s+t) z y u p₂ ∧ p ≤ p₁+p₂ := by
  obtain ⟨q,hq,rfl⟩ := hl
  obtain ⟨k,hk,cs,h⟩ := optimal_weight (s:=0) hn bot_le
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hq))
  rw [hk,WithBot.coe_le_coe] at hq
  obtain ⟨z,l,e,d,a,hl,he,_,rfl⟩ := cut_route (s:=0) (r:=s) bot_le le_self_add h
  refine ⟨z,d + u*((x:ℝ)-z),a + u*((z:ℝ)-y),
    ⟨d,best_weight hn bot_le ⟨_,he⟩,rfl⟩,⟨a,best_weight hn le_self_add ⟨_,hl⟩,rfl⟩,?_⟩
  have hq' : (q : ℝ) ≤ (d : ℝ) + a := by exact_mod_cast hq
  linarith

lemma enter_past {j k : Fin b}
    (hl : leg n m 0 T j (column b i k) u p) (hn : good n) :
    stopped n m T ∈ reached .input b T i := by
  rw [reached_past hn.1]
  obtain ⟨q,hq,_⟩ := hl
  obtain ⟨a,_,h⟩ := optimal_weight (s:=0) hn bot_le
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hq))
  refine ⟨j,k,a,?_⟩
  simp only [EndFixed.start,EndFixed.finish,add_sub_cancel]
  exact (probe_iff hn).mpr ⟨a,h,le_rfl⟩

lemma enter_future {j k : Fin b}
    (hl : leg n m t (t+T) (column b i k) j u p) (hn : good n) :
    resumeAt t (n,m) ∈ reached .output b T i := by
  obtain ⟨q,hq,_⟩ := hl
  obtain ⟨a,_,cs,h⟩ := optimal_weight hn le_self_add
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hq))
  have hr := resume_routes hn t m
  have he := hr.2 (initialWindow T) j cs (column b i k) a
  simp only [initialWindow,add_zero] at he
  refine ⟨j,k,a,?_⟩
  simp only [EndFixed.start,EndFixed.finish,add_sub_cancel]
  exact (probe_iff hr.1).mpr ⟨a,⟨cs,he.mpr h⟩,le_rfl⟩

end TetrominoDeposition.Cell
