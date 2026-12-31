/-
Le Chen. One maximizing path and avoidance of moving strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AvoidFamily
public import TetrominoDeposition.Cell.FirstWinner

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {F : ℤ → Set Time} {n : Counts} {b : Bits} {T s t r : Time}
  {y c : ℤ} {top : Bool} {l : List ℤ} {u : ℝ} {X Y : Counts × Bits}

lemma avoid_pay_eq {x k : ℤ} (h : Route n (marks b) 0 0 (Ioc 0 T) l x k) :
    wordPay u l = (k:ℝ) + u * (x:ℝ) := by
  have he := route_value h
  simp only [wordValue,Prod.mk.injEq,true_and,zero_add] at he
  rw [wordPay,he.1,he.2,Int.cast_natCast]

lemma avoid_pay_le (hn : good n) (hd : exactDepth n)
    (hl : wordValue 0 l ∈ routes n (marks b) 0 T 0) (u : ℝ) :
    wordPay u l ≤ recordScore T u (n,marks b) := by
  let p := wordValue 0 l
  have hh : Route n (marks b) 0 0 (Ioc 0 T) l p.2.1 p.2.2 := hl
  have hq : p.2.2 ∈ weightsAt n (marks b) 0 T p.2.1 0 := ⟨l,hh⟩
  have hp := best_weight hn (show (0:Time) ≤ T from bot_le) hq
  obtain ⟨k,hk,_⟩ := optimal_weight hn (show (0:Time) ≤ T from bot_le)
    (ne_bot_of_gt ((WithBot.bot_lt_coe p.2.2).trans_le hp))
  rw [hk,WithBot.coe_le_coe] at hp
  have hc : (p.2.1,k) ∈ choices n (marks b) 0 (initialWindow T) .output := by
    simpa only [choices,mem_ofPred_eq,initialWindow,EndFixed.start,EndFixed.finish,zero_add] using hk
  have he := (score_is_max (u:=u) hn hd).2 (mem_image_of_mem _ hc)
  rw [avoid_pay_eq hh]
  refine le_trans (add_le_add_left (show (p.2.2:ℝ) ≤ k by exact_mod_cast hp) _) ?_
  simp only [pay,EndFixed.start,EndFixed.finish,zero_add,Int.cast_zero,sub_zero] at he
  exact he

end Chord

end TetrominoDeposition.Cell
