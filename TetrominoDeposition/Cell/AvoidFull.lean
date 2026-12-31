/-
Le Chen. One maximizing path and avoidance of moving strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AvoidBest
public import TetrominoDeposition.Cell.AvoidPay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {F : ℤ → Set Time} {n : Counts} {b : Bits} {T s t r : Time}
  {y c : ℤ} {top : Bool} {l : List ℤ} {u : ℝ} {X Y : Counts × Bits}

def fullWords (T : Time) := avoidFamily T (fun _ => ∅)

lemma full_attained (hn : good n) (hd : exactDepth n) (b : Bits) (T : Time) (u : ℝ) :
    ∃ l ∈ fullWords T (n,b), wordPay u l = recordScore T u (n,marks b) := by
  obtain ⟨⟨i,k⟩,hc,hp⟩ :=
    (score_is_max (b:=marks b) (w:=initialWindow T) (z:=0) (side:=.output) (u:=u) hn hd).1
  have he : passage n (marks b) 0 T i 0 = ↑k := by
    simpa only [choices,mem_ofPred_eq,initialWindow,EndFixed.start,EndFixed.finish,zero_add] using hc
  obtain ⟨l,hl⟩ := ((passage_coe hn (show (0:Time) ≤ T from bot_le)).mp he).1
  refine ⟨l,(avoid_family_iff hn).mpr (unrestricted_avoid hl rfl),?_⟩
  rw [avoid_pay_eq hl]
  simp only [pay,EndFixed.start,EndFixed.finish,zero_add,Int.cast_zero,sub_zero] at hp
  exact hp

lemma avoid_path_spec (T : Time) (u : ℝ) (hx : good X.1) (hd : exactDepth X.1) :
    wordValue 0 (avoidPath T u X) ∈ routes X.1 (marks X.2) 0 T 0 ∧
      wordPay u (avoidPath T u X) = recordScore T u (X.1,marks X.2) := by
  obtain ⟨l,hl,he⟩ := full_attained hx hd X.2 T u
  obtain ⟨k,hk⟩ := avoid_winner u (avoid_family_finite hx X.2 T (fun _ => ∅)) ⟨l,hl⟩
  have hp : avoidPath T u X = k := avoid_pick_eq hk
  rw [hp]
  have hr := avoid_family_route hx hk.1
  exact ⟨hr,(avoid_pay_le hx hd hr u).antisymm (he.symm.trans_le (hk.2 l hl).1)⟩

end Chord

end TetrominoDeposition.Cell
