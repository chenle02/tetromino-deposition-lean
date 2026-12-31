/-
Le Chen. Reading shared parent paths and transforming the input. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.ParentReadTarget
public import TetrominoDeposition.Cell.ReflectStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {C D : Parents} {s r t u v : Time}
  {w a d : Set Time} {x y z c e : ℤ} {l m : List ℤ} {k : ℕ}

variable {stay : Bool} {R : Bits} {h : Profile ℝ} {T : Time} {g : Mark}

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
  {H : Ω → Profile ℝ} {F : Ω → Parents} {W : Ω → Set Time}

lemma regular_reverse (hn : regular n) : regular (reflectCounts n) := by
  intro i
  obtain ⟨ha,hb,hc,hd,he⟩ := hn (-i)
  refine ⟨ha,hb,hc,hd,fun t ht => ⟨(he t ht).1,fun j hj => ?_⟩⟩
  exact (he t ht).2 (-j) (fun h => hj (neg_injective h))

lemma reverse_row (E : Bool) (f : Profile ℝ) :
    realStep (cell E) 0 (fun c => f (-c)) = realStep (cell E) 0 f := by
  unfold realStep
  congr 1
  ext a
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨hm,hw⟩ := reflect_offsets E hc
    exact ⟨-c,hm,by simp only [hw]⟩
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨hm,hw⟩ := reflect_offsets E hc
    exact ⟨-c,hm,by simp only [neg_neg,hw]⟩

lemma reverse_move (E S R : Bool) (f : Profile ℝ) :
    bestMove E S (!R) (fun c => f (-c)) = -(bestMove E S R f) := by
  cases E <;> cases R <;> simp [bestMove] <;> split_ifs <;> simp

end TetrominoDeposition.Cell
