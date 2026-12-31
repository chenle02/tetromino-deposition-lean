/-
Le Chen. Path counts and exponential bounds on the line. Book, Chapters 4, 13, 14 and 16.
-/
module

public import TetrominoDeposition.Cell.VisitWord

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

variable {w w' : Set Time} {cs : List ℤ} {q c : ℤ} {X : ClockField}

lemma visit_stair (hn : regular (fun i => X (i,true))) (cs : List ℤ) (y : ℤ) (s t : Time) :
    visitWord (fun i => X (i,true)) s cs y (Ioc s t) ↔
      stair X s cs.length (tracedSites cs y) t := by
  induction cs generalizing y t with
  | nil => simp [visitWord,stair]
  | cons c cs ih =>
    rw [List.length_cons,stair]
    constructor
    · rintro ⟨r,hr,hg,h⟩
      obtain ⟨q,hq⟩ := visit_cut h hr.1
      have hm := (hn y).2.1
      exact ⟨⟨q,q.property.1,q.property.2.trans_le hr.2⟩,(ih _ _).mp hq,
        ((hm.le_leftLim q.property.2).trans_lt hg.2).trans_le (hm hr.2)⟩
    · rintro ⟨q,hq,hg⟩
      have hl : X (y,true) (trialTime q) < X (y,true) t := hg
      have he := before_arrival (a:=y) (s:=trialTime q) (t:=t) hn hl le_rfl
      refine ⟨_,⟨q.property.1.trans he,arrival_horizon _ _ _ _⟩,
        (arrival_spec (a:=y) (t:=t) hn hl).1,visit_mono ((ih (y+c) _).mpr hq) ?_⟩
      exact fun _ hu => ⟨hu.1,hu.2.trans_lt he⟩

lemma stair_drop {f : ℕ → ℤ} (h : stair X s (k+1) f t) : stair X s k f t := by
  induction k generalizing f t with
  | zero => trivial
  | succ k ih =>
    obtain ⟨q,he,hg⟩ := h
    exact ⟨q,ih he,hg⟩

lemma visit_stop (hn : regular (fun i => X (i,true))) (cs : List ℤ) (y : ℤ) (s t : Time) :
    visitWord (fun i => X (i,true)) s (cs ++ [0]) y (Ioc s t) ↔
      stair X s (cs.length+1) (tracedSites cs y) t := by
  rw [visit_stair hn,List.length_append,traced_zero]
  rfl

end TetrominoDeposition.Cell
