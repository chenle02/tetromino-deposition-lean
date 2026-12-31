/-
Le Chen. Book, Chapter 4, fixing either end of a path. Path and flow conventions from
Graphical.Target.
-/
module

public import TetrominoDeposition.Cell.RealMaximum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {s r t : Time} {w : Set Time}
  {x y z q a d : ℤ} {cs l e : List ℤ}

/-- For a fixed starting site a maximizing route must use its best weight. -/
lemma winner (hn : good n) (hst : s ≤ t) (b : Marks) (h : Profile ℝ) (y : ℤ) :
    ∃ x q : ℤ, passage n b s t x y = ↑q ∧ flow realStep n b s h t y = h x + (q : ℝ) := by
  obtain ⟨⟨⟨cs,x,q⟩,hp,he⟩,upper⟩ := profile_max (b := b) (s := s) (t := t) (y := y) hn h
  refine ⟨x,q,(passage_coe hn hst).mpr ⟨⟨cs,hp⟩,?_⟩,he.symm⟩
  rintro a ⟨l,hl⟩
  have le : h x + (a : ℝ) ≤ h x + (q : ℝ) :=
    (upper (mem_image_of_mem (offer h) (show (l,x,a) ∈ routes n b s t y from hl))).trans he.ge
  exact Int.cast_le.mp (le_of_add_le_add_left le)

lemma score_le (hn : good n) (hst : s ≤ t) (h : Profile ℝ)
    (he : passage n b s t x y = ↑q) :
    h x + (q : ℝ) ≤ flow realStep n b s h t y := by
  obtain ⟨l,hl⟩ := ((passage_coe hn hst).mp he).1
  exact (profile_max hn h).2 ⟨(l,x,q),hl,rfl⟩

theorem tilted_incoming (hn : good n) (hst : s ≤ t) (u : ℝ) :
    IsGreatest (incomingValues n b s t y u)
      (flow realStep n b s (fun x => u * x) t y - u * y) := by
  constructor
  · obtain ⟨x,q,he,hmax⟩ := winner hn hst b (fun x => u * x) y
    refine ⟨x,q,he,?_⟩
    rw [hmax,mul_sub,add_comm (u * (x : ℝ)),add_sub_assoc]
  · rintro _ ⟨x,q,he,rfl⟩
    rw [mul_sub,← add_sub_assoc,add_comm (q : ℝ)]
    exact sub_le_sub (score_le hn hst (fun x => u * x) he) le_rfl

end TetrominoDeposition.Cell
