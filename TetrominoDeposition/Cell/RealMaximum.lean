/-
Le Chen. Book, Chapter 4, fixing either end of a path. Path and flow conventions from
Graphical.Target.
-/
module

public import TetrominoDeposition.Cell.RealReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {s r t : Time} {w : Set Time}
  {x y z q a d : ℤ} {cs l e : List ℤ}

def offer (h : Profile ℝ) (p : List ℤ × ℤ × ℤ) : ℝ := h p.2.1 + p.2.2

lemma offer_extend (h : Profile ℝ) (g : Mark) (j c : ℤ) (p : List ℤ × ℤ × ℤ) :
    offer h (extend g j c p) = offer h p + (weight g j c : ℝ) := by
  simp only [offer, Graphical.extend, Int.cast_add]
  rw [add_comm (weight g j c : ℝ),add_assoc]

lemma max_real {h : Profile ℝ} {v : ℝ} (hy : Answer realStep n b s h y w v)
    (hn : regular n) : IsGreatest (offer h '' paths n b s y w) v := by
  induction hy with
  | leaf no =>
    rw [paths_leaf no]
    simp [offer]
  | @node y w u i g l v _ ih =>
    obtain ⟨⟨c,hc,he⟩,bound⟩ := real_row l.hit v
    constructor
    · obtain ⟨⟨cs,x,q⟩,hp,eq⟩ := (ih c hc).1
      refine ⟨extend g (y-i) c (cs,x,q), Route.step l.mem l.fire l.hit l.maximal hc hp,?_⟩
      rw [offer_extend,eq]
      exact he
    · rintro _ ⟨p,hp,rfl⟩
      obtain ⟨c,hc,q,hq,rfl⟩ := l.split_path hn hp
      rw [offer_extend]
      exact le_trans (add_le_add_left ((ih c hc).2 (mem_image_of_mem _ hq)) _)
        (bound (mem_image_of_mem _ hc))

theorem profile_max (hn : good n) (h : Profile ℝ) :
    IsGreatest (offer h '' routes n b s t y) (flow realStep n b s h t y) :=
  max_real (flow_answer reads_real hn b s h t y) hn.1

end TetrominoDeposition.Cell
