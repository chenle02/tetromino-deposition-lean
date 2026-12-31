/-
Le Chen. The zero-tilt line score from a single output site. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Cell.VelocityClosure
public import TetrominoDeposition.Cell.OneCellLaw
public import TetrominoDeposition.Cell.FlatScore
public import TetrominoDeposition.Ring.Lift.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.WeakSign

open Graphical Lift

lemma line_tail {n : Counts} {b : Cell.Bits} (hn : good n) (T : Time) (a : ℝ) :
    onLine T ([0],0,0) a n b ↔
      a < Cell.lineScore n (Cell.marks b) 0 (Cell.initialWindow T) .output 0 := by
  have he := Cell.affine_height hn (Cell.marks b) T 0 0
  simp only [zero_mul,sub_zero] at he
  rw [← he]
  have hm := Cell.profile_max (b:=Cell.marks b) (s:=0) (t:=T) (y:=0) hn (fun _ => 0)
  constructor
  · rintro ⟨x,p,hp,⟨hx,_⟩,ha⟩
    have hx0 : x = 0 := List.mem_singleton.mp hx
    subst x
    have hb := hm.2 (mem_image_of_mem _ hp)
    simp only [Cell.offer,zero_add] at hb
    exact ha.trans_le hb
  · intro ha
    obtain ⟨p,hp,heq⟩ := hm.1
    refine ⟨0,p,hp,⟨by simp,0,by simp,abs_nonneg _⟩,?_⟩
    rw [← heq] at ha
    simpa only [Cell.offer,zero_add] using ha

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Cell.Bits}

lemma line_integrable (h : MarkedClocks α P N B) (T : Time) :
    Integrable (Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 0 T) P :=
  Cell.fromZero_int (Cell.cell_inputs h) .output 0 0 T

lemma line_nonneg (h : MarkedClocks α P N B) (T : Time) :
    0 ≤ᵐ[P] Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 0 T := by
  obtain ⟨U,hu⟩ := Cell.reader_exists
  filter_upwards [Cell.flat_score h (Cell.reader_solution hu h)] with ω he
  change 0 ≤ Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 0 T ω
  rw [← he 0 T]
  exact Nat.cast_nonneg _

lemma line_limit_mean (h : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) :
    Tendsto (Cell.meanRatio P N (Cell.marks ∘ B) .output 0 0) atTop
      (𝓝 (Cell.velocity P N (Cell.marks ∘ B) 0)) := by
  have hv := Cell.commonVelocity (Cell.cellLaw α) (Cell.cell_interacts hα)
    Ω P N (Cell.marks ∘ B) (Cell.cell_inputs h)
  exact (hv.2.1 .output 0 0).2

end TetrominoDeposition.Ring.WeakSign
