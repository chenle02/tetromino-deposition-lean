/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.PoissonAverage
public import TetrominoDeposition.Cell.EvenVelocity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

lemma outward_price (hn : good n) (hd : exactDepth n) (b : Bits) (t : Time)
    {u w : ℝ} (hle : u ≤ w) :
    let F := fun v => (scores n (marks b) 0 (initialWindow t) .output v).1
    F w - F u ≤ (w-u) * (outward true n b 0 t 0:ℝ) := by
  intro F
  let x := (scores n (marks b) 0 (initialWindow t) .output w).2
  have he : leg n (marks b) 0 t x 0 w (F w) := by
    have e := winning_leg hn hd (marks b) (initialWindow t) 0 .output w
    simp only [EndFixed.start,EndFixed.finish,zero_add] at e
    exact e
  obtain ⟨q,hq,hp⟩ := he
  have hr : canReach n b 0 t x 0 := ne_bot_of_gt ((WithBot.bot_lt_coe q).trans_le hq)
  have hx := ((reach_interval hn bot_le).mp hr).2
  rw [zero_add] at hx
  have hx' : (x:ℝ) ≤ (outward true n b 0 t 0:ℝ) := by exact_mod_cast hx
  have hl : leg n (marks b) 0 t x 0 u (q + u*((x:ℝ)-(0:ℤ))) := ⟨q,hq,rfl⟩
  have hu : (q:ℝ) + u*((x:ℝ)-(0:ℤ)) ≤ F u := hl.to_output (v:=initialWindow t) hn hd
  push_cast at hp hu
  linarith [mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr hle)]

lemma price_mean (h : MarkedClocks α P N B) (t : Time) {u w : ℝ} (hle : u ≤ w) :
    let m := fun v => ∫ ω, scoreFromZero N (marks ∘ B) .output v 0 t ω ∂P
    m w - m u ≤ (w-u) * ((α:ℝ)*t) := by
  have hi := cell_inputs h
  obtain ⟨hr,he⟩ := outward_average (s:=0) (t:=t) h bot_le 0 true
  rw [NNReal.coe_zero,sub_zero] at he
  dsimp only
  rw [← integral_sub (fromZero_int hi _ _ _ _) (fromZero_int hi _ _ _ _),← he,
    ← integral_const_mul]
  refine integral_mono_ae ((fromZero_int hi _ _ _ _).sub (fromZero_int hi _ _ _ _))
    (hr.const_mul _) ?_
  filter_upwards [search_event h.1] with ω hw
  exact outward_price hw.1 hw.2 (B ω) t hle

end TetrominoDeposition.Cell
