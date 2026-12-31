/-
Le Chen. An increase in a tagged count pays at least one permitted update. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.ShortfallRecord
public import TetrominoDeposition.Cell.LegBound
public import TetrominoDeposition.Cell.IncomingTilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Shortfall

variable {n : Counts} {b : Bits} {t s u : Time} {x y q i c : ℤ}
  {k : ℕ} {e : Bool} {X : ClockField} {a : ℝ} {w : Set Time} {cs : List ℤ}

abbrev value (n : Counts) (b : Bits) (t : Time) (y : ℤ) :=
  flow realStep n (marks b) 0 (fun _ => 0) t y

lemma value_eq (hn : good n) (b : Bits) (t : Time) (y : ℤ) :
    value n b t y = lineScore n (marks b) y (initialWindow t) .output 0 := by
  simpa only [zero_mul,sub_zero] using affine_height hn (marks b) t y 0

lemma value_mono (hn : good n) (hd : exactDepth n) (b : Bits) (y : ℤ) :
    Monotone fun t => value n b t y := by
  intro s t hst
  change value n b s y ≤ value n b t y
  rw [value_eq hn,value_eq hn]
  exact score_time_mono hn hd (marks b) .output y 0 hst

lemma pay_step (hn : good n) (hd : exactDepth n) (hc : c ∈ readers (cell e))
    (h : fieldOf n b (y,e) s < fieldOf n b (y,e) t) :
    value n b s (y+c) + (weight (cell e) 0 c : ℝ) ≤ value n b t y := by
  let m := stream e n b
  have hm : regular m := ((decomposition n hn.1 b).2 e).1
  change m y s < m y t at h
  let u := arrival m y t (m y s)
  have hsu : s < u := before_arrival hm h le_rfl
  have hut : u ≤ t := arrival_horizon _ _ _ _
  obtain ⟨hr,he⟩ := (stream_ring hn.1 b e).mp (arrival_spec hm h).1
  have hf : fires n (marks b) y u (cell e) := ⟨hr,congrArg cell he⟩
  have hj : (0:ℤ) ∈ footprint (cell e) := by simp [(cell_data _).1]
  have hv := ((flow_evolves reads_real hn (marks b)).1 0 (fun _ => 0)).1.2.2.2
    u hr.1 y (cell e) hf 0 hj
  rw [add_zero] at hv
  refine le_trans ?_ (value_mono hn hd b y hut)
  dsimp only [value]
  rw [hv]
  refine le_trans ?_ ((real_row hj _).2 (mem_image_of_mem _ hc))
  exact add_le_add_left ((value_mono hn hd b (y+c)).le_leftLim hsu) _

end Shortfall

end TetrominoDeposition.Cell
