/-
Le Chen. The common-start inequality at every age from marked clocks. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedMeetLower.Comparison
public import TetrominoDeposition.Cell.FixedMeetLower.Minimum
public import TetrominoDeposition.Cell.BlockFields

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Graphical Endgame MeetBound

theorem fixedMeetLowerSupply : FixedMeetLowerSupply.{u} := by
  intro α Ω _ P _ N M hc s m _ H p hx hy hi
  let X := fun y => scoreFromZero N (marks ∘ M) .output 0 y s
  have he (y : ℤ) : H y =ᵐ[P] X y := by
    filter_upwards [(depth_and_good hc.1).2] with ω hg
    exact (flat_window hg (marks (M ω)) (initialWindow s) y).symm
  have hn (y : ℤ) : 0 ≤ᵐ[P] H y := by
    filter_upwards [(depth_and_good hc.1).2] with ω hg
    exact flat_nonneg hg (M ω) s y
  have hd : IdentDistrib (X m) (X 0) P P := same_score (cell_inputs hc) .output 0 s m
  have hm := (integral_congr_ae (he m)).trans
    (hd.integral_eq.trans (integral_congr_ae (he 0)).symm)
  refine centered hx hy (hn 0) (hn m) hm (add_nonneg measureReal_nonneg measureReal_nonneg) hi ?_
  intro z
  have eq (y : ℤ) : P.real {ω | z < H y ω} = P.real (X y ⁻¹' Ioi z) := by
    apply measureReal_congr
    filter_upwards [he y] with ω hw
    simp only [hw,mem_preimage,mem_Ioi]
  have ht : P.real {ω | z < H m ω} = P.real {ω | z < H 0 ω} := by
    rw [eq m,eq 0,measureReal_def,measureReal_def,hd.measure_mem_eq measurableSet_Ioi]
  exact (joint_bound hc s m z).trans_eq (congrArg (fun r => P.real {ω | z < H 0 ω} * r +
    (P.real {ω | missed .start 0 (((m:ℝ)-1)/2) (N ω) (M ω) s 0} +
      P.real {ω | missed .start m (((m:ℝ)-1)/2) (N ω) (M ω) s 0})) ht)

end TetrominoDeposition.Cell
