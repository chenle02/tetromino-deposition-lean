/-
Le Chen. A regular axis is determined by its launches. For P:tt-match, Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.ClockLaw.Separate
public import TetrominoDeposition.Exchange.OperationsTarget

@[expose] public section
noncomputable section

open Set Function
open scoped NNReal

namespace TetrominoDeposition.Exchange.Match

open Shells Shells.Fresh
open Cell (AxisZ RecordZ Tag)

lemma half_channel {x : RecordZ} (hx : Half x) (p : Tag) : Channel (x p) := by
  obtain ⟨n,b,hn,rfl⟩ := hx
  exact regular_channel ((Cell.decomposition n hn b).2 p.2).1 p.1

/-- Two halves with the same jumps agree. -/
lemma half_ext {x y : RecordZ} (hx : Half x) (hy : Half y)
    (h : ∀ p t, Jump x p t ↔ Jump y p t) : x = y := by
  funext p
  refine Channel.ext (half_channel hx p) (half_channel hy p) fun t ht => ?_
  simpa only [Jump,ht,true_and] using h p t

/-- Two regular axes with the same launches agree. -/
theorem axis_ext {X Y : AxisZ} (hX : RegularAxis X) (hY : RegularAxis Y)
    (h : ∀ t z, Launch X t z ↔ Launch Y t z) : X = Y := by
  obtain ⟨h1,h2⟩ := regular_iff.mp hX
  obtain ⟨k1,k2⟩ := regular_iff.mp hY
  refine Prod.ext (half_ext h1 k1 fun p t => ?_) (half_ext h2 k2 fun p t => ?_)
  · by_cases ht : 0 < t
    · have := h t p
      rw [launch_jump hX,launch_jump hY] at this
      simpa only [NNReal.coe_pos,ht,ite_true,Real.toNNReal_coe] using this
    · exact iff_of_false (fun k => ht k.1) fun k => ht k.1
  · have hn : ¬ (0 : ℝ) < -(t : ℝ) := not_lt.mpr (neg_nonpos.mpr t.2)
    have := h (-(t : ℝ)) p
    rw [launch_jump hX,launch_jump hY] at this
    simpa only [ite_eq_right hn,neg_neg,Real.toNNReal_coe] using this

/-- The same for the two copies of a pair of clocks. -/
theorem clock_ext {X Y : Clock × Clock}
    (h : ∀ k t z, Launch (Variables.side k X).1 t z ↔ Launch (Variables.side k Y).1 t z) :
    X = Y :=
  Prod.ext (Subtype.ext (axis_ext X.1.2 Y.1.2 (h true)))
    (Subtype.ext (axis_ext X.2.2 Y.2.2 (h false)))

end TetrominoDeposition.Exchange.Match
