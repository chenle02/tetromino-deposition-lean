/-
Le Chen. Book, Chapters 4 and 16. Uses the companion's graphical search and clock APIs.
-/
module

public import TetrominoDeposition.Cell.SearchTail
public import Mathlib.Topology.Algebra.Order.Floor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}
variable [IsProbabilityMeasure P] {s t : Time} {J C : Finset ℤ} {z : ℤ}

lemma finite_ahead (h : Clocks P N) (J C : Finset ℤ) (x : ℤ) (t : Time) :
    ∀ᵐ ω ∂P, ∃ k, ¬ahead (N ω) t J C (k+1) x 0 := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  apply ge_of_tendsto (FloorSemiring.tendsto_pow_div_factorial_atTop
    (J.card * C.card * ((t : ℝ) - ((0 : Time) : ℝ))))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with l hl
  refine le_trans ?_ (ahead_bound h (show (0 : Time) ≤ t from bot_le) J C l x).2
  refine measureReal_mono ?_
  intro ω hω
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  exact of_not_not fun hno => hω ⟨k,hno⟩

def boundedSearch (n : Counts) (side : EndFixed) (J C : Finset ℤ) :=
  ∀ s t : Time, s ≤ t → ∀ z, ∃ k, ¬seek side n J C s t z (k+1)

lemma finite_search (h : Clocks P N) (side : EndFixed) (J C : Finset ℤ) :
    ∀ᵐ ω ∂P, boundedSearch (N ω) side J C := by
  cases side with
  | output => exact bounded_series_all h J C
  | input =>
    have hall : ∀ᵐ ω ∂P, ∀ x : ℤ, ∀ m : ℕ, ∃ k, ¬ahead (N ω) m J C (k+1) x 0 :=
      ae_all_iff.mpr fun x => ae_all_iff.mpr fun m => finite_ahead h J C x m
    filter_upwards [hall] with ω hω
    intro s t _ x
    obtain ⟨m,hm⟩ := exists_nat_ge t
    obtain ⟨k,hk⟩ := hω x m
    exact ⟨k,fun he => hk (ahead_widen he bot_le hm)⟩

theorem all_searches (h : Clocks P N) :
    ∀ᵐ ω ∂P, ∀ side J C, boundedSearch (N ω) side J C := by
  have hall (side : EndFixed) : ∀ᵐ ω ∂P, ∀ J C, boundedSearch (N ω) side J C :=
    ae_all_iff.mpr fun J => ae_all_iff.mpr fun C => finite_search h side J C
  filter_upwards [hall .output, hall .input] with ω hi ho side
  cases side
  · exact hi
  · exact ho

end TetrominoDeposition.Cell
