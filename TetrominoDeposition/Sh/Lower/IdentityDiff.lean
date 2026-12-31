/-
Le Chen. Integrability, centring and the integer lattice for the anchor difference.
Book, Chapter 20 (E:sh-contacts-4).
-/
module

public import TetrominoDeposition.Sh.Lower.IdentityScore

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.Lower

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma diff_data (hN : Clocks P N) (t : Time) (n : ℕ) :
    let X := anchorDiff N t n
    MemLp X 2 P ∧ (∫ ω, X ω ∂P) = 0 ∧ (∀ᵐ ω ∂P, ∃ a : ℤ, X ω = (a : ℝ)) := by
  have h₀ := score_memLp hN t 0
  have hn := score_memLp hN t n
  refine ⟨h₀.sub hn, ?_, ?_⟩
  · unfold anchorDiff
    rw [integral_sub (h₀.integrable one_le_two) (hn.integrable one_le_two),
      (score_law hN t n).integral_eq, sub_self]
  · filter_upwards [(depth_and_good hN).2] with ω hω
    obtain ⟨i,hi,_⟩ := score_word hω t 0
    obtain ⟨j,hj,_⟩ := score_word hω t n
    refine ⟨(i : ℤ) - j, ?_⟩
    simp only [anchorDiff, anchorScore, hi, hj, Int.cast_sub, Int.cast_natCast]

/-- Subtract the common mean at both sites before taking absolute values. -/
lemma abs_integral_le (hN : Clocks P N) (t : Time) (n : ℕ) :
    (∫ ω, |anchorDiff N t n ω| ∂P) ≤ 2 * anchorMad P N t 0 := by
  let m := anchorMean P N t 0
  let X := fun (i : ℤ) ω => |anchorScore N t 0 i ω - m|
  have hi (i : ℤ) : Integrable (X i) P :=
    (((score_memLp hN t i).integrable one_le_two).sub (integrable_const m)).abs
  have he : (∫ ω, X n ω ∂P) = ∫ ω, X 0 ω ∂P :=
    ((score_law hN t n).comp (show Measurable (fun z : ℝ => |z-m|) by fun_prop)).integral_eq
  have hp : ∀ ω, |anchorDiff N t n ω| ≤ X 0 ω + X n ω := by
    intro ω
    have h := abs_sub_le (anchorScore N t 0 0 ω) m (anchorScore N t 0 n ω)
    rw [abs_sub_comm m] at h
    exact h
  refine (integral_mono ((diff_data hN t n).1.integrable one_le_two).abs
    ((hi 0).add (hi n)) hp).trans_eq ?_
  change (∫ ω, X 0 ω + X n ω ∂P) = 2 * ∫ ω, X 0 ω ∂P
  rw [integral_add (hi 0) (hi n), he, two_mul]

end TetrominoDeposition.Sh.Lower
