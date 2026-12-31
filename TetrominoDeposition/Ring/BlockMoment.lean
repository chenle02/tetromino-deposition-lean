/-
Le Chen. Second moment of the flat contribution of a fresh block. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.SearchClosure
public import TetrominoDeposition.Ring.DepthSquare
public import TetrominoDeposition.Ring.SpreadAlgebra
public import TetrominoDeposition.Ring.ProgressBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ℕ → Letter L}

/-- At a maximizing column, the flat height is between zero and four
times its search depth. The sum over all columns avoids a measurable
choice of this maximizer. -/
lemma block_peak_exp (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (k : ℕ) :
    (∫ ω, Real.exp |peak (height (Z ω) k) / 4| ∂P) ≤
      Real.exp (Real.log L + 24 * Real.exp 1 * k / L) := by
  let E (x : ZMod L) (ω : Ω) :=
    Real.exp (depth .output (((List.range k).map (Z ω)).map Prod.fst) x)
  have he (x : ZMod L) : Integrable (E x) P ∧
      (∫ ω, E x ω ∂P) ≤ Real.exp (24 * Real.exp 1 * k / L) := by
    simpa only [E, slice, zero_add, List.map_map, comp_def] using
      (count_depth h.anchors .output 0 k x).2.2
  have hi (x : ZMod L) (_ : x ∈ Finset.univ) : Integrable (E x) P := (he x).1
  refine (integral_mono_ae (prefix_integrable h k (fun p => Real.exp |peak p / 4|))
    (integrable_finsetSum _ hi) ?_).trans ?_
  · filter_upwards [h.fits_ae ha] with ω hw
    obtain ⟨x, hx⟩ := peak_attained (height (Z ω) k)
    refine le_trans ?_ (Finset.single_le_sum (f := fun y => E y ω)
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ x))
    have hn : 0 ≤ height (Z ω) k x := run_grows (hw k) 0 x
    unfold E
    rw [Real.exp_le_exp, hx, abs_of_nonneg (div_nonneg hn (by norm_num : (0 : ℝ) ≤ 4)),
      div_le_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]
    exact flat_depth (hw k) x
  · rw [integral_finsetSum _ hi]
    calc
      _ ≤ ∑ _x : ZMod L, Real.exp (24 * Real.exp 1 * k / L) :=
        Finset.sum_le_sum fun x _ => (he x).2
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
          Real.exp_add, Real.exp_log (Nat.cast_pos.mpr (NeZero.pos L))]

/-- The absolute value makes the argument of the second moment estimate
nonnegative everywhere, including the null set of inadmissible words. -/
theorem block_moment (ha : Admissible L μ) (hp : 0 < interactionMass μ)
    (h : IID P (letterLaw L μ) Z) {k : ℕ} (hk : k ≤ spreadLength L μ) :
    avg L μ k (fun w => (peak (run w 0) / 2)^2) ≤
      (290 * ((L : ℝ) / interactionMass μ))^2 := by
  have hp' : interactionMass μ ≤ 1 := measureReal_le_one
  obtain ⟨hb, ht⟩ := spread_threshold L ha.1 _ hp hp' k hk
  let D (ω : Ω) := |peak (height (Z ω) k) / 4|
  have hd := depth_square (D := D) hb (fun _ => abs_nonneg _)
    (prefix_integrable h k (fun p => |peak p / 4|^2))
    (prefix_integrable h k (fun p => Real.exp |peak p / 4|))
    (block_peak_exp ha h k)
  have he (ω : Ω) : (peak (height (Z ω) k) / 2)^2 = 4 * D ω ^ 2 := by
    unfold D
    rw [sq_abs]
    ring
  rw [avg_prefix h]
  change (∫ ω, (peak (height (Z ω) k) / 2)^2 ∂P) ≤ _
  simp_rw [he]
  rw [integral_const_mul]
  have hu := hd.trans (pow_le_pow_left₀ (add_nonneg hb (Real.sqrt_nonneg _)) ht 2)
  refine (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  ring

end TetrominoDeposition.Ring
