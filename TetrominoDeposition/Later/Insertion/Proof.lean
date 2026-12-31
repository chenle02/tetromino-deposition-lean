/-
Le Chen. L:insertion-size, Book, Chapter 6. The exponential estimate follows the one-site argument
of Ring/DepthCost.lean, applied to the sum over six offsets.
-/
module

public import TetrominoDeposition.Later.Insertion.Target
import TetrominoDeposition.Later.Insertion.Gain
import TetrominoDeposition.Ring.Observe
import TetrominoDeposition.Ring.SearchClosure
import Mathlib.Tactic.Linarith

public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Function
open TetrominoDeposition.Graphical TetrominoDeposition.Ring

namespace TetrominoDeposition.Later

namespace Insertion

variable {L : ℕ} [NeZero L]

/-- At a column attaining the largest change, use a maximizing reader.
An uncovered column has zero change and can use any offset for the bound. -/
private lemma predecessor {w : List (Letter L)} (hw : Fits w) {a : Letter L}
    (ha : Landing.width a.2 < L) :
    ∃ c ∈ Cell.inputs, ‖launch (run w 0) a - run w 0‖ / 4 - 1 ≤
      (depth .output (w.map Prod.fst) (a.1 + c) : ℝ) := by
  let H := run w 0
  obtain ⟨z, hz⟩ := (IsGreatest.pi_norm (launch H a - H)).1
  simp only [Pi.sub_apply, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (launch_grows ha H z))] at hz
  rw [← hz]
  by_cases hit : ∃ j ∈ footprint a.2, a.1 + j = z
  · obtain ⟨j, hj, rfl⟩ := hit
    obtain ⟨c, hc, he⟩ := (Cell.real_row hj (fun b => H (a.1 + b))).1
    refine ⟨c, readers_range hc, ?_⟩
    rw [on_foot ha hj, ← he]
    have hn : 0 ≤ H (a.1 + j) := run_grows hw 0 _
    have hd : H (a.1 + c) ≤ 4 * (depth .output (w.map Prod.fst) (a.1 + c) : ℝ) :=
      flat_depth hw _
    have hq : (weight a.2 j c : ℝ) ≤ 4 := by
      exact_mod_cast ((step_bounds _ _ hj).2.2 c hc).2.2
    linarith only [hn, hd, hq]
  · push Not at hit
    refine ⟨0, by decide, ?_⟩
    rw [off_foot a H z hit, sub_self, zero_div]
    exact (sub_nonpos.mpr zero_le_one).trans (Nat.cast_nonneg _)

/-- Only one depth is needed for each realization. Summing over integer
offsets keeps the factor six even when some sites coincide modulo L. -/
private lemma size_le_depth {μ : Measure Mark} [IsProbabilityMeasure μ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℕ → Letter L} (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (m : ℕ) (x : ZMod L) :
    let J := fun ω => ‖launch (height (Z ω) m) (x, (Z ω m).2) - height (Z ω) m‖
    Integrable J P →
      (∫ ω, J ω ∂P) ≤ 4 * (1 + Real.log 6 + 24 * Real.exp 1 * m / L) := by
  intro J hJ
  let b := 24 * Real.exp 1 * m / L
  let B := Real.log 6 + b
  let E (c : ℤ) (ω : Ω) :=
    Real.exp (depth .output (((List.range m).map (Z ω)).map Prod.fst) (x + c))
  have he (c : ℤ) : Integrable (E c) P ∧ (∫ ω, E c ω ∂P) ≤ Real.exp b := by
    simpa only [E, b, slice, zero_add, List.map_map, comp_def] using
      (count_depth h.anchors .output 0 m (x + c)).2.2
  let S := fun ω => ∑ c ∈ Cell.inputs, E c ω
  have hi : Integrable S P := integrable_finsetSum _ fun c _ => (he c).1
  have hs : (∫ ω, S ω ∂P) ≤ Real.exp B := by
    unfold S B
    rw [integral_finsetSum _ (fun c _ => (he c).1), Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 6)]
    refine (Finset.sum_le_sum (s := Cell.inputs) (fun c _ => (he c).2)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, show Cell.inputs.card = 6 by decide, Nat.cast_ofNat]
  have hb : (∫ ω, J ω / 4 - B ∂P) ≤ ∫ ω, S ω / Real.exp B ∂P := by
    refine integral_mono_ae ((hJ.div_const 4).sub (integrable_const B)) (hi.div_const _) ?_
    filter_upwards [h.fits_ae ha] with ω hw
    have hf := hw (m+1)
    rw [List.range_succ, List.map_append, List.map_singleton] at hf
    obtain ⟨c, hc, hd⟩ := predecessor (hw m) (a := (x, (Z ω m).2)) (fits_snoc hf).2
    have hc' : Real.exp (J ω / 4 - 1) ≤ E c ω := Real.exp_le_exp.mpr hd
    have hsum : E c ω ≤ S ω :=
      Finset.single_le_sum (f := fun i => E i ω) (fun _ _ => (Real.exp_pos _).le) hc
    calc
      _ = J ω / 4 - 1 - B + 1 := by ring
      _ ≤ Real.exp (J ω / 4 - 1 - B) := Real.add_one_le_exp _
      _ ≤ _ := by
        rw [Real.exp_sub]
        exact div_le_div_of_nonneg_right (hc'.trans hsum) (Real.exp_pos B).le
  rw [integral_sub (hJ.div_const _) (integrable_const _), integral_div 4 J,
    integral_const, probReal_univ, one_smul, integral_div _ S] at hb
  have hfinal := hb.trans ((div_le_one (Real.exp_pos B)).mpr hs)
  change (∫ ω, J ω ∂P) ≤ 4 * (1 + Real.log 6 + b)
  unfold B at hfinal
  linarith only [hfinal]

end Insertion

/-- L:insertion-size. Both bounds hold for the same prescribed anchor. -/
theorem insertionSize.{u} : InsertionSize.{u} := by
  intro L _ μ _ ha Ω _ P _ Z h m x
  obtain ⟨hi, ht⟩ := Insertion.size_le_total ha h m x
  exact ⟨hi, le_min ht (Insertion.size_le_depth ha h m x hi)⟩

end TetrominoDeposition.Later
