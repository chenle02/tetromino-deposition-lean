/-
Le Chen. All columns at a deterministic launch count. Book, Chapter 4.
-/
module

public import TetrominoDeposition.Ring.CountLower

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped Topology

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {Z : Ω → ℕ → Letter L}

lemma peak_limit (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) :
    Tendsto (fun n : ℕ => ∫ ω, peak (height (Z ω) n) / n ∂P)
      atTop (𝓝 (launchSpeed L μ)) := by
  let E (x : ZMod L) (n : ℕ) (ω : Ω) :=
    |height (Z ω) n x / n - launchSpeed L μ|
  have hs : Tendsto (fun n : ℕ => ∑ x, ∫ ω, E x n ω ∂P)
      atTop (𝓝 (∑ _x : ZMod L, (0 : ℝ))) :=
    tendsto_finsetSum _ fun x _ => count_l1 ha h x
  rw [Finset.sum_const_zero] at hs
  refine mean_of_l1 (Y := fun n ω => peak (height (Z ω) n) / n)
    (fun n => (prefix_integrable h n peak).div_const _) ?_
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) hs
  have he (x : ZMod L) (_ : x ∈ Finset.univ) : Integrable (E x n) P :=
    prefix_integrable h n (fun p => |p x / n - launchSpeed L μ|)
  rw [← integral_finsetSum _ he]
  refine integral_mono (prefix_integrable h n (fun p => |peak p / n - launchSpeed L μ|))
    (integrable_finsetSum _ he) fun ω => ?_
  obtain ⟨x,hx⟩ := peak_attained (height (Z ω) n)
  rw [hx]
  exact Finset.single_le_sum (f := fun z => E z n ω)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ x)

lemma count_upper (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) :
    ∀ᵐ ω ∂P, ∀ b : ℝ, b < -launchSpeed L μ →
      ∀ᶠ n : ℕ in atTop, b < -peak (height (Z ω) n) / n := by
  refine all_lower (Y := fun n ω => -peak (height (Z ω) n) / n) ?_
  intro b hb
  obtain ⟨T,ht,he⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((peak_limit ha h).neg.eventually (lt_mem_nhds hb))).exists
  have he' : b * T < ∫ ω, -peak (height (Z ω) T) ∂P := by
    rw [integral_neg,← lt_div_iff₀ (Nat.cast_pos.mpr ht),neg_div,← integral_div]
    exact he
  exact eventual_above (X := fun n ω => -peak (height (Z ω) n))
    (fun n => (prefix_integrable h n peak).neg)
    (fun n θ => prefix_integrable h n (fun p => Real.exp (θ * -peak p)))
    (peak_submul ha h) ht he'

theorem count_limit (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) :
    ColumnsLimit P (fun n ω => height (Z ω) n) (fun n => (n : ℝ)) (launchSpeed L μ) := by
  refine ⟨?_,fun x => ⟨fun n => (prefix_integrable h n (fun p => p x)).div_const _,
    count_l1 ha h x⟩⟩
  filter_upwards [ae_all_iff.mpr (count_lower ha h),count_upper ha h] with ω hl hu x
  refine tendsto_order.mpr ⟨hl x,fun a ha' => ?_⟩
  filter_upwards [hu (-a) (neg_lt_neg ha')] with n hn
  rw [neg_div,neg_lt_neg_iff] at hn
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (le_peak _ x) (Nat.cast_nonneg n)) hn

end TetrominoDeposition.Ring
