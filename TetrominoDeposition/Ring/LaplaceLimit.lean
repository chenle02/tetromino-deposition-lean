/-
Le Chen. A lower bound from a single block and a Laplace inequality. Book, Chapter 4.
-/
module

public import TetrominoDeposition.Cell.ChernoffSlope
public import Mathlib.Analysis.Subadditive
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Ring

/-- Apply the first Borel–Cantelli lemma on each arithmetic progression.
The same argument handles heights and negatives of flat maxima. -/
lemma eventual_above {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (_hi : ∀ n, Integrable (X n) P)
    (he : ∀ n θ, Integrable (fun ω => Real.exp (θ * X n ω)) P)
    (hm : ∀ θ : ℝ, θ < 0 → Submultiplicative (fun n => mgf (X n) P θ))
    {b : ℝ} {T : ℕ} (ht : 0 < T) (hb : b*T < ∫ ω, X T ω ∂P) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, b < X n ω / n := by
  obtain ⟨θ,hθ,hgap⟩ := Cell.lower_slope (he T) hb
  let u (n : ℕ) := Real.exp (-θ * (b*n)) * mgf (X n) P θ
  have hu : Submultiplicative u := by
    intro n m
    unfold u
    rw [Nat.cast_add, mul_add, mul_add, Real.exp_add]
    refine (mul_le_mul_of_nonneg_left (hm θ hθ n m)
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq ?_
    ac_rfl
  have hn : 0 ≤ u T := mul_nonneg (Real.exp_pos _).le mgf_nonneg
  have hq : u T < 1 := by
    unfold u
    rw [← Real.exp_log (mgf_pos (he T θ)), ← Real.exp_add, Real.exp_lt_one_iff,
      neg_mul, add_comm, ← sub_eq_add_neg]
    exact sub_neg.mpr hgap
  let E (n : ℕ) := {ω | X n ω ≤ b*n}
  have bound (n : ℕ) : P.real (E n) ≤ u n :=
    measure_le_le_exp_mul_mgf (b*n) hθ.le (he n θ)
  have hs (r : ℕ) : Summable (fun k : ℕ => P.real (E (T*k+r))) := by
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun k => ?_)
      ((summable_geometric_of_lt_one hn hq).mul_right (u r))
    refine (bound (T*k+r)).trans ?_
    rw [Nat.mul_comm T k]
    exact hu.apply_mul_add_le k T r hn
  have hr (r : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ω ∉ E (T*k+r) := by
    refine ae_eventually_notMem (s := fun k => E (T*k+r)) ?_
    simpa only [ofReal_measureReal (measure_ne_top P _)] using (hs r).tsum_ofReal_ne_top
  filter_upwards [ae_all_iff.mpr hr] with ω hω
  have hg : ∀ᶠ n : ℕ in atTop, ω ∉ E n :=
    Eventually.atTop_of_arithmetic ht.ne' fun r _ => hω r
  filter_upwards [hg, eventually_gt_atTop (0 : ℕ)] with n hgood hp
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hp)).mpr (lt_of_not_ge hgood)

end TetrominoDeposition.Ring
