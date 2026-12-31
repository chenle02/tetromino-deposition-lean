/-
T:line-variance. Expected exponential at a covered site, given the anchor and the mark.
Book, Chapter 12.
-/
module

public import TetrominoDeposition.LineVariance.MeanSlopeCatalogue
public import TetrominoDeposition.Graphical.Inputs

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set
open scoped Classical

namespace TetrominoDeposition.LineVariance.MeanSlope

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {θ : ℝ} {g : Mark} {j : ℤ}

omit [NeZero L] in
lemma fits (hL : 9 ≤ L) (g : Mark) : Landing.width g < L :=
  lt_of_le_of_lt (catalogueCost g).2.1 (by omega)

lemma letters (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ] :
    IID (Measure.infinitePi fun _ : ℕ => letterLaw L μ) (letterLaw L μ) id :=
  ⟨measurable_id, iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id),
    fun i => (eval_preserving (letterLaw L μ) i).hasLaw⟩

/-- Translation acts on the entire prefix, with no symmetry of the mark law. -/
lemma column_eq (hL : 9 ≤ L) (μ : Measure Mark) [IsProbabilityMeasure μ]
    (n : ℕ) (θ : ℝ) (x y : ZMod L) :
    laplace L μ θ (fun h => h x) n = laplace L μ θ (fun h => h y) n := by
  have hz := letters L μ
  have ha : Admissible L μ := ⟨by omega, fun g _ => fits hL g⟩
  have hr := (statistics_fixed (wordDynamics ha.1) ha hz n).2.1 (x - y)
  have hd := hr.comp (u := fun h : Surface L => Real.exp (θ * h y))
    ((measurable_const.mul (measurable_pi_apply y)).exp)
  refine (prefix_integral hz n (fun h => Real.exp (θ * h x))).symm.trans
    (Eq.trans ?_ (prefix_integral hz n (fun h => Real.exp (θ * h y))))
  simpa only [comp_def, rotate, add_sub_cancel] using hd.integral_eq

private lemma weight_upper (hj : j ∈ footprint g) (c : ℤ) :
    (weight g j c : ℝ) ≤ 5 - (Landing.width g : ℝ) := by
  have ht := (catalogueCost g).2.2.2.2.1 j hj
  have hw := (catalogueCost g).2.1
  have hh : weight g j c ≤ 5 - (Landing.width g : ℤ) := by
    unfold weight
    omega
  exact_mod_cast hh

omit [NeZero L] in
/-- Bound the winning entry by the sum of all old reader exponentials.
The common multiplier depends on the width only. -/
private lemma row_exp (hL : 9 ≤ L) (h0 : 0 ≤ θ) (hθ : θ ≤ 1 / 4)
    (a : ZMod L) (hj : j ∈ footprint g) (h : Surface L) :
    Real.exp (θ * launch h (a,g) (a + j)) ≤
      Real.exp ((5 - (Landing.width g : ℝ)) / 4) *
        ∑ c ∈ readers g, Real.exp (θ * h (a + c)) := by
  rw [on_foot (a := (a,g)) (fits hL g) hj]
  obtain ⟨c, hc, he⟩ := (Cell.real_row hj (fun d => h (a + d))).1
  rw [← he]
  have hw : (0 : ℝ) ≤ 5 - (Landing.width g : ℝ) := by
    have : (Landing.width g : ℝ) ≤ 4 := by exact_mod_cast (catalogueCost g).2.1
    linarith
  have hb := (mul_le_mul_of_nonneg_left (weight_upper hj c) h0).trans
    (mul_le_mul_of_nonneg_right hθ hw)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun d : ℤ => Real.exp (θ * h (a+d))) (fun _ _ => (Real.exp_pos _).le) hc)
    (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  dsimp only
  linarith

omit [NeZero L] in
private lemma vertical_row (hL : 9 ≤ L) (hv : ¬ Cell.interacting g)
    (a : ZMod L) (hj : j ∈ footprint g) (h : Surface L) :
    launch h (a,g) (a + j) = h (a+j) + ((piece g.1).card : ℝ) := by
  rw [on_foot (a := (a,g)) (fits hL g) hj]
  obtain ⟨hr, hw⟩ := (vertical_data g hv).2.2 j hj
  obtain ⟨c, hc, he⟩ := (Cell.real_row hj (fun d => h (a + d))).1
  have ec : c = j := Finset.mem_singleton.mp (hr ▸ show c ∈ readers g from hc)
  subst c
  simpa only [hw, Int.cast_natCast] using he.symm

/-- The old word is averaged while the last letter is held fixed. -/
def after (L : ℕ) [NeZero L] (μ : Measure Mark) (θ : ℝ) (n : ℕ) (x : ZMod L)
    (b : Letter L) : ℝ :=
  laplace L μ θ (fun h => launch h b x) n

lemma column_nonneg (L : ℕ) [NeZero L] (μ : Measure Mark) (n : ℕ) (θ : ℝ) (x : ZMod L) :
    0 ≤ laplace L μ θ (fun h => h x) n :=
  integral_nonneg fun _ => (Real.exp_pos _).le

private lemma interacting_cover (hL : 9 ≤ L)
    (hθ : |θ| = Real.sqrt (interactionMass μ) / 4) (n : ℕ) (a : ZMod L)
    (hj : j ∈ footprint g) :
    after L μ θ n (a+j) (a,g) ≤
      (1 + 15/2) * laplace L μ θ (fun h => h (a+j)) n := by
  let M := laplace L μ θ (fun h => h (a+j)) n
  have hm : 0 ≤ M := column_nonneg L μ n θ (a+j)
  rcases le_total θ 0 with hn | hp
  · refine le_trans (b := M) ?_ (le_mul_of_one_le_left hm (by norm_num))
    refine integral_mono Integrable.of_finite Integrable.of_finite fun u => ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (launch_grows (a := (a,g)) (fits hL g) _ (a+j)) hn)
  let C := Real.exp ((5 - (Landing.width g : ℝ)) / 4)
  have ht := (le_abs_self θ).trans (tilt_bounds hθ).1
  calc
    _ ≤ ∫ u, C * ∑ c ∈ readers g, Real.exp (θ * run (List.ofFn u) 0 (a + c)) ∂wordLaw L μ n :=
      integral_mono Integrable.of_finite Integrable.of_finite fun _ => row_exp hL hp ht a hj _
    _ = C * ((readers g).card * M) := by
      rw [integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
      congr 1
      calc
        _ = ∑ _c ∈ readers g, M := Finset.sum_congr rfl fun c _ =>
          column_eq hL μ n θ (a+c) (a+j)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 + 15/2) * M := by
      rw [← mul_assoc, mul_comm C]
      apply mul_le_mul_of_nonneg_right _ hm
      have hcard : ((readers g).card : ℝ) ≤ (Landing.width g : ℝ) + 2 := by
        exact_mod_cast (catalogueCost g).2.2.2.1
      refine (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans ?_
      linarith only [(catalogueCost g).2.2.2.2.2]

/-- Relative change at one covering anchor. The noninteracting branch
can be negative for a negative tilt. -/
def costAt (μ : Measure Mark) (θ : ℝ) (g : Mark) : ℝ :=
  if Cell.interacting g then 15/2 else θ * ((piece g.1).card : ℝ) + interactionMass μ

lemma covered (hL : 9 ≤ L) (hθ : |θ| = Real.sqrt (interactionMass μ) / 4)
    (n : ℕ) (a : ZMod L) (hj : j ∈ footprint g) :
    after L μ θ n (a+j) (a,g) ≤
      (1 + costAt μ θ g) * laplace L μ θ (fun h => h (a+j)) n := by
  by_cases hg : Cell.interacting g
  · rw [costAt, ite_eq_left hg]
    exact interacting_cover hL hθ n a hj
  have h4 : ((piece g.1).card : ℝ) ≤ 4 := by exact_mod_cast (vertical_data g hg).2.1
  rw [costAt, ite_eq_right hg]
  unfold after laplace
  rw [← integral_const_mul]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun u => ?_
  dsimp only
  rw [vertical_row hL hg a hj, mul_add, Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_right (vertical_exp hθ (by positivity) h4) (Real.exp_pos _).le

end TetrominoDeposition.LineVariance.MeanSlope
