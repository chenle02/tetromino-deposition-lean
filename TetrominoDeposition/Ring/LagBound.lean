/-
Le Chen. Bounding a covariance by the probability of no intervening reset. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.LagSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y R : Ω → ℝ}

/-- R is the independent comparison increment. The event D contains
all discrepancies between the two increments up to null sets. -/
lemma covariance_reset (hx : MemLp X 2 P) (hy : MemLp Y 2 P) (hr : MemLp R 2 P)
    (hi : IndepFun X R P) (bx : ∀ᵐ ω ∂P, 0 ≤ X ω ∧ X ω ≤ 4)
    (by' : ∀ᵐ ω ∂P, 0 ≤ Y ω ∧ Y ω ≤ 4) (br : ∀ᵐ ω ∂P, 0 ≤ R ω ∧ R ω ≤ 4)
    {D : Set Ω} (md : MeasurableSet D) (he : ∀ᵐ ω ∂P, ω ∉ D → Y ω = R ω) :
    |covariance X Y P| ≤ 16 * P.real D := by
  let a := ∫ ω, X ω ∂P
  let U := fun ω => X ω - a
  have hu : MemLp U 2 P := hx.sub (memLp_const a)
  have ix := hx.integrable one_le_two
  have eu : (∫ ω, U ω ∂P) = 0 := by
    unfold U
    rw [integral_sub ix (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self _
  have ha : a ≤ 4 := (integral_mono_ae ix (integrable_const (4:ℝ))
    (bx.mono fun _ h => h.2)).trans_eq (by rw [integral_const,probReal_univ,one_smul])
  have ha' : 0 ≤ a := integral_nonneg_of_ae (bx.mono fun _ h => h.1)
  have eq : covariance X Y P = ∫ ω, U ω * (Y ω - R ω) ∂P := by
    have eq' : covariance U (Y-R) P = covariance X (Y-R) P :=
      covariance_sub_const_left ix a
    rw [covariance_eq_sub hu (hy.sub hr),eu,zero_mul,sub_zero,
      covariance_sub_right hx hy hr,hi.covariance_eq_zero hx hr,sub_zero] at eq'
    exact eq'.symm
  have iu : Integrable (fun ω => U ω * (Y ω - R ω)) P := hu.integrable_mul (hy.sub hr)
  rw [eq]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_ae iu.abs ((integrable_const (16:ℝ)).indicator md) ?_).trans_eq ?_)
  · filter_upwards [bx,by',br,he] with ω h₁ h₂ h₃ heq
    change |U ω * (Y ω - R ω)| ≤ D.indicator (fun _ => (16:ℝ)) ω
    by_cases h : ω ∈ D
    · rw [indicator_of_mem h,abs_mul]
      have b₁ : |U ω| ≤ 4 := by unfold U; rw [abs_le]; constructor <;> linarith
      have b₂ : |Y ω - R ω| ≤ 4 := by rw [abs_le]; constructor <;> linarith
      exact (mul_le_mul b₁ b₂ (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    · rw [indicator_of_notMem h,heq h,sub_self,mul_zero,abs_zero]
  · rw [integral_indicator_const _ md,smul_eq_mul,mul_comm]

end TetrominoDeposition.Ring
