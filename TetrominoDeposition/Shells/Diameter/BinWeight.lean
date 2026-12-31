/-
Le Chen. Sum the displacement weights of arbitrary finite families of bin lists. Book,
Chapter 16.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Shells.Diameter

def binWeight (τ C K : ℝ) (z : ℤ) : ℝ :=
  Real.exp (-τ*(K+|(z:ℝ)|/8))*C

private lemma bin_weight_one {τ C : ℝ} (hτ : 0 < τ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : Finset ℤ, ∑ z ∈ s, binWeight τ C K z ≤ Real.exp (-1) := by
  let w (z : ℤ) := Real.exp (|(z:ℝ)| * (-(τ/8)))
  have hw : Summable w := by
    have hh := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr (by positivity : 0 < τ/8))
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa only [w,Int.cast_neg,abs_neg,Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hh
  let L := C * ∑' z : ℤ, w z
  have hL : 0 ≤ L := mul_nonneg hC.le (tsum_nonneg fun _ => (Real.exp_pos _).le)
  let K := (1+L)/τ
  have hK : 0 < K := by unfold K; positivity
  have he (z : ℤ) : binWeight τ C K z = Real.exp (-τ*K)*(C*w z) := by
    unfold binWeight w
    rw [mul_comm C,← mul_assoc,← Real.exp_add]
    congr 2
    ring
  refine ⟨K,hK,fun s => ?_⟩
  have hs : C*(∑ z ∈ s, w z) ≤ L := mul_le_mul_of_nonneg_left
    (hw.sum_le_tsum s fun _ _ => (Real.exp_pos _).le) hC.le
  simp_rw [he]
  rw [← Finset.mul_sum,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hs.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp L))) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,neg_mul,show τ*K = 1+L from mul_div_cancel₀ _ hτ.ne']
  congr 1
  ring

lemma bin_weight {τ C : ℝ} (hτ : 0 < τ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) (s : Finset (Fin m → ℤ)),
      (∑ d ∈ s, ∏ j, binWeight τ C K (d j)) ≤ Real.exp (-(m:ℝ)) := by
  obtain ⟨K,hK,hw⟩ := bin_weight_one hτ hC
  refine ⟨K,hK,fun m s => ?_⟩
  let F := s.biUnion (fun d => Finset.univ.image d)
  have hs : s ⊆ Fintype.piFinset (fun _ : Fin m => F) := by
    intro d hd
    exact Fintype.mem_piFinset.mpr fun j =>
      Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_image_of_mem d (Finset.mem_univ j)⟩
  have hn (z : ℤ) : 0 ≤ binWeight τ C K z := mul_nonneg (Real.exp_pos _).le hC.le
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => hn _)).trans ?_
  rw [← Finset.sum_pow']
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun z _ => hn z) (hw F) m).trans_eq ?_
  rw [← Real.exp_natCast_mul,mul_neg_one]

end TetrominoDeposition.Shells.Diameter
