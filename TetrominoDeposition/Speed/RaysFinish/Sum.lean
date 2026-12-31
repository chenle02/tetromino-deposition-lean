/-
Le Chen. Sum the slab estimates and retain only the variation needed for following. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysFinish.Box
public import TetrominoDeposition.Speed.RaysAssembly.Target

@[expose] public section
noncomputable section

open MeasureTheory Finset
namespace TetrominoDeposition.Speed.RaysFinish

variable {k : ℕ} {d h W C ρ : ℝ}

def adjust (C h : ℝ) := max C (4*(C+1)/h)

lemma variation {q : Fin k → ℝ} {z : ℕ → ℝ} (hk : 1 ≤ k) (hd : 0 < d)
    (hh : 0 < h) (hw : 1 ≤ W) (t : ℝ)
    (hl : -(C*W*d) ≤ (∑ i, q i) - k*t)
    (hc : ∀ i : Fin k, q i - t + h/4 * (|z (i.val+1) - z i.val| * d) ≤ d * (1/k:ℝ)) :
    (∑ i ∈ range (k-1), |z (i+1)-z i|) ≤ adjust C h * W := by
  let g := fun i : ℕ => |z (i+1)-z i|
  have hsum : (∑ i : Fin k, (q i - t + h/4 * (g i.val * d))) ≤
      ∑ _i : Fin k, d * (1/k:ℝ) := sum_le_sum fun i _ => hc i
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
      sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,
      show (k:ℝ)*(d*(1/k:ℝ)) = d by field_simp] at hsum
  have hg : (∑ i ∈ range (k-1), g i) ≤ ∑ i : Fin k, g i.val := by
    rw [Fin.sum_univ_eq_sum_range]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => abs_nonneg _
  refine hg.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_max_right C (4*(C+1)/h)) (zero_le_one.trans hw)))
  rw [div_mul_eq_mul_div,le_div_iff₀ hh]
  apply le_of_mul_le_mul_right _ hd
  linarith only [hsum,hl,le_mul_of_one_le_left hd.le hw]

lemma sum_follow {q b : Fin k → ℝ} (hd : 0 < d)
    (hw : 1 ≤ W) (t : ℝ) (hl : -(C*W*d) ≤ (∑ i, q i) - k*t)
    (hc : ∀ i : Fin k, q i - t ≤ d * b i) :
    -(adjust C h * W) ≤ ∑ i, b i := by
  have hsum := sum_le_sum (s := univ) fun i _ => hc i
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at hsum
  apply le_of_mul_le_mul_right _ hd
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show C ≤ adjust C h from le_max_left _ _) (zero_le_one.trans hw)) hd.le
  linarith only [ha,hl,hsum]

lemma close_centre {T ν : ℝ} (hd : 0 < d) (p : ℕ → ℤ) (i : ℕ) (j : ℤ)
    (he : |pos ν T d p i - ρ*j| ≤ ρ) :
    |(p i:ℝ) - i*T*ν - ρ*j*d| ≤ ρ*d := by
  have hl := mul_le_mul_of_nonneg_right he hd.le
  have e : |pos ν T d p i - ρ*j| * d = |(p i:ℝ) - i*T*ν - ρ*j*d| := by
    rw [show |pos ν T d p i - ρ*j| * d = |(pos ν T d p i - ρ*j)*d| by
      rw [abs_mul,abs_of_pos hd],sub_mul,pos,div_mul_cancel₀ _ hd.ne']
  exact e ▸ hl

end TetrominoDeposition.Speed.RaysFinish
