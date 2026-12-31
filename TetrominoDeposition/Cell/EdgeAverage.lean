/-
Le Chen. Two ages and the mean size of a bond on the line. Book, Chapters 8, 12 and 14. Uses
L:exchange-starts (Chapter 10).
-/
module

public import TetrominoDeposition.Cell.RandomIndexSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def variationSum (k : ℕ) (d : ℤ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico (-(k:ℤ)) k, d i

lemma variation_meas (k : ℕ) : Measurable (variationSum k) := by
  unfold variationSum
  fun_prop

omit [IsProbabilityMeasure P] in
lemma variation_mean {D : Ω → ℤ → ℝ} {c : ℝ}
    (hi : ∀ i, Integrable (fun ω => D ω i) P)
    (he : ∀ i, (∫ ω, D ω i ∂P) = c) (k : ℕ) :
    Integrable (variationSum k ∘ D) P ∧
      (∫ ω, (variationSum k ∘ D) ω ∂P) = 2 * k * c := by
  simp only [comp_def,variationSum]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [he,Finset.sum_const,Int.card_Ico,nsmul_eq_mul]
  rw [show ((k:ℤ) - -(k:ℤ)).toNat = 2*k by omega]
  push_cast
  rfl

lemma average_bound {D E : Ω → ℤ → ℝ} {c d L : ℝ}
    (hi : ∀ i, Integrable (fun ω => D ω i) P)
    (hd : ∀ i, (∫ ω, D ω i ∂P) = d) (hn : ∀ ω i, 0 ≤ D ω i)
    (hj : ∀ i, Integrable (fun ω => E ω i) P)
    (hc : ∀ i, (∫ ω, E ω i ∂P) = c) (hp : ∀ ω i, 0 ≤ E ω i)
    (h : ∀ k : ℕ, ∃ R : Ω → ℕ, Measurable R ∧ IndepFun R E P ∧
      Integrable (fun ω => (R ω : ℝ)) P ∧ (∫ ω, (R ω:ℝ) ∂P) ≤ L ∧
      ∀ᵐ ω ∂P, variationSum k (D ω) ≤ variationSum (k+R ω) (E ω)) :
    d ≤ c := by
  have pos : 0 ≤ c := (integral_nonneg (μ:=P) fun ω => hp ω 0).trans_eq (hc 0)
  by_contra! hlt
  obtain ⟨k,hk⟩ := exists_nat_gt (L*c/(d-c))
  have hh := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hk
  obtain ⟨R,mr,ind,hr,hR,ha⟩ := h k
  let C := fun i : ℕ => 2 * ((k:ℝ) + i) * c
  have hm : Integrable (C ∘ R) P := (((integrable_const _).add hr).const_mul _).mul_const _
  obtain ⟨hx,ex⟩ := variation_mean hi hd k
  have hg := random_index_sum hx (fun ω => by simp only [comp_apply,variationSum]; exact Finset.sum_nonneg fun i _ => hn ω i) mr
    (Y:=fun i => variationSum (k+i) ∘ E)
    (fun i => ind.comp measurable_id (variation_meas _))
    (fun i => (variation_mean hj hc _).1)
    (fun i ω => by simp only [comp_apply,variationSum]; exact Finset.sum_nonneg fun j _ => hp ω j)
    hm (fun i => by unfold C; positivity)
    (fun i => le_of_eq (by simpa [C] using (variation_mean hj hc (k+i)).2)) ha
  rw [ex] at hg
  unfold C at hg
  rw [integral_mul_const,integral_const_mul,integral_add (integrable_const _) hr,
    integral_const,probReal_univ,one_smul] at hg
  linarith [mul_le_mul_of_nonneg_right hR pos]

end TetrominoDeposition.Cell
