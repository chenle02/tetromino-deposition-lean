/- Le Chen. X1b. Absolute and signed finite sums on both sides of insertion. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.Jump

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open MeasureTheory Exchange Exchange.PriceIdentity
open scoped ENNReal NNReal
namespace Change
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T : Time} {A B : Sources} {a d : ℝ}

lemma signed (v : ℝ) : (ENNReal.ofReal v).toReal - (ENNReal.ofReal (-v)).toReal = v := by
  rcases le_total 0 v with h|h
  · rw [ENNReal.toReal_ofReal h,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]
    simp
  rw [ENNReal.ofReal_of_nonpos h,ENNReal.toReal_ofReal (neg_nonneg.mpr h)]
  simp

lemma on_rings {n : Counts} (hn : good n) (T : Time) (f : Observe.Stamp → ℝ)
    (hf : {p : ℤ × Time | p.2 ≤ T ∧ ring n p.1 p.2 ∧ f (n,p.2) ≠ 0}.Finite) :
    (actual f T n 1).toReal - (actual f T n (-1)).toReal =
      ∑' j : ℤ, ∑' t : {t : Time // t ≤ T ∧ ring n j t}, f (n,t) := by
  let J := (hf.image Prod.fst).toFinset
  let R (j : ℤ) := {t : Time // t ≤ T ∧ ring n j t}
  let (j : ℤ) : Fintype (R j) := (hn.1 j).2.2.2.1 T |>.fintype
  have off (j) (hj : j ∉ J) (t : R j) : f (n,t) = 0 := by
    by_contra h
    exact hj ((hf.image Prod.fst).mem_toFinset.mpr ⟨(j,t),⟨t.2.1,t.2.2,h⟩,rfl⟩)
  have sum (σ : ℝ) : (actual f T n σ).toReal =
      ∑ j ∈ J, ∑ t : R j, (ENNReal.ofReal (σ*f (n,t))).toReal := by
    unfold actual
    rw [tsum_eq_sum (s := J) (fun j hj => by simp [show ∀ t : {t : Time // t ≤ T ∧ ring n j t}, f (n,t) = 0 from off j hj])]
    simp only [tsum_fintype]
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun j _ =>
      ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top
  rw [sum,sum,← Finset.sum_sub_distrib,tsum_eq_sum (s := J) (fun j hj => by simp [show ∀ t : {t : Time // t ≤ T ∧ ring n j t}, f (n,t) = 0 from off j hj])]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_sub_distrib,tsum_fintype]
  exact Finset.sum_congr rfl fun t _ => by simp only [one_mul,neg_one_mul,signed]

lemma on_sites {D : Rows} (h : Balance D) (b : ℝ) :
    (proposed D b 1).toReal - (proposed D b (-1)).toReal = generator D b ∧
    (∀ σ : ℝ, |σ| = 1 → proposed D b σ ≤ ENNReal.ofReal (absoluteCost D b)) ∧
    |suffixSum D b| + |prefixSum D b| ≤ absoluteCost D b := by
  obtain ⟨J,hJ⟩ := h.1
  have hl (j) (hj : j ∉ J) := (hJ b j hj).1
  have hr (j) (hj : j ∉ J) := (hJ b j hj).2.1
  have sum (σ : ℝ) : proposed D b σ =
      ∑ j ∈ J, ENNReal.ofReal (σ*step D b j) :=
    tsum_eq_sum fun j hj => by simp [step,hl j hj,hr j hj]
  have es : suffixSum D b = ∑ j ∈ J, (last D b j - base D b) :=
    tsum_eq_sum fun j hj => sub_eq_zero.mpr (hl j hj)
  have ep : prefixSum D b = ∑ j ∈ J, (first D b j - base D b) :=
    tsum_eq_sum fun j hj => sub_eq_zero.mpr (hr j hj)
  have ec : absoluteCost D b = |base D b| +
      (∑ j ∈ J, |last D b j - base D b|) + ∑ j ∈ J, |first D b j - base D b| := by
    unfold absoluteCost
    rw [tsum_eq_sum (s := J) (fun j hj => by simp [hl j hj]),
        tsum_eq_sum (s := J) (fun j hj => by simp [hr j hj])]
  refine ⟨?_,?_,?_⟩
  · change _ = suffixSum D b - prefixSum D b
    rw [sum,sum,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),es,ep,
      ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [one_mul,neg_one_mul,signed,step]; ring
  · intro σ he
    rw [sum,ec]
    calc
      _ ≤ ∑ j ∈ J, ENNReal.ofReal (|last D b j - base D b| + |first D b j - base D b|) := by
        refine Finset.sum_le_sum fun j _ => ENNReal.ofReal_le_ofReal ?_
        apply (le_abs_self _).trans
        rw [abs_mul,he,one_mul,step]
        simpa only [abs_sub_comm (base D b)] using abs_sub_le (last D b j) (base D b) (first D b j)
      _ ≤ _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_add_distrib]
        exact ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg (base D b)])
  rw [es,ep,ec]
  apply (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans
  exact add_le_add_left (le_add_of_nonneg_left (abs_nonneg _)) _

end Change

end TetrominoDeposition.Sh.Vacancy
