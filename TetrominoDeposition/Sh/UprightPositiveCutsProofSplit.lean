/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Adapted from Sh.PositiveCuts.Split (SQ2). Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
  {μ ν : Measure X} {μ' ν' : Measure Y} {A B D : ℝ≥0∞}

structure Split (μ ν : Measure X) (A B D : ℝ≥0∞) : Prop where
  finite : IsFiniteMeasure μ
  total : μ univ ≤ A
  piece : ∃ G : Set X, μ Gᶜ ≤ B ∧ μ.restrict G ≤ D • ν

lemma Split.single (h : Split μ ν A B D) {F : Set X} (hf : MeasurableSet F) :
    μ F ≤ B + D * ν F := by
  obtain ⟨G,hg,hd⟩ := h.piece
  have ha : F ⊆ Gᶜ ∪ (F ∩ G) := fun x hx => or_iff_not_imp_left.mpr
    fun h' => ⟨hx,not_not.mp h'⟩
  refine (measure_mono ha).trans ((measure_union_le _ _).trans (add_le_add hg ?_))
  rw [← Measure.restrict_apply hf]
  exact hd F

lemma Split.pair [SFinite ν'] (h : Split μ ν A B D) (h' : Split μ' ν' A B D)
    {F : Set (X × Y)} (hf : MeasurableSet F) :
    μ.prod μ' F ≤ B * A + A * B + D * D * ν.prod ν' F := by
  have := h.finite
  have := h'.finite
  obtain ⟨G,hg,hd⟩ := h.piece
  obtain ⟨G',hg',hd'⟩ := h'.piece
  have ha : F ⊆ ((Gᶜ ×ˢ univ) ∪ (univ ×ˢ G'ᶜ)) ∪ (F ∩ (G ×ˢ G')) := by
    intro x hx
    by_cases ho : x.1 ∈ G
    · by_cases hk : x.2 ∈ G'
      · exact .inr ⟨hx,ho,hk⟩
      · exact .inl (.inr ⟨mem_univ _,hk⟩)
    · exact .inl (.inl ⟨ho,mem_univ _⟩)
  refine (measure_mono ha).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans ?_) ?_))
  · rw [Measure.prod_prod,Measure.prod_prod]
    exact add_le_add (mul_le_mul' hg h'.total) (mul_le_mul' h.total hg')
  · rw [← Measure.restrict_apply hf,← Measure.prod_restrict]
    have hm := Measure.prod_mono hd hd'
    rw [Measure.prod_smul_left,Measure.prod_smul_right,← mul_smul] at hm
    exact hm F

lemma single_cost {n K A : ℝ} (hn : 1 ≤ n) (hk : 0 < K) (ha : 0 < A) :
    ENNReal.ofReal (A*n^(-19 : ℝ)) + ENNReal.ofReal (n^(1/2 : ℝ)) *
      (ENNReal.ofReal (K*n^(-20 : ℝ)) * ENNReal.ofReal (3*n^(6 : ℝ))) ≤
      ENNReal.ofReal ((A+3*K)*n^(-13 : ℝ)) := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show n^(1/2 : ℝ) * (K*n^(-20 : ℝ) * (3*n^(6 : ℝ))) = 3*K*n^(-13.5 : ℝ) by
    rw [show (-13.5 : ℝ) = 1/2 + (-20) + 6 by norm_num, Real.rpow_add hn', Real.rpow_add hn']
    ring, add_mul]
  gcongr <;> norm_num

lemma pair_cost {n K A : ℝ} (hn : 1 ≤ n) (hk : 0 < K) (ha : 0 < A) :
    ENNReal.ofReal (A*n^(-19 : ℝ)) * ENNReal.ofReal (A*n) +
    ENNReal.ofReal (A*n) * ENNReal.ofReal (A*n^(-19 : ℝ)) +
    ENNReal.ofReal (n^(1/2 : ℝ)) * ENNReal.ofReal (n^(1/2 : ℝ)) *
      (ENNReal.ofReal (K*n^(-20 : ℝ)) * ENNReal.ofReal (3*n^(6 : ℝ))^2) ≤
      ENNReal.ofReal ((2*A^2+9*K)*n^(-7 : ℝ)) := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  rw [← ENNReal.ofReal_pow (by positivity)]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show A*n^(-19 : ℝ) * (A*n) + A*n*(A*n^(-19 : ℝ)) = 2*A^2*n^(-18 : ℝ) by
        rw [show (-18 : ℝ) = -19+1 by norm_num,Real.rpow_add hn', Real.rpow_one]; ring,
      show n^(1/2 : ℝ)*n^(1/2 : ℝ)*(K*n^(-20 : ℝ)*(3*n^(6 : ℝ))^2) = 9*K*n^(-7 : ℝ) by
        rw [show (-7 : ℝ) = 1/2+1/2+(-20)+6+6 by norm_num]
        repeat rw [Real.rpow_add hn']
        ring,add_mul]
  gcongr; norm_num

end TetrominoDeposition.Sh.Upright.Refill.First
