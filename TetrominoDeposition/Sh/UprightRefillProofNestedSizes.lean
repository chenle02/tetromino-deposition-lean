/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Nested tests. Adapted from Sh.Refill.NestedSizes
(SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofReplacement

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Box
open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

variable {g : ℝ → ℝ} {S : Scales}

lemma shrink_both (hs : S.Physical g) {K : ℝ} (hk : 1 ≤ K) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ s r, S.t₀ ≤ s → H*s ≤ r →
      K*S.B s ≤ S.B r ∧ K*S.W s ≤ S.W r := by
  obtain ⟨H,hH⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop hs.a_pos).eventually_ge_atTop (K*S.R))
  refine ⟨max 1 H,le_max_left _ _,fun s r ht h => ?_⟩
  have h₀ := hs.t₀_pos.trans_le ht
  have hr : s ≤ r := (le_mul_of_one_le_left h₀.le (le_max_left 1 H)).trans h
  have hu := hH (r/s) ((le_max_right _ _).trans ((le_div_iff₀ h₀).mpr h))
  have hB := hs.pos _ h₀
  have hv : K*S.B s ≤ S.B r := by
    apply le_of_mul_le_mul_left _ hs.R_pos
    calc S.R * (K*S.B s) = K*S.R*S.B s := by ring
         _ ≤ _ := (mul_le_mul_of_nonneg_right hu hB.le).trans (hs.lowerRatio ht hr)
  have hK : 0 < K := by linarith
  refine ⟨hv,?_⟩
  change K*(S.B s)^2 ≤ (S.B r)^2
  calc K*(S.B s)^2 ≤ K^2*(S.B s)^2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
       _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hv 2

/-- Choose the separation factor after both tolerances and the
replacement constants. It works uniformly over all pairs of radii. -/
lemma separation_gain (hs : S.Physical g) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (D C₆ C₇ : ℝ) :
    ∃ H : ℝ, 1000 ≤ H ∧ ∀ s r, S.t₀ ≤ s → H*s ≤ r →
      1000*s ≤ r ∧ 8*s ≤ δ*r ∧ C₆*S.B s ≤ γ*S.B r ∧ C₇*S.W s ≤ S.W r ∧
        (D+1)*S.W s ≤ S.W r := by
  let K := max 1 (max (C₆/γ) (max C₇ (D+1)))
  obtain ⟨H,_,hh⟩ := shrink_both hs (show 1 ≤ K from le_max_left _ _)
  refine ⟨max 1000 (max (8/δ) H),le_max_left _ _,fun s r ht h => ?_⟩
  have h₀ := hs.t₀_pos.trans_le ht
  rw [max_mul_of_nonneg _ _ h₀.le,max_mul_of_nonneg _ _ h₀.le,max_le_iff,max_le_iff] at h
  obtain ⟨ha,hb⟩ := hh _ _ ht h.2.2
  have hk : max (C₆/γ) (max C₇ (D+1)) ≤ K := le_max_right _ _
  rw [max_le_iff,max_le_iff] at hk
  refine ⟨h.1,?_,?_,(mul_le_mul_of_nonneg_right hk.2.1 (hs.W_pos h₀).le).trans hb,
    (mul_le_mul_of_nonneg_right hk.2.2 (hs.W_pos h₀).le).trans hb⟩
  · rw [div_mul_eq_mul_div] at h
    exact (div_le_iff₀' hδ).mp h.2.1
  · apply (div_le_iff₀' hγ).mp
    rw [← div_mul_eq_mul_div]
    exact (mul_le_mul_of_nonneg_right hk.1 (hs.pos _ h₀).le).trans ha

/-- The same rounded origin at two scales. The inner and outer
spatial coordinates may differ by both rounding errors. -/
lemma cylinder_subset {Q R : Box} {o : Cut}
    (h₁ : |o.1-Q.b.1| ≤ Q.r/8) (h₂ : |o.1-R.b.1| ≤ R.r/8)
    (h₃ : |(o.2:ℝ)-Q.b.2| ≤ Q.W) (h₄ : |(o.2:ℝ)-R.b.2| ≤ R.W)
    (hD : 30 ≤ Q.D) (hW : 0 < Q.W) (hr : 0 < R.r)
    (ht : 1000*R.r ≤ Q.r) (hw : (R.D+1)*R.W ≤ Q.W)
    {t : ℝ} {x : ℤ} (hi : R.inside 0 t x) :
    Q.inside 0 t x := by
  have ht' := abs_le.mp hi.1
  have h₅ := abs_le.mp h₁
  have h₆ := abs_le.mp h₂
  refine ⟨abs_le.mpr (by constructor <;> linarith),?_⟩
  rw [abs_sub_comm] at h₄
  linarith [hi.2,abs_sub_le (x:ℝ) R.b.2 (o.2:ℝ),abs_sub_le (x:ℝ) o.2 (Q.b.2:ℝ),
    mul_le_mul_of_nonneg_right hD hW.le]

end TetrominoDeposition.Sh.Upright.Refill.Box
