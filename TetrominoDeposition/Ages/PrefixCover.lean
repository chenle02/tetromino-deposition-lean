/-
Le Chen. Sum the uniform prefix estimate over both sides of the origin. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.StickyClock
public import TetrominoDeposition.Ages.TransferConeCover
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

lemma prefix_cover {k K : ℝ} (hk : 0 < k) (hK : 0 < K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
      {t B l : ℝ}, 0 < l → 0 < B →
      (∀ (F : Finset ℤ) (y : ℤ), (∀ i ∈ F, |(i:ℝ)-y| ≤ B/l) → ∀ z : ℝ, 1 ≤ z →
        X.law.real {ω | ∃ s ∈ Icc 0 t, ∃ i ∈ F,
          K*z*B < X.score 0 s 0 i ω-s*X.speed 0} ≤ K*Real.exp (-k*z)) →
      ∀ z : ℝ, 1 ≤ z → X.law.real {ω | ∃ s ∈ Icc 0 t, ∃ i : ℤ,
        C*z*B + l*|(i:ℝ)|/8 < X.score 0 s 0 i ω-s*X.speed 0} ≤ C*Real.exp (-c*z) := by
  let g (j : ℕ) := Real.exp (j*(-(k/(8*K))))
  have hg : Summable g := Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos (by positivity))
  let C := max K (2*K*∑' j, g j)
  have hC : K ≤ C := le_max_left _ _
  refine ⟨k,C,hk,hK.trans_le hC,?_⟩
  intro Ω _ X t B l hl hB h z hz
  let E (i : ℤ) (ω : Ω) := ∃ s ∈ Icc 0 t,
    C*z*B + l*|(i:ℝ)|/8 < X.score 0 s 0 i ω-s*X.speed 0
  have he (j : ℕ) (F : Finset ℤ) (hF : ∀ x ∈ F, ∀ y ∈ F, (x:ℝ)-y ≤ B/l)
      (hd : ∀ i ∈ F, (j:ℝ)*(B/l) ≤ |(i:ℝ)-0|) :
      X.law.real {ω | ∃ i ∈ F, E i ω} ≤ K*Real.exp (-k*z)*g j := by
    have hm : ∃ y : ℤ, ∀ i ∈ F, |(i:ℝ)-y| ≤ B/l := by
      by_cases hn : F.Nonempty
      · obtain ⟨y,hy⟩ := hn
        exact ⟨y,fun i hi => abs_sub_le_iff.mpr ⟨hF i hi y hy,hF y hy i hi⟩⟩
      exact ⟨0,fun i hi => (hn ⟨i,hi⟩).elim⟩
    obtain ⟨y,hy⟩ := hm
    have hz' : 1 ≤ z + j/(8*K) := hz.trans (le_add_of_nonneg_right (by positivity))
    refine (measureReal_mono ?_).trans ((h F y hy _ hz').trans_eq ?_)
    · rintro ω ⟨i,hi,s,hs,hx⟩
      refine ⟨s,hs,i,hi,lt_of_le_of_lt ?_ hx⟩
      have hj := hd i hi
      rw [sub_zero,← mul_div_assoc,div_le_iff₀' hl] at hj
      rw [show K*(z+j/(8*K))*B = K*z*B+j*B/8 by field_simp]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hz)) hB.le)
        (div_le_div_of_nonneg_right hj (by positivity))
    unfold g
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  refine (measureReal_mono ?_).trans
    ((transfer_cone_cover (div_pos hB hl) 0 E (hg.mul_left (K*Real.exp (-k*z))) he).trans ?_)
  · rintro ω ⟨s,hs,i,hi⟩
    exact ⟨i,s,hs,hi⟩
  rw [tsum_mul_left,show 2*(K*Real.exp (-k*z)*(∑' j, g j)) =
    2*K*(∑' j, g j)*Real.exp (-k*z) by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end TetrominoDeposition.Ages.Diagram
