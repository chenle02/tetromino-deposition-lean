/-
Le Chen. The large-width cutoff and distance allowed in a single time piece. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.ChooseLevel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Passages

open Graphical Lift Confined Box Returns

variable {B : ℝ → ℝ} {t₀ a b R T S : ℝ} {L j : ℕ}

/-- First choose the time grid. Then enlarge the width so every match
gives enough time for that grid and leaves room to round to sites. -/
lemma width_cutoff (hr : firstRatios B t₀ a R) (j : ℕ) :
    ∃ L₀ : ℕ, 6 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L:ℝ) →
      (2:ℝ)^j ≤ L ∧ 4^j ≤ T/2 := by
  let t := max t₀ (2*4^j)
  obtain ⟨m,hm⟩ := exists_nat_gt ((B t)^2)
  refine ⟨max 6 (max (2^j) m),le_max_left _ _,?_⟩
  intro L hL T hT hA
  obtain ⟨hk,hm'⟩ := max_le_iff.mp (max_le_iff.mp hL).2
  refine ⟨by exact_mod_cast hk,?_⟩
  have hlt : t < T := by
    by_contra! ht
    have he := (pow_le_pow_left₀ (hr.2.2.2.1 T hT).le
      (hr.2.2.2.2.1 hT (show t₀ ≤ t from le_max_left _ _) ht) 2)
    exact hm.not_ge (((Nat.cast_le.mpr hm').trans_eq hA.symm).trans he)
  linarith only [(show 2*4^j ≤ t from le_max_right _ _).trans hlt.le]

lemma route_width (hr : firstRatios B t₀ a R) (hb : 0 < b)
    (hub : ∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b)
    (hT : t₀ ≤ T) (hA : (B T)^2 = (L:ℝ)) (hs : T/2 ≤ S) (hs' : S ≤ T)
    (hl : t₀ ≤ S/2^j) (hk : (2:ℝ)^j ≤ L)
    (hg : 2*(R*(2*(2:ℝ)^j)^b)^2 ≤ 2^j) :
    let w := B (S/2^j)
    (L:ℝ) ≤ 2^(j+1)*w^2 ∧ 2*(L:ℝ)/2^j + 1 ≤ 2*w^2 := by
  intro w
  have ht := zero_lt_one.trans_le (hr.1.trans hT)
  have hpos : 0 < S := (half_pos ht).trans_le hs
  have hpow : (1:ℝ) ≤ 2^j := one_le_pow₀ one_le_two
  have hst := (div_le_self hpos.le hpow).trans hs'
  have hw : 0 < w := hr.2.2.2.1 _ hl
  have hrat : T/(S/2^j) ≤ 2*(2:ℝ)^j := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_assoc,mul_div_cancel₀ _ (by positivity)]
    linarith only [hs]
  constructor
  · have hcmp := (hr.2.2.2.2.2 _ _ hl hst).2
    have h := pow_le_pow_left₀ (hr.2.2.2.1 _ hT).le ((div_le_iff₀ hw).mp hcmp) 2
    rw [hA,mul_pow,Real.sq_sqrt (by positivity)] at h
    rw [pow_succ']
    exact h.trans (mul_le_mul_of_nonneg_right hrat (sq_nonneg w))
  · have hcmp := (hub _ _ hl hst).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hrat hb.le) (zero_le_one.trans hr.2.2.1))
    have h := pow_le_pow_left₀ (hr.2.2.2.1 _ hT).le ((div_le_iff₀ hw).mp hcmp) 2
    rw [hA,mul_pow] at h
    have h2 : 2*(L:ℝ)/2^j ≤ w^2 := by
      rw [div_le_iff₀ (by positivity),mul_comm (w^2)]
      exact (mul_le_mul_of_nonneg_left h zero_le_two).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hg (sq_nonneg w))
    have h1 := (one_le_div (by positivity : (0:ℝ) < 2^j)).mpr hk
    rw [mul_div_assoc] at h2 ⊢
    linarith only [h2,h1]

end TetrominoDeposition.Ring.Passages
