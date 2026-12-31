/-
Le Chen. The additive doubling estimate from the normalized comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.DoubleCurvatureTarget

@[expose] public section
noncomputable section

open Filter MeasureTheory

namespace TetrominoDeposition.Endgame

namespace Doubling

lemma radius_error {D : NNReal} {R b : ℕ → ℝ} {K : ℕ → ℕ → ℝ}
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (hs : Scale b) (hg : GaussCov D R b K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, 1 ≤ b n ∧
      ∀ m : ℕ, m = n ∨ m = 2*n →
        |(D:ℝ)^2 * R m - K m (radius b ε n)| ≤ C * (n:ℝ)^(-δ) * b n^3 := by
  obtain ⟨A,hA,hs⟩ := hs
  have ha : 0 < A := by linarith
  let M := δ / ε
  have hM : 0 < M := div_pos hd he
  obtain ⟨C,hC,hg⟩ := hg M hM
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  obtain ⟨S,hS⟩ := eventually_atTop.mp hs
  obtain ⟨T,hT⟩ := exists_nat_ge ((A^2)^(1/ε))
  refine ⟨C * (A^2)^M * A^3, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop S, eventually_ge_atTop N, eventually_ge_atTop T,
    eventually_ge_atTop 1] with n hSn hNn hTn hn1
  have hn := hS n hSn
  refine ⟨hn.1, ?_⟩
  intro m hm
  have hmn : n ≤ m := by rcases hm with rfl|rfl <;> omega
  have hb := (hS m (hSn.trans hmn)).1
  have hba : b m ≤ A * b n := by
    rcases hm with rfl|rfl
    · nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hn.1)]
    · exact hn.2
  have ht : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have ht0 : 0 < (n:ℝ) := by linarith
  have hb0 : 0 < b m := by linarith
  have hc : (n:ℝ)^ε * b n^2 ≤ (radius b ε n : ℝ) := Nat.le_ceil _
  have hr : (n:ℝ)^ε / A^2 ≤ (radius b ε n : ℝ) / b m^2 := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ ≤ ((n:ℝ)^ε / A^2) * (A*b n)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0.le hba _) (by positivity)
      _ = (n:ℝ)^ε * b n^2 := by field_simp
      _ ≤ _ := hc
  have hr0 : 0 < (n:ℝ)^ε / A^2 := by positivity
  have hp : ((radius b ε n : ℝ) / b m^2)^(-M) ≤ (A^2)^M * (n:ℝ)^(-δ) := by
    calc
      _ ≤ ((n:ℝ)^ε / A^2)^(-M) :=
        Real.rpow_le_rpow_of_nonpos hr0 hr (neg_nonpos.mpr hM.le)
      _ = _ := by
        rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul ht0.le,
          Real.rpow_neg (by positivity : 0 ≤ A^2), div_inv_eq_mul, mul_comm]
        congr 2
        dsimp [M]
        field_simp
  have htn : (T:ℝ) ≤ n := by exact_mod_cast hTn
  have hAε : A^2 ≤ (n:ℝ)^ε := by
    have hh := Real.rpow_le_rpow (by positivity) (hT.trans htn) he.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel he.ne', Real.rpow_one] at hh
    exact hh
  have hw : b m^2 ≤ (radius b ε n : ℝ) := by
    calc
      _ ≤ (A*b n)^2 := pow_le_pow_left₀ hb0.le hba _
      _ = A^2 * b n^2 := by ring
      _ ≤ (n:ℝ)^ε * b n^2 := mul_le_mul_of_nonneg_right hAε (sq_nonneg _)
      _ ≤ _ := hc
  refine (hN m (hNn.trans hmn) _ hw).trans ?_
  calc
    _ ≤ C * (A*b n)^3 * ((A^2)^M * (n:ℝ)^(-δ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0.le hba _) hC.le)
        hp (Real.rpow_nonneg (by positivity) _) ((mul_nonneg hC.le (pow_nonneg (mul_nonneg ha.le (by linarith [hn.1])) _)))
    _ = _ := by ring

end Doubling

/-- The conditional comparison yields the additive hypothesis of DyadicOrder. -/
theorem doubleCurvature : DoubleCurvature := by
  intro D ε e hD he hee R B K b r hs hg P Q _ _ U V hcomp hP hQ hf hfar
  let δ := e - 5*ε
  have hd : 0 < δ := sub_pos.mpr hee
  obtain ⟨G,hG,hg⟩ := Doubling.radius_error he hd hs hg
  obtain ⟨C,hC,hcomp⟩ := hcomp
  obtain ⟨A,hA,hP⟩ := hP δ hd
  obtain ⟨J,hJ,hQ⟩ := hQ δ hd
  obtain ⟨F,hF,hfar⟩ := hfar δ hd
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  refine ⟨δ,(3*G+C+A+J+F)/(D:ℝ)^2, by positivity, by positivity, ?_⟩
  filter_upwards [hg,hcomp,hP,hQ,hf,hfar] with n hGₙ hCₙ hAₙ hJₙ hfₙ hFₙ
  have hr : r n = Doubling.radius b ε n := rfl
  rw [hr] at hfₙ hFₙ
  let w := (n:ℝ)^(-δ)
  have hw : 0 ≤ w := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hb : 1 ≤ b n^3 := one_le_pow₀ hGₙ.1
  have lift (L x : ℝ) (hL : 0 ≤ L) (hx : |x| ≤ L*w) : |x| ≤ L*w*b n^3 := by
    exact hx.trans (le_mul_of_one_le_right (mul_nonneg hL hw) hb)
  have h₁ := abs_le.mp (hGₙ.2 n (Or.inl rfl))
  have h₂ := abs_le.mp (hGₙ.2 (2*n) (Or.inr rfl))
  have h₃ := abs_le.mp (lift A _ hA.le hAₙ)
  have h₄ := abs_le.mp (lift J _ hJ.le hJₙ)
  have h₅ := abs_le.mp (lift F _ hF.le hFₙ)
  have h₆ := hCₙ.2
  rw [show 5*ε-e = -δ by dsimp [δ]; ring] at h₆
  have hc := mul_le_mul_of_nonneg_right h₆ (by linarith : 0 ≤ b n^3)
  have hc' := hc
  nth_rw 1 [← abs_of_nonneg (by linarith : 0 ≤ b n^3)] at hc'
  rw [← abs_mul] at hc'
  have h₆' := abs_le.mp hc'
  have hd2 : 0 < (D:ℝ)^2 := by positivity
  have hh : |(D:ℝ)^2 * (R (2*n) - 2*R n)| ≤ (3*G+C+A+J+F)*w*b n^3 := by
    rw [abs_le]
    dsimp [w] at *
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,
      h₅.1,h₅.2,h₆'.1,h₆'.2,hfₙ]
  rw [abs_mul, abs_of_pos hd2] at hh
  change |R (2*n) - 2*R n| ≤ (3*G+C+A+J+F)/(D:ℝ)^2*w*b n^3
  calc
    _ ≤ ((3*G+C+A+J+F)*w*b n^3) / (D:ℝ)^2 :=
      (le_div_iff₀ hd2).2 (by simpa only [mul_comm |R (2*n) - 2*R n|] using hh)
    _ = _ := by ring

end TetrominoDeposition.Endgame
