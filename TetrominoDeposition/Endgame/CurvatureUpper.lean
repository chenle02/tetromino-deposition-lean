/-
Le Chen. Pass from the covariance increments to the upper estimate at width B². Book, Chapter
16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureDyadic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {D : LocalData Ω} {ν : Gaussian.Law} {d : ℝ≥0}

/-- Keep the same response and the same full gain at every radius. -/
def CovLimit (P : Measure Ω) (D : LocalData Ω) (ν : Gaussian.Law) (d : ℝ≥0) : Prop :=
  ∀ t : ℕ, Tendsto (D.gainCov P ν t) atTop (𝓝 ((d : ℝ)^2 * D.response P ν t))

def CovSteps (P : Measure Ω) (D : LocalData Ω) (ν : Gaussian.Law) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, D.width t ≤ r →
    |D.gainCov P ν t (2*r) - D.gainCov P ν t r| ≤
      C * D.B t * r * ((r : ℝ) / D.width t) ^ (-M)

def CovBound (P : Measure Ω) (D : LocalData Ω) (ν : Gaussian.Law) (d : ℝ≥0) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, D.width t ≤ r →
    |(d : ℝ)^2 * D.response P ν t - D.gainCov P ν t r| ≤
      C * D.B t ^ 3 * ((r : ℝ) / D.width t) ^ (-M)

lemma covariance_bound (hs : Scales D) (hl : CovLimit P D ν d) (hi : CovSteps P D ν) :
    CovBound P D ν d := by
  obtain ⟨_, _, hB⟩ := hs
  intro M hM
  obtain ⟨C, hC, ht⟩ := hi (M+2) (by positivity)
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [hB, ht] with t hb h
  exact sum_doublings (zero_lt_one.trans_le hb.1) hM hC (hl t) h

lemma ceiling_upper {A C B v R : ℝ} {K : ℕ → ℝ} (hv : 0 < v)
    (hA : 0 < A) (hC : 0 < C) (hB : 1 ≤ B)
    (hk : ∀ r : ℕ, B^2 ≤ (r : ℝ) → |K r| ≤ A * B * r)
    (he : ∀ r : ℕ, B^2 ≤ (r : ℝ) →
      |v^2 * R - K r| ≤ C * B^3 * ((r : ℝ) / B^2) ^ (-(1:ℝ))) :
    R ≤ ((2*A+C) / v^2) * B^3 := by
  let r := ⌈B^2⌉₊
  have hb := one_le_pow₀ hB (n := 2)
  have hr : B^2 ≤ (r : ℝ) := Nat.le_ceil _
  have hr' : (r : ℝ) ≤ 2*B^2 := by
    linarith only [hb, show (r : ℝ) < B^2 + 1 from Nat.ceil_lt_add_one (sq_nonneg B)]
  have hB' := zero_lt_one.trans_le hB
  have hp : ((r : ℝ) / B^2) ^ (-(1:ℝ)) ≤ 1 := by
    rw [Real.rpow_neg_one]
    exact inv_le_one_of_one_le₀ ((one_le_div (by positivity)).mpr hr)
  have h₁ := (le_abs_self _).trans ((hk r hr).trans
    (mul_le_mul_of_nonneg_left hr' (by positivity)))
  have h₂ := (le_abs_self _).trans ((he r hr).trans
    (mul_le_mul_of_nonneg_left hp (by positivity)))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [h₁, h₂]

lemma response_upper (hd : 0 < d) (hs : Scales D) (he : CovBound P D ν d)
    (hk : ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, D.width t ≤ r →
      |D.gainCov P ν t r| ≤ A * D.B t * r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, D.response P ν t ≤ C * D.B t ^ 3 := by
  obtain ⟨_, _, hB⟩ := hs
  obtain ⟨A, hA, ha⟩ := hk
  obtain ⟨C, hC, hc⟩ := he 1 zero_lt_one
  refine ⟨(2*A+C)/(d : ℝ)^2, by positivity, ?_⟩
  filter_upwards [hB, ha, hc] with t hb a c
  exact ceiling_upper (K := D.gainCov P ν t) (by exact_mod_cast hd : 0 < (d : ℝ))
    hA hC hb.1 a c

end TetrominoDeposition.Endgame.Curvature
