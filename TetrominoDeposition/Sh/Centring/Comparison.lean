/-
Le Chen. P:sh-chord. The K2b estimates in physical time, uniform over a bounded tilt
interval. Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.CentringTarget
public import TetrominoDeposition.Sh.EnvelopeProof
public import TetrominoDeposition.Sh.Speed.ComparisonProof

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Centring

open Graphical Cell Cell.Chord

universe w

variable {μ : Measure Mark} [IsProbabilityMeasure μ] {A s t x : ℝ}

lemma rescale_min (hA : 1 ≤ A) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≤ A*t) (hx : 0 ≤ x) :
    min (x^2/(1+t)) x ≤ A * min (x^2/(1+s)) x := by
  have ha := zero_le_one.trans hA
  rw [mul_min_of_nonneg _ _ ha]
  refine min_le_min ?_ (le_mul_of_one_le_left hx hA)
  rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left
    (show 1+s ≤ A*(1+t) by linarith only [hA,hst]) (sq_nonneg x)]

/-- Only the upper and lower bounds on the clock conversion enter the constants.
No uniformity in the law as its chord clock goes to zero is needed. -/
lemma comparison (hμ : 0 < chordClock μ) {U : ℝ} (hU : 0 ≤ U) :
    ∃ D C c : ℝ, 0 < D ∧ 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
        ∀ (u : ℝ), |u| ≤ U → ∀ (z : ℤ) (t : Time),
          let X := scoreFromZero N B .output u z t
          let m := ∫ ω, X ω ∂P
          Integrable X P ∧
          0 ≤ (t:ℝ)*velocity P N B u - m ∧
          (t:ℝ)*velocity P N B u - m ≤ D*biasScale t ∧
          ∀ x : ℝ, 0 ≤ x → P.real {ω | x ≤ |X ω - m|} ≤
            C*Real.exp (-(c*min (x^2/(1+(t:ℝ))) x)) := by
  obtain ⟨C,c,hC,hc,test⟩ := Speed.comparison.{w} μ hμ U hU
  let A := max 1 (chordClock μ)
  have hA : 1 ≤ A := le_max_left _ _
  have ha := zero_lt_one.trans_le hA
  have hlog := Real.log_nonneg hA
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨C*Real.sqrt (A*(1 + Real.log A / Real.log 2)), C, c/A,
    by positivity, hC, by positivity, ?_⟩
  intro Ω _ P _ N B h u hu z t
  let s := chordClock μ * (t:ℝ)
  have hs : 0 ≤ s := mul_nonneg hμ.le t.2
  have hst : s ≤ A*(t:ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) t.2
  have htime : chordTime μ s = t := by
    rw [chordTime, show s / chordClock μ = (t:ℝ) from mul_div_cancel_left₀ _ hμ.ne']
    simp
  have hv : s * chordSpeed μ P N B u = (t:ℝ)*velocity P N B u := by
    unfold s chordSpeed
    field_simp
  have hX : chordScore μ N B s u z = scoreFromZero N B .output u z t := by
    ext ω
    rw [chordScore, htime]
  have hc₀ := test Ω P N B h s hs u hu z
  dsimp only at hc₀
  rw [hv,hX] at hc₀
  obtain ⟨hi,hlo,hhi,htail⟩ := hc₀
  refine ⟨hi,hlo,hhi.trans ?_,?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Speed.bias_rescale (t := ⟨s,hs⟩) hA t.2 hst) hC.le
  intro y hy
  apply (htail y hy).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Real.exp_le_exp, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ ha]
  exact (mul_le_mul_of_nonneg_left (rescale_min hA hs t.2 hst hy) hc.le).trans_eq (by ring)

end TetrominoDeposition.Sh.Link.Centring
