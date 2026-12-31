/-
Le Chen. L:mix-a61: the age s of the panels, at which the width is the
width at the age r divided by a given number q. It solves the equation of the scale, so the
continuity of the scale is not needed. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.PowerRatioTarget
public import TetrominoDeposition.Mix.ScaleTarget
import TetrominoDeposition.Mix.Interior.Setting
import TetrominoDeposition.Mix.Interior.Shape
import TetrominoDeposition.Speed.StrictSpeedClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.SharedLaunch

open Ages (Diagram)

universe v

/-- From some age r on, common to all fractions, there is an age s ≥ T with A² = q A_s², and
q s ≤ r. -/
theorem panel_age (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v}) (T : ℝ) {q : ℝ}
    (hq : 1 < q) : ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A : ℝ),
      r₀ ≤ r → IsScale X r A →
        ∃ s B : ℝ, T ≤ s ∧ 0 < s ∧ IsScale X s B ∧ A = Real.sqrt q * B ∧ q * s ≤ r := by
  have hl := Interior.large_scale hs
  obtain ⟨_,_,s₀,-,-,h1,hs⟩ := hs
  obtain ⟨_,_,_,t₀,-,-,-,-,-,hr⟩ := hr
  set t := max s₀ (max t₀ T) with ht
  have ht1 : 1 ≤ t := h1.trans (le_max_left _ _)
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hq1 : 1 < Real.sqrt q := by rwa [Real.lt_sqrt zero_le_one,one_pow]
  have hq2 : 0 < Real.sqrt q := zero_lt_one.trans hq1
  obtain ⟨r₀,hr₀,hl⟩ := hl (Real.sqrt q * (Real.sqrt t + 1))
  refine ⟨r₀,hr₀,fun S _ X r A hrr hA => ?_⟩
  set B := A / Real.sqrt q with hB
  have hAB : A = Real.sqrt q * B := (mul_div_cancel₀ _ hq2.ne').symm
  have hB1 : Real.sqrt t + 1 ≤ B := by
    have := hl S X r A hrr hA
    rw [hAB] at this
    exact le_of_mul_le_mul_left this hq2
  have hB' : 1 ≤ B := le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hB1
  have hB₀ : 0 < B := zero_lt_one.trans_le hB'
  have hg : 0 < X.speed (1/B) - X.speed 0 :=
    sub_pos.2 (Speed.speed_gain X (one_div_pos.2 hB₀))
  set s := B / (X.speed (1/B) - X.speed 0) with hsdef
  have hs₀ : 0 < s := div_pos hB₀ hg
  have hsB : IsScale X s B := ⟨hB',div_mul_cancel₀ _ hg.ne'⟩
  have hts : t ≤ s := by
    by_contra! hn
    obtain ⟨⟨C,hC,-⟩,hb⟩ := hs S X t (le_max_left _ _)
    have h2 := Interior.scale_grows hs₀.le hn.le hsB hC
    linarith [(hb C hC).2]
  have hsr : s ≤ r := by
    by_contra! hn
    have h2 := Interior.scale_grows ((zero_le_one.trans hr₀).trans hrr) hn.le hA hsB
    rw [hAB] at h2
    nlinarith
  refine ⟨s,B,(((le_max_right _ _).trans (le_max_right _ _))).trans hts,hs₀,hsB,hAB,?_⟩
  have h3 := (hr S X s r B A (((le_max_left _ _).trans (le_max_right _ _)).trans hts) hsr
    hsB hA).2.2
  rw [hAB,mul_div_cancel_right₀ _ hB₀.ne'] at h3
  have h4 : q ≤ r / s := (Real.sqrt_le_sqrt_iff
    (div_nonneg (hs₀.le.trans hsr) hs₀.le)).1 h3
  exact (le_div_iff₀ hs₀).1 h4

end TetrominoDeposition.Mix.SharedLaunch
