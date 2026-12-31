/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RangeTests

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {F : Finset ℝ}

/-- Move the displacement towards the supporting line. This lets a
test at level one control even an error much larger than h. -/
lemma short_gain (hs : supportedAt v b ν) (hL : 0 ≤ L) (hZ : Z ≤ L) (he : 0 ≤ e) (hh : 0 < h)
    (hg : tiltGain v b w Z Y ≤ e) :
    tiltGain v b w L (ν*L+(Y-ν*Z)/(1+2*e/h)) < 1*h-h/4 := by
  let D := 1+2*e/h
  have hd : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hp := zero_lt_one.trans_le hd
  let B := v w-v b-ν*(w-b)
  have hn : 0 ≤ B := by unfold B; linarith only [hs w]
  have h₁ : (w-b)*(Y-ν*Z) ≤ e+Z*B := by
    unfold tiltGain at hg
    unfold B
    linarith only [hg]
  have h₂ : Z*B ≤ L*B*D := (mul_le_mul_of_nonneg_right hZ hn).trans
    (le_mul_of_one_le_right (mul_nonneg hL hn) hd)
  have h₃ : h*D = h+2*e := by unfold D; field_simp
  have h₄ : (w-b)*((Y-ν*Z)/D) < 1*h-h/4+L*B := by
    rw [← mul_div_assoc,div_lt_iff₀ hp]
    linarith only [h₁,h₂,h₃,hh,he]
  unfold B at h₄
  change tiltGain v b w L (ν*L+(Y-ν*Z)/D) < _
  unfold tiltGain
  linarith only [h₄]

lemma short_range (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hb : |b| < a) (hL : 0 < L) (hh : 0 < h) (hr : 1 ≤ R)
    (hs : supportedAt v b ν) (ht : RangeTests v a b L h R F) (hZ : Z ≤ L) (he : 0 ≤ e)
    (hg : ∀ w ∈ F, tiltGain v b w Z Y ≤ e) :
    |Y-ν*Z| ≤ (1+2*e/h)*width v a L b h := by
  have h₁ := ht.detect 1 le_rfl (by simpa using (one_le_pow₀ hr : 1 ≤ R^4))
    (ν*L+(Y-ν*Z)/(1+2*e/h))
  rw [Nat.cast_one] at h₁
  have h₂ := h₁ fun w hw => short_gain hs hL.le hZ he hh (hg w hw)
  rw [one_mul] at h₂
  have hm := supported_mem hs hL.le hh.le a
  have hi := width_pair hv hf hb hL hh hm h₂
  have hj := width_pair hv hf hb hL hh h₂ hm
  rw [mul_comm (1+2*e/h),← div_le_iff₀ (by positivity : 0 < 1+2*e/h),
    ← show |(Y-ν*Z)/(1+2*e/h)| = |Y-ν*Z|/(1+2*e/h) by
      rw [abs_div,abs_of_pos (by positivity : 0 < 1+2*e/h)]]
  exact abs_le.mpr ⟨by linarith only [hj],by linarith only [hi]⟩

end Chord

end TetrominoDeposition.Cell
