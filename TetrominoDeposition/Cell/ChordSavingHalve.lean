/-
Le Chen. One strict chord gives a smaller fluctuation power. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RootOrder

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace ChordSaving

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ → ℝ} {F : Ω → ℝ} {S m b q κ ε x : ℝ}

lemma small_level (hB : Controlled B ε) (he : ε ≤ 1/2) (hr : B S = S)
    (hx : 0 < x) (hl : x ≤ S/5) : 2*x ≤ B x := by
  have hk : 4 ≤ S/x := (le_div_iff₀ hx).mpr (by linarith only [hl,hx])
  have hp : 0 < S/x := by linarith only [hk]
  have hg := hB.growth x (S/x) hx (by linarith only [hk])
  rw [div_mul_cancel₀ S hx.ne',hr] at hg
  have hb := zero_lt_one.trans_le (hB.lower x hx)
  have hh := hg.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hk]) he) hb.le)
  rw [← Real.sqrt_eq_rpow] at hh
  have hq : 2 ≤ √(S/x) := Real.le_sqrt_of_sq_le (by linarith only [hk])
  have hm : √(S/x)*(√(S/x)*x) = S := by
    rw [← mul_assoc,Real.mul_self_sqrt hp.le,div_mul_cancel₀ S hx.ne']
  have hc := le_of_mul_le_mul_left (hm.trans_le hh) (by linarith only [hq])
  exact (mul_le_mul_of_nonneg_right hq hx.le).trans hc

/-- A tail about the mean and a small bias give half of the envelope
about the drift. -/
lemma halve (hB : Controlled B ε) (he : ε ≤ 1/2) (hr : B S = S)
    (hq : 0 < q) (hκ : κ ≤ 1/4) (hd : |m-b| ≤ S/10)
    (ht : ∀ x : ℝ, 0 < x → x*(P.real {ω | x < |F ω-m|})^(1/q)/B x ≤ κ) (hx : 0 < x) :
    P.real {ω | x < |F ω-b|} ≤ (B x/2/x)^q := by
  have hb := zero_lt_one.trans_le (hB.lower x hx)
  rcases le_total x (S/5) with hl|hl
  · refine measureReal_le_one.trans (Real.one_le_rpow ?_ hq.le)
    rw [le_div_iff₀ hx]
    linarith only [small_level hB he hr hx hl]
  have hu : {ω | x < |F ω-b|} ⊆ {ω | x/2 < |F ω-m|} := fun ω h => by
    change x < |F ω-b| at h
    change x/2 < |F ω-m|
    linarith only [h,hl,hd,abs_sub_le (F ω) m b]
  let p := P.real {ω | x/2 < |F ω-m|}
  have hn : 0 ≤ p := measureReal_nonneg
  have hh := (div_le_iff₀ (zero_lt_one.trans_le (hB.lower (x/2) (half_pos hx)))).mp
    (ht (x/2) (half_pos hx))
  have hh' : p^(1/q) ≤ B x/2/x := by
    rw [le_div_iff₀ hx]
    have h₁ := mul_le_mul_of_nonneg_right hκ
      (zero_le_one.trans (hB.lower (x/2) (half_pos hx)))
    linarith only [hh,h₁,hB.mono (x/2) x (half_pos hx) (half_le_self hx.le)]
  refine (measureReal_mono hu).trans ?_
  calc
    p = (p^(1/q))^q := by rw [← Real.rpow_mul hn,one_div_mul_cancel hq.ne',Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hn _) hh' hq.le

end ChordSaving

end TetrominoDeposition.Cell
