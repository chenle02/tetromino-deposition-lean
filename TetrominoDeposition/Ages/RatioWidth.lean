/-
Le Chen. Ratios for the flat envelope, width and cutoff across horizons. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Envelope
public import TetrominoDeposition.Ages.RatioIterate
public import TetrominoDeposition.Ages.RatioWidthOrder
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

universe v

lemma ratio_width_lower {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
    {a c C u t T : ℝ} (hs : X.ScoreBounds a c C) (hu : |u| ≤ a)
    (ht : 1 ≤ t) (hT : t ≤ T) (θ : ℝ) :
    (T/t)^θ ≤ X.envelope u θ T / X.envelope u θ t := by
  have ht₀ := zero_lt_one.trans_le ht
  have hT₀ := ht₀.trans_le hT
  obtain ⟨r,hr,he⟩ := envelope_attained (θ := θ) hs hu ht
  have hr₀ := zero_lt_one.trans_le hr.1
  rw [le_div_iff₀ (envelope_pos hs hu ht),he,mul_left_comm,
    ← Real.mul_rpow (div_nonneg hT₀.le ht₀.le) (div_nonneg ht₀.le hr₀.le),
    div_mul_div_cancel₀ ht₀.ne']
  exact le_envelope hs hu ⟨hr.1,hr.2.trans hT⟩

lemma ratio_width {cap a K R : ℝ} (hK : 1 ≤ K) (hR : 2 ≤ R)
    (hc : 0 < cap) (ha : 0 < a) (c C M γ : ℝ) :
    ∃ ζ A b B : ℝ, 0 < ζ ∧ 1 < A ∧ 0 < b ∧ 0 < B ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω},
      X.ScoreBounds a c C → X.SpeedInput a γ M →
      (∀ t T : ℝ, 1 ≤ t → t ≤ T →
        X.envelope 0 (1/8) T ≤ K*(T/t)*X.envelope 0 (1/8) t) →
      (∀ t : ℝ, 1 ≤ t →
        X.envelope 0 (1/8) (R*t) ≤ R*X.envelope 0 (1/8) t/2) →
      X.FlatRatios cap ζ A b B := by
  obtain ⟨ζ,A,hζ,hA,hb⟩ := ratio_iterate hK hR
  have hB : 1 ≤ 2*K := by linarith only [hK]
  refine ⟨ζ,A,1,2*K,hζ,hA,zero_lt_one,zero_lt_one.trans_le hB,?_⟩
  intro Ω _ X hs hv hlin hstep t ht T hT
  have hu : |(0:ℝ)| ≤ a := (abs_zero (α := ℝ)).le.trans ha.le
  have ht₀ := zero_lt_one.trans_le ht
  have hT₀ := ht₀.trans_le hT
  have hE := envelope_pos (θ := 1/8) hs hu ht
  have hD := envelope_pos (θ := 1/8) hs hu (ht.trans hT)
  have hlow := ratio_width_lower hs hu ht hT (1/8)
  obtain ⟨hhigh,hlong⟩ := hb (X.envelope 0 (1/8)) hlin hstep t T ht hT hE
  have hbase := (one_le_div ht₀).mpr hT
  have hp : (T/t)^((1:ℝ)/8) ≤ T/t :=
    (Real.rpow_le_rpow_of_exponent_le hbase (show (1:ℝ)/8 ≤ 1 by norm_num)).trans_eq
      (Real.rpow_one _)
  have hlin' := (div_le_iff₀ hE).mpr (hlin t T ht hT)
  have hd := hlin'.trans (mul_le_mul_of_nonneg_right
    (show K ≤ 2*K by linarith only [hK]) (div_pos hT₀ ht₀).le)
  obtain ⟨hw,hw',hh,hh'⟩ := ratio_width_cutoffs hv hc 0 hT₀ ht₀ hD hE hB hd
  exact ⟨hlow,hhigh,(one_mul _).le.trans ((le_min hlow hp).trans hw),
    hw',hh,fun h => hh' (hlong h)⟩

end TetrominoDeposition.Ages.Diagram
