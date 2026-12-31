/-
Le Chen. The running envelope over all real ages up to a fixed horizon. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreInput
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {a c C u θ T r : ℝ}

lemma fluct_nonneg (X : Diagram Ω) (r u : ℝ) : 0 ≤ X.fluct r u :=
  integral_nonneg fun _ => abs_nonneg _

private lemma envelope_continuous (hs : X.ScoreBounds a c C) (hu : |u| ≤ a) (hT : 1 ≤ T) :
    ContinuousOn (fun r => (1 + X.fluct r u) * (T/r)^θ) (Icc 1 T) := by
  have hc := (hs.1 u (hu.trans (le_add_of_nonneg_right zero_le_one))).2.1
  have hf : ContinuousOn (fun r => X.fluct r u) (Icc 1 T) :=
    hc.mono fun _ hr => zero_le_one.trans hr.1
  have hd : ContinuousOn (fun r => T / r) (Icc 1 T) :=
    continuousOn_const.div₀ (continuousOn_id' _) fun _ hr => (zero_lt_one.trans_le hr.1).ne'
  exact (continuousOn_const.add hf).mul (hd.rpow_const fun _ hr =>
    Or.inl (div_pos (zero_lt_one.trans_le hT) (zero_lt_one.trans_le hr.1)).ne')

lemma le_envelope (hs : X.ScoreBounds a c C) (hu : |u| ≤ a) (hr : r ∈ Icc 1 T) :
    (1 + X.fluct r u) * (T/r)^θ ≤ X.envelope u θ T :=
  (envelope_continuous hs hu (hr.1.trans hr.2)).le_sSup_image_Icc hr

lemma envelope_attained (hs : X.ScoreBounds a c C) (hu : |u| ≤ a) (hT : 1 ≤ T) :
    ∃ r ∈ Icc 1 T, X.envelope u θ T = (1 + X.fluct r u) * (T/r)^θ :=
  isCompact_Icc.exists_sSup_image_eq (nonempty_Icc.mpr hT) (envelope_continuous hs hu hT)

lemma envelope_lower (hs : X.ScoreBounds a c C) (hu : |u| ≤ a) (hT : 1 ≤ T) :
    T^θ ≤ X.envelope u θ T := by
  have h := le_envelope (θ := θ) hs hu (left_mem_Icc.mpr hT)
  rw [div_one] at h
  exact (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hT) θ)
    (le_add_of_nonneg_right (X.fluct_nonneg 1 u))).trans h

lemma envelope_pos (hs : X.ScoreBounds a c C) (hu : |u| ≤ a) (hT : 1 ≤ T) :
    0 < X.envelope u θ T :=
  (Real.rpow_pos_of_pos (zero_lt_one.trans_le hT) θ).trans_le (envelope_lower hs hu hT)

lemma envelope_upper (hs : X.ScoreBounds a c C) (hu : |u| ≤ a) (hT : 1 ≤ T)
    (hθ : θ < 1/4) : X.envelope u θ T ≤ (1+C) * Real.sqrt T := by
  obtain ⟨r,hr,he⟩ := envelope_attained (θ := θ) hs hu hT
  have hr₀ := zero_lt_one.trans_le hr.1
  have hf := ((hs.1 u (hu.trans (le_add_of_nonneg_right zero_le_one))).1 r hr₀.le).2.2
  have hb : 1 + X.fluct r u ≤ (1+C) * Real.sqrt r := by
    rw [add_mul, one_mul]
    exact add_le_add (Real.one_le_sqrt.mpr hr.1) hf
  have hp : (T/r)^θ ≤ Real.sqrt (T/r) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hr₀).mpr hr.2) (by linarith only [hθ])
  rw [he]
  refine (mul_le_mul_of_nonneg_left hp (add_nonneg zero_le_one (X.fluct_nonneg r u))).trans ?_
  refine (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_assoc, ← Real.sqrt_mul hr₀.le, mul_div_cancel₀ _ hr₀.ne']

end TetrominoDeposition.Ages.Diagram
