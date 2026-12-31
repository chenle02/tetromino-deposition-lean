/-
Le Chen. T4 of the short route: the point tails from the two one-sided tails. The upper tail
is `upper_tail`; the lower tail is stated here in the same coordinates and is proved
elsewhere.
-/
module

public import TetrominoDeposition.Goe.GeoTail.Upper
public import TetrominoDeposition.Goe.GeoEstimateTarget
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Goe.GeoTail

open Geo

/-- **The lower tail**, for every length and every reachable end. An internal statement. -/
def LowerTail : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (w : T → Weights),
      FairWeights μ w → ∀ (i l : ℤ) (m n : ℕ) (u : ℝ), 1 ≤ m + n → 1 ≤ u →
        μ {τ | (passage (w τ) i l (m + n) (i + m) : ℝ) ≤ 2 * ((m + n : ℕ) : ℝ) + m -
          C * ((3 * m - ((m + n : ℕ) : ℝ)) ^ 2 / ((m + n : ℕ) : ℝ) +
            u * ((m + n : ℕ) : ℝ) ^ (1 / 3 : ℝ))} ≤ ENNReal.ofReal (C * Real.exp (-u))

/-- The square of the offset, in units of L^(1/3). -/
lemma offset_sq (i : ℤ) (m : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    offset i L (i + m) ^ 2 * (L : ℝ) ^ (1 / 3 : ℝ) = (3 * m - (L : ℝ)) ^ 2 / (9 * L) := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  set Y : ℝ := (L : ℝ) ^ (1 / 3 : ℝ) with hY
  have Y0 : 0 < Y := Real.rpow_pos_of_pos L0 _
  have eL : (L : ℝ) = Y ^ 3 := by
    rw [hY, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
  have eV : (L : ℝ) ^ (2 / 3 : ℝ) = Y ^ 2 := by
    rw [hY, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
  have e : ((i + m : ℤ) : ℝ) - i - L / 3 = (3 * m - Y ^ 3) / 3 := by
    rw [← eL]; push_cast; ring
  rw [offset, eV, e, eL]
  field_simp
  ring

/-- **Point tails from the lower tail.** -/
theorem pointTail_of_lower : LowerTail → PointTail := by
  rintro ⟨C, C0, low⟩
  refine ⟨9 / 1000, 9 * C + 34, by norm_num, by positivity, ?_⟩
  intro T _ μ _ w hw i l j L u hL hj hu
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hj.1)
  have ej : j = i + m := by omega
  have mL : m ≤ L := by have := hj.2; omega
  subst ej
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le mL
  have L0 : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by exact_mod_cast hL
  have sq := offset_sq i m hL
  have h₁ := low T μ w hw i l m n u hL hu
  have h₂ := upper_tail hw i l (m := m) (n := n) hL u
  set L : ℝ := ((m + n : ℕ) : ℝ) with hLd
  set Y : ℝ := L ^ (1 / 3 : ℝ)
  have Y0 : 0 < Y := Real.rpow_pos_of_pos L0 _
  set Q : ℝ := (3 * m - L) ^ 2 / L with hQ
  have Q0 : 0 ≤ Q := by positivity
  have q₁ : (3 * m - L) ^ 2 / (9 * L) = Q / 9 := by rw [hQ]; field_simp
  have q₂ : (3 * m - L) ^ 2 / (1000 * L) = Q / 1000 := by rw [hQ]; field_simp
  rw [q₁] at sq
  rw [q₂] at h₂
  have uY : Y ≤ u * Y := le_mul_of_one_le_left Y0.le hu
  have uY0 : 0 ≤ C * (u * Y) := by positivity
  have ex := Real.exp_pos (-u)
  refine (measure_mono (t := {τ | (passage (w τ) i l (m + n) (i + m) : ℝ) ≤
      2 * L + m - C * (Q + u * Y)} ∪
    {τ | 2 * L + m - Q / 1000 + (14 + 20 * u) * Y ≤ passage (w τ) i l (m + n) (i + m)}) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_))
  · intro τ h
    have h : ¬ InStrip (9 / 1000) (9 * C + 34) u (w τ) i l (m + n) (i + m) := h
    have ec : centred (w τ) i l (m + n) (i + m) =
        passage (w τ) i l (m + n) (i + m) - (2 * L + m) := by
      rw [hLd]; unfold centred; push_cast; ring
    rw [InStrip, ec, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · refine .inl ?_
      change _ ≤ _
      have e : -((9 * C + 34) * offset i (m + n) (i + m) ^ 2 + (9 * C + 34) * u) * Y =
          -((9 * C + 34) * (offset i (m + n) (i + m) ^ 2 * Y)) - (9 * C + 34) * (u * Y) := by ring
      have h : _ < -((9 * C + 34) * offset i (m + n) (i + m) ^ 2 + (9 * C + 34) * u) * Y := h
      rw [e, sq] at h
      linarith
    · refine .inr ?_
      change _ ≤ _
      have e : (-(9 / 1000 * offset i (m + n) (i + m) ^ 2) + (9 * C + 34) * u) * Y =
          -(9 / 1000 * (offset i (m + n) (i + m) ^ 2 * Y)) + (9 * C + 34) * (u * Y) := by ring
      have h : (-(9 / 1000 * offset i (m + n) (i + m) ^ 2) + (9 * C + 34) * u) * Y < _ := h
      rw [e, sq] at h
      linarith
  · rw [← ENNReal.ofReal_add (by positivity) ex.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ C * Real.exp (-u) := by positivity
    linarith

end TetrominoDeposition.Goe.GeoTail
