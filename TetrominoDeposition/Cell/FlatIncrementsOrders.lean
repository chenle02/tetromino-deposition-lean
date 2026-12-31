/-
Le Chen. Lower orders from an even order, in the form of `Moment`. Book, Chapter 15 ("increase
2j to cover any given q").
-/
module

public import TetrominoDeposition.Cell.FlatIncrementsMoments

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell.FlatIncrements

open Endgame

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma pow_le_one_add_pow {p q : ℕ} (hpq : p ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    t^p ≤ 1 + t^q := by
  rcases le_total t 1 with h | h
  · linarith [pow_le_one₀ ht h (n := p), pow_nonneg ht q]
  · linarith [pow_le_pow_right₀ h hpq]

/-- From E|Y|^(2j) ≤ K m^j, every order p ≤ 2j has E|Y|^p ≤ (1+K) (√m)^p. -/
lemma moment_of_even {j p : ℕ} (hp : p ≤ 2*j) {K m : ℝ} (hm : 0 < m) {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) (hi : Integrable (fun ω => |Y ω|^(2*j)) P)
    (hK : ∫ ω, |Y ω|^(2*j) ∂P ≤ K * m^j) :
    Moment P Y p (1 + K) (Real.sqrt m) := by
  set s := Real.sqrt m with hs
  have spos : 0 < s := Real.sqrt_pos.mpr hm
  have s2 : s^(2*j) = m^j := by rw [pow_mul, Real.sq_sqrt hm.le]
  -- pointwise: |y|^p ≤ s^p + s^p / s^(2j) · |y|^(2j)
  have pt : ∀ y : ℝ, |y|^p ≤ s^p + s^p / s^(2*j) * |y|^(2*j) := fun y => by
    have h := pow_le_one_add_pow hp (div_nonneg (abs_nonneg y) spos.le)
    rw [div_pow, div_pow] at h
    have hsp : 0 < s^p := pow_pos spos p
    have hs2 : 0 < s^(2*j) := pow_pos spos _
    calc |y|^p = s^p * (|y|^p / s^p) := by field_simp
      _ ≤ s^p * (1 + |y|^(2*j) / s^(2*j)) := by gcongr
      _ = s^p + s^p / s^(2*j) * |y|^(2*j) := by ring
  have hbound : Integrable (fun ω => s^p + s^p / s^(2*j) * |Y ω|^(2*j)) P :=
    (integrable_const _).add (hi.const_mul _)
  have hmeas : AEStronglyMeasurable (fun ω => |Y ω| ^ (p:ℝ)) P :=
    ((continuous_abs.measurable.comp_aemeasurable hY).pow_const _).aestronglyMeasurable
  have hrp : ∀ ω, |Y ω| ^ (p:ℝ) = |Y ω|^p := fun ω => Real.rpow_natCast _ _
  have hint : Integrable (fun ω => |Y ω| ^ (p:ℝ)) P :=
    Integrable.mono' hbound hmeas (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hrp]
      exact pt (Y ω))
  refine ⟨hY, hint, ?_⟩
  simp_rw [hrp]
  rw [Real.rpow_natCast]
  calc ∫ ω, |Y ω|^p ∂P ≤ ∫ ω, s^p + s^p / s^(2*j) * |Y ω|^(2*j) ∂P :=
        integral_mono (by simpa [hrp] using hint) hbound fun ω => pt (Y ω)
    _ = s^p + s^p / s^(2*j) * ∫ ω, |Y ω|^(2*j) ∂P := by
        rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]; simp
    _ ≤ s^p + s^p / s^(2*j) * (K * m^j) := by gcongr
    _ = (1 + K) * s^p := by rw [s2]; field_simp

end TetrominoDeposition.Cell.FlatIncrements
