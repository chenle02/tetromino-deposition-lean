/-
Le Chen. Choose the middle tolerance in units of the full duration. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Hypotheses
public import TetrominoDeposition.Shells.Diameter.SpecializeWide
public import TetrominoDeposition.Shells.Diameter.PowerRatios
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Diameter (Data Uniform Wide power_width_linear power_width_mono)
open Filter MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

lemma middle_scale (D : Data Ω) (hc : ∀ K, 1 ≤ K → CenteredLayers D.μ D.S K)
    (C ρ ε : ℝ) (hC : 1 ≤ C) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, ∀ y : ℤ,
      ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ,
      (∀ i, (ends i).1 ∈ siteWindow y (C*D.W t) ∧
        (ends i).2 ∈ siteWindow y (C*D.W t)) →
        Uniform D.μ ε (Wide s (t/3) (b₀*D.B t) (ρ*D.W t/2) (.pairs ends)) := by
  have h := hc (C*3) (by linarith) (ρ/2) ε (half_pos hρ) hε
  obtain ⟨M,hM,hu⟩ := ((eventually_gt_atTop (0:ℕ)).and h).exists
  have hp := Real.rpow_pos_of_pos (Nat.cast_pos (α := ℝ) |>.mpr hM) (-(1:ℝ)/2)
  refine ⟨_,div_pos hp (by norm_num : (0:ℝ) < 3),?_⟩
  have hg : Tendsto (fun t : ℝ => t/3) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [hg.eventually hu,hg.eventually (eventually_ge_atTop D.S.t₀)]
    with t ht hs s y m ends he
  have ht₀ : 0 < t/3 := zero_lt_one.trans_le (D.physical.t₀_ge.trans hs)
  have ht' : t/3 ≤ t := by linarith only [ht₀]
  have hr : t/(t/3) = 3 := by
    rw [div_eq_iff ht₀.ne']
    ring
  have hw : C*D.W t ≤ C*3*D.W (t/3) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC)
    simpa only [hr] using power_width_linear D.physical hs ht'
  have hf (i : ℤ) (hi : i ∈ siteWindow y (C*D.W t)) :
      i ∈ siteWindow y (C*3*D.W (t/3)) := le_trans hi hw
  have hb : D.B t ≤ 3*D.B (t/3) := by
    have hh := (D.physical.ratios _ _ hs ht').2.2
    rw [hr] at hh
    exact (div_le_iff₀ (D.physical.pos _ ht₀)).mp
      (hh.trans (by rw [Real.sqrt_le_iff]; norm_num))
  refine D.uniform_wide (ht s y m ends
    (fun i => ⟨hf _ (he i).1,hf _ (he i).2⟩)) ?_ ?_ hε.le le_rfl
  · linarith only [mul_le_mul_of_nonneg_left hb hp.le]
  · linarith only [mul_le_mul_of_nonneg_left (power_width_mono D.physical ht₀ ht') hρ.le]

end TetrominoDeposition.Shells.Interior
