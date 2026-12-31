/-
Le Chen. Proof of L:mix-a57, the cover. The numeric bound `middle_bound`
of the fixed-fraction chapter is used with the band weights, the control of L:mix-a44 and the
diameter of L:mix-a52 on the middle third. The control reads the window (-T, 0); the event
moves with the launches, so the bound holds at every start. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.MiddleTarget
public import TetrominoDeposition.Mix.Interior.Setting
import TetrominoDeposition.Mix.Interior.Bands
import TetrominoDeposition.Mix.Interior.Control
import TetrominoDeposition.Mix.Interior.Shift
import TetrominoDeposition.Shells.Interior.MiddleBound
import TetrominoDeposition.Shells.Diameter.SpecializeWide
import TetrominoDeposition.Shells.Diameter.Association
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Interior

open Ages (Diagram)
open Cell (AxisZ)
open Shells
open Shells.Interior
open Shells.Diameter (site_finite)

universe v

/-- L:mix-a52 on the middle third, with the numbers of L:mix-a57. -/
theorem middle_narrow (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v}) (hw : UniformWide.{v})
    {C h ε : ℝ} (hC : 1 ≤ C) (hh : 0 < h) (hε : 0 < ε) : ∃ b₀ t₁ : ℝ, 0 < b₀ ∧ 1 ≤ t₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (D : FilmData X) (t A : ℝ), t₁ ≤ t →
        IsScale X t A → ∀ (s : ℝ) (y : ℤ), Narrow D.data.μ s (t / X.α / 3) (b₀ * (A / X.d))
          (h * A ^ 2) ε (siteWindow y (C * A ^ 2)) := by
  obtain ⟨R, hR, hp⟩ := part_scale hs hr
  obtain ⟨t₂, ht₂, hp⟩ := hp 3 (by norm_num)
  obtain ⟨M, hM, hw⟩ := hw (C * 3) (h / 2 / R ^ 2) ε (by linarith) (by positivity) hε
  obtain ⟨t₃, ht₃, hw⟩ := hw M le_rfl
  have hM0 : (0:ℝ) < (M:ℝ) ^ (-(1:ℝ)/2) := Real.rpow_pos_of_pos (by exact_mod_cast hM) _
  refine ⟨(M:ℝ) ^ (-(1:ℝ)/2) / 3, max t₂ (3 * t₃), by positivity, ht₂.trans (le_max_left _ _),
    fun S _ X D t A ht hA s y m ends he => ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.1 ht
  obtain ⟨A', hA', h3, h4, h5⟩ := hp S X t A h1 hA
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hA0 : 0 < A := by linarith [hA.1]
  have hA0' : 0 < A' := by linarith [hA'.1]
  have hin (i : ℤ) (hi : i ∈ siteWindow y (C * A ^ 2)) : i ∈ siteWindow y (C * 3 * A' ^ 2) := by
    refine le_trans (show |(i:ℝ) - y| ≤ C * A ^ 2 from hi) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have g := hw S X (t / 3) A' (by linarith) hA' s y m ends
    fun i => ⟨hin _ (he i).1, hin _ (he i).2⟩
  rw [div_right_comm, ← D.law_eq] at g
  refine D.data.uniform_wide g ?_ ?_ hε.le le_rfl
  · rw [div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM0.le
    rw [div_div, div_le_div_iff₀ (by positivity) hd]
    nlinarith
  · have h6 : A' ^ 2 ≤ R ^ 2 * A ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hA0'.le h5 2
    calc h / 2 / R ^ 2 * A' ^ 2 ≤ h / 2 / R ^ 2 * (R ^ 2 * A ^ 2) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = h * A ^ 2 / 2 := by
          have : R ≠ 0 := by linarith
          field_simp

/-- **L:mix-a57**, the cover. -/
theorem middleCoverSupply : MiddleCoverSupply.{v} := by
  intro hs hr ho hw hl K δ hK hδ
  have hδ4 : 0 < δ / 4 := by positivity
  obtain ⟨C, t₁, hC, ht₁, h₁⟩ := control_low hs hr ho hK hδ4
  obtain ⟨k, t₂, hk, ht₂, h₂⟩ := hl C (δ / 4) hC hδ4
  refine ⟨2 * k * k, fun h hh => ?_⟩
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hε : 0 < δ / 4 / (2 * (k:ℝ) * k) := by positivity
  obtain ⟨b₀, t₃, hb₀, ht₃, h₃⟩ := middle_narrow hs hr hw hC hh hε
  refine ⟨min b₀ 1, max t₁ (max t₂ t₃), lt_min hb₀ zero_lt_one, ht₁.trans (le_max_left _ _),
    fun S _ X t A ht hA b hb a y => ?_⟩
  obtain ⟨g1, g2⟩ := max_le_iff.1 ht
  obtain ⟨g2, g3⟩ := max_le_iff.1 g2
  obtain ⟨D⟩ := film_data X
  have := X.prob
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hA0 : 0 < A := by linarith [hA.1]
  have hB : 0 < A / X.d := div_pos hA0 hd
  have hT : 0 < t / X.α := div_pos (by linarith) X.pos
  let J := siteWindow y (C * A ^ 2)
  have hsup := D.data.support
  rw [D.law, D.read] at hsup
  have hlight : ∀ u : ℝ, D.data.law.real {w | ¬ Light u (u + t / X.α / 8) (filmSpeed X)
      (C * (A / X.d)) J (D.data.read w) k} ≤ δ / 4 := by
    intro u
    obtain ⟨E, hE, he⟩ := h₂ S X t A g2 hA u y
    refine le_trans ?_ he
    rw [← D.law_eq, D.data.transport hE.1]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [D.data.support] with w hw using (hE.2 _ hw.1).2
  have hctl : D.data.law.real {w | ¬ Controlled (-(t / X.α)) (t / X.α) y (K * A ^ 2) (A / X.d)
      (filmSpeed X) (C * (A / X.d)) J (D.data.read w)} ≤ δ / 4 := by
    rw [D.law, D.read]
    exact h₁ S X D t A g1 hA y
  have hbB : b * (A / X.d) ≤ min b₀ 1 * (A / X.d) := mul_le_mul_of_nonneg_right hb.2 hB.le
  have hnar : Narrow D.data.μ (-(t / X.α) + t / X.α / 3) (t / X.α / 3) (min b₀ 1 * (A / X.d))
      (h * A ^ 2) (δ / 4 / (2 * (k:ℝ) * k)) J := fun m ends he =>
    D.data.uniform_wide (h₃ S X D t A g3 hA _ y m ends he)
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hB.le) le_rfl hε.le le_rfl
  obtain ⟨E, hE, he⟩ := middle_bound D.data hk hT (site_finite _ _) hδ4
    (show 0 < h * A ^ 2 by positivity) hbB
    ((mul_le_mul_of_nonneg_right (min_le_right b₀ 1) hB.le).trans_eq (one_mul _)) hctl hlight hnar
  rw [show 4 * (δ / 4) = δ by ring, D.data.transport hE.1, D.law, D.read] at he
  obtain ⟨E', hE'⟩ := covered_reads (2 * k * k) (h * A ^ 2) a (t / X.α) y (K * A ^ 2)
    (b * (A / X.d))
  refine ⟨E', hE', le_trans ?_ he⟩
  rw [← D.law_eq, D.data.transport hE'.1, D.law, D.read]
  have h4 := mid_shift D (fun Z => ¬ Covered (2 * k * k) (h * A ^ 2) Z) a ⟨E, hE⟩
  refine (measureReal_congr ?_).trans_le (h4.trans_le (measureReal_congr ?_).le)
  · filter_upwards [hsup] with w hw using hE'.2 _ hw.1
  · filter_upwards [hsup] with w hw using (hE.2 _ hw.1).symm

end TetrominoDeposition.Mix.Interior
