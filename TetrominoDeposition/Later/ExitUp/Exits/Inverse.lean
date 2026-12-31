/-
Le Chen. T:exit-up. The local inverse on the Brownian clock.
-/
module

public import TetrominoDeposition.Later.ExitUp.Curvature.Numbers
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Later.Crossover.Parts.Exits

open Graphical (Time)

variable {U : Time → ℝ} {ε : ℝ}

lemma origin (F : Time → ℝ) : varianceRatio F 0 = 1 := by simp [varianceRatio]

lemma gain (h : InitialShape U) {s : Time} (hs : s ∈ Ioc 0 exitWindow) :
    1 + (s : ℝ)/10 < varianceRatio U s := by
  have hp := NNReal.coe_pos.mpr hs.1
  have hw := NNReal.coe_le_coe.mpr hs.2
  rw [window_real] at hw
  have ha := mul_lt_mul_of_pos_right slope_lower hp
  linarith only [hp, ha, (abs_le.mp (h.2 s hs)).1, mul_le_mul_of_nonneg_right hw hp.le]

lemma above_one (h : InitialShape U) {s : Time} (hs : s ≤ exitWindow) :
    1 ≤ varianceRatio U s := by
  rcases (show 0 ≤ s from bot_le).eq_or_lt with e | hp
  · rw [← e, origin]
  · exact (le_add_of_nonneg_right (by positivity : 0 ≤ (s : ℝ) / 10)).trans
      (gain h ⟨hp,hs⟩).le

lemma increasing (h : InitialShape U) :
    StrictMonoOn (varianceRatio U) (Icc 0 exitWindow) := by
  intro s hs t ht hst
  rcases hs.1.eq_or_lt with e | hp
  · rw [← e, origin]
    have g := gain h (show t ∈ Ioc 0 exitWindow from ⟨hs.1.trans_lt hst, ht.2⟩)
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ (t : ℝ) / 10)).trans_lt g
  exact h.1 ⟨hp,hs.2⟩ ⟨hp.trans hst,ht.2⟩ hst

lemma end_gain (h : InitialShape U) (he : ε ≤ 1/4000) :
    1 + ε < varianceRatio U exitWindow := by
  have h1 := gain h (show exitWindow ∈ Ioc 0 exitWindow from ⟨window_pos,le_rfl⟩)
  rw [window_real] at h1
  linarith only [he,h1]

def Root (U : Time → ℝ) (ε : ℝ) (s : Time) : Prop :=
  s ∈ Ioo 0 exitWindow ∧ varianceRatio U s = 1 + ε ∧
    ∀ t ∈ Ioo 0 exitWindow, varianceRatio U t = 1 + ε → t = s

lemma inverse (h : InitialShape U) (hu : Continuous (varianceRatio U)) :
    ∃ r : ℝ → Time, ∀ ε : ℝ, 0 < ε → ε ≤ 1/4000 → Root U ε (r ε) := by
  have aux (e : ℝ) : ∃ s, 0 < e → e ≤ 1/4000 → Root U e s := by
    by_cases he : 0 < e ∧ e ≤ 1/4000
    · have hl : varianceRatio U 0 < 1 + e := by rw [origin]; exact lt_add_of_pos_right _ he.1
      have hr := end_gain h he.2
      obtain ⟨s,hs,eq⟩ := intermediate_value_Icc window_pos.le hu.continuousOn
        (show 1+e ∈ Icc (varianceRatio U 0) (varianceRatio U exitWindow) from ⟨hl.le,hr.le⟩)
      have l : 0 < s := hs.1.lt_of_ne fun a => hl.ne ((congrArg (varianceRatio U) a).trans eq)
      have r : s < exitWindow := hs.2.lt_of_ne fun a => hr.ne (eq.symm.trans (congrArg (varianceRatio U) a))
      refine ⟨s, fun _ _ => ⟨⟨l,r⟩, eq, fun t ht et => ?_⟩⟩
      exact (increasing h).injOn ⟨ht.1.le,ht.2.le⟩ hs (et.trans eq.symm)
    exact ⟨0, fun p q => (he ⟨p,q⟩).elim⟩
  exact ⟨fun e => (aux e).choose, fun e => (aux e).choose_spec⟩

lemma inverse_error (h : InitialShape U) {r : ℝ → Time}
    (hr : ∀ e : ℝ, 0 < e → e ≤ 1/4000 → Root U e (r e)) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun e => (r e : ℝ) - e / exitSlope)
      (fun e => e ^ 2) := by
  refine Asymptotics.IsBigO.of_bound ((32/3) * 100 / exitSlope) ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1/4000 by norm_num)] with e he
  obtain ⟨hh,eq,-⟩ := hr e he.1 he.2
  have hs : r e ∈ Ioc 0 exitWindow := ⟨hh.1,hh.2.le⟩
  have g := gain h hs
  have b := h.2 (r e) hs
  rw [eq] at g b
  have hh' : (r e : ℝ) ≤ 10 * e := by linarith only [g]
  have sq := pow_le_pow_left₀ (r e).coe_nonneg hh' 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg e),
    show (r e : ℝ) - e / exitSlope =
      -(1 + e - 1 - exitSlope * (r e : ℝ)) / exitSlope by
        have := slope_pos
        field_simp
        ring,
    abs_div, abs_neg, abs_of_pos slope_pos, div_mul_eq_mul_div, div_le_div_iff_of_pos_right slope_pos]
  exact b.trans (by linarith only [sq])

end TetrominoDeposition.Later.Crossover.Parts.Exits
