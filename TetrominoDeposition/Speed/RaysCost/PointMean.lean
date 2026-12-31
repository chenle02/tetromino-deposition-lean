/-
Le Chen. Record times and the negative mean of the normalized score. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysCost.PeakTail
public import TetrominoDeposition.Speed.RaysCost.Rare
public import TetrominoDeposition.Speed.AffineTimesProof
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Speed.RaysCost

open Graphical Cell Ages Rays

universe v
variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u ν h T C c : ℝ}

lemma scale_top (paths : Paths X u ν h) : Tendsto (D X u) atTop atTop :=
  (affineTimes _ paths.1 paths.2.1 paths.2.2.1 paths.2.2.2.1).2.2.2.1.comp
    (tendsto_id.atTop_div_const X.pos)

/-- An excess above the envelope forces a distant winner with positive reward. -/
lemma excess (hb : Bounds X u ν h T C c) (hh : 0 < h) (hd : 0 < D X u T)
    {z : ℝ} (hz : 1 ≤ z) {g : Ω → ℝ}
    (hg : ∀ᵐ ω ∂X.law, ∀ x y : ℤ, box ν (z/(h/2)) T (D X u T) x y →
      ∀ q, X.HasScore 0 T u x y ω q →
        q - T*X.speed u + h/4 * |(x:ℝ) - y - T*ν| ≤ D X u T * g ω) :
    X.law.real {ω | |g ω| < point X u T 0 ω} ≤ C * Real.exp (-c*z) := by
  refine le_trans ?_ (hb.1 0 z hz)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [search_event X.clocks.1, hg] with ω hω hcost hw
  obtain ⟨x,hx⟩ := Diagram.score_winner hω.1 hω.2 0 T u 0
  have hq := (lt_div_iff₀ hd).mp hw
  have hq' := (mul_nonneg (abs_nonneg (g ω)) hd.le).trans_lt hq
  refine ⟨x,0,_,by simp,by simpa using hd.le,hx,?_⟩
  have h₂ := half_pos hh
  have hz' := div_pos (zero_lt_one.trans_le hz) h₂
  have hfar : z/(h/2) * D X u T < |(x:ℝ) - T*ν| := by
    by_contra! hn
    have he := hcost x 0 ⟨by simpa using (mul_pos hz' hd).le,hn⟩ _ hx
    have hp := mul_nonneg (show 0 ≤ h/4 by linarith only [hh])
      (abs_nonneg ((x:ℝ) - (0:ℤ) - T*ν))
    linarith only [he,hp,hq,mul_le_mul_of_nonneg_left (le_abs_self (g ω)) hd.le]
  have hf := mul_lt_mul_of_pos_left hfar h₂
  rw [← mul_assoc, mul_div_cancel₀ _ h₂.ne'] at hf
  rw [Int.cast_zero, sub_zero]
  exact hf.trans_le (le_add_of_nonneg_left hq'.le)

lemma record_abs (ht : 0 ≤ T) (hd : 2 ≤ D X u T)
    (he : D X u T = 1 + affineMean X.law X.N X.B (u/X.d) (T/(X.α : ℝ))) :
    X.d/2 ≤ ∫ ω, |point X u T 0 ω| ∂X.law := by
  have hp := zero_lt_two.trans_le hd
  simp_rw [point, score_zero X u ht, abs_div, abs_of_pos hp, abs_mul, abs_of_pos X.d_pos]
  rw [integral_div, integral_const_mul, le_div_iff₀ hp]
  change X.d/2 * D X u T ≤ X.d * affineMean X.law X.N X.B (u/X.d) (T/(X.α : ℝ))
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hd,he]) X.d_pos.le

lemma point_negative (hcost : Cost X u ν h) (hh : 0 < h)
    (htop : Tendsto (D X u) atTop atTop) (hc : 0 < c)
    (hb : ∀ᶠ T in atTop, 1 ≤ D X u T → Bounds X u ν h T C c) :
    ∀ᶠ T in atTop, D X u T = 1 + affineMean X.law X.N X.B (u/X.d) (T/(X.α : ℝ)) →
      (∫ ω, point X u T 0 ω ∂X.law) ≤ -(X.d/4) := by
  have hε : 0 < X.d/16 := by linarith only [X.d_pos]
  obtain ⟨r,z,hr,hz,hm⟩ := truncate C (Diagram.tailMomentConstant c (C+C) ^ 2) hc hε
  obtain ⟨R,hlim,hg⟩ := hcost (z/(h/2)) (div_pos (zero_lt_one.trans_le hz) (half_pos hh))
  filter_upwards [eventually_ge_atTop 0,htop.eventually (eventually_ge_atTop 2),
    hb,hg,hlim.eventually (gt_mem_nhds hε)] with T ht hd htail hR hsmall he
  have hD : 2 ≤ D X u T := hd
  have hp := zero_lt_two.trans_le hD
  have H := htail (one_le_two.trans hD)
  have hb' := excess H hh hp hz hR.2
  obtain ⟨hi,hj⟩ := point_second H hh hp hc
  have hgain := gain_mean hr (point_int X u T 0) hR.1 hi hj
  have habs := record_abs ht hD he
  linarith only [hgain,habs,hsmall,hm,mul_le_mul_of_nonneg_right hb' hr.le]

end TetrominoDeposition.Speed.RaysCost
