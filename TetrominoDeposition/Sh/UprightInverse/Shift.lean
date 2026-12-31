/-
Le Chen. I9. A fixed output time in FixedTails suffices for all shorter output times. The
estimate on the allowance uses no pinned moments. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Bound
public import TetrominoDeposition.Cell.FixedVarianceMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Inverse

open Graphical Cell Cell.FixedVariance

universe u

/-- Recover the full width even when s is smaller than the horizon. -/
theorem shifted_tails {v : ℝ} {b : ℝ → ℝ} (hv : 0 ≤ v) (hT : FixedTails.{u} v b) :
    ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ t₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → RootSpecTails P N v b C c t₀ := by
  obtain ⟨C,c,t₀,hC,hc,ht,H⟩ := hT
  refine ⟨C,c,t₀,hC,hc,ht,?_⟩
  intro Ω _ P _ N h T hT s hs z hz
  have hL := anchorLayer.{u}.2.2.2.2.1
  obtain ⟨up,down⟩ := H Ω P N h T hT z hz
  refine ⟨fun J hJ => ⟨?_,?_⟩, fun y => ⟨?_,?_⟩⟩
  · simp only [inverse_over]
    exact over_null hL h hv s J _ _
  · simp only [inverse_over]
    refine (over_suffix hL h hv hs J _ _ _).trans ((measureReal_mono ?_).trans (up J hJ))
    rintro ω ⟨p,hp,y,hy,x,q,hq,hx⟩
    refine ⟨T-p,tsub_le_self,y,hy,x,q,hq,?_⟩
    rw [NNReal.coe_sub hp,sub_sub_cancel]
    rw [div_div,one_div] at hx
    rw [mul_comm 2 (b T),div_eq_inv_mul]
    exact hx
  · refine nullMeasurableSet_lt aemeasurable_const (aemeasurable_const.sub ?_)
    exact ((flat_meas s y).comp h.1).aemeasurable
  · have hm : Measurable fun x : ℝ => (s : ℝ) * v - x := measurable_const.sub measurable_id
    have e := ((flat_same hL h s y).comp hm).measure_mem_eq (measurableSet_Ioi (a := z * b T))
    have e' : P.real {ω | z * b T < s * v - flat (N ω) s y} =
        P.real {ω | z * b T < s * v - flat (N ω) s 0} := congrArg ENNReal.toReal e
    change P.real {ω | z * b T < s * v - flat (N ω) s y} ≤ _
    rw [e']
    refine le_trans (real_event_le ?_) (down s hs)
    filter_upwards [anchor_flat h s 0] with ω hω hh
    rw [hω]
    exact hh

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {v C c t₀ : ℝ} {b : ℝ → ℝ} {s T : Time}

lemma centered_tail (h : Clocks P N) (ht : RootSpecTails P N v b C c t₀)
    (hT : t₀ ≤ (T:ℝ)) (hB : 0 < b T) (hs : s ≤ T) (z : ℝ) (hz : 1 ≤ z) :
    P.real {ω | z * b T < |flat (N ω) s 0 - s * v|} ≤ 2 * C * Real.exp (-(c * z)) := by
  obtain ⟨a,d⟩ := ht T hT s hs z hz
  have hu := (a {0} (by
    rintro i rfl j rfl
    rw [sub_self,abs_zero]
    positivity)).2
  refine le_trans (real_event_le ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hu (d 0).2).trans_eq (by ring)))
  filter_upwards [good_ae h] with ω hn hω
  rcases lt_abs.mp hω with h' | h'
  · exact .inl ((inverse_over ..).mpr (over_flat hn (by positivity) h'))
  · exact .inr (by simpa [flat] using h')

lemma allow_of_tails (h : Clocks P N) (ht : RootSpecTails P N v b C c t₀)
    (hC : 0 < C) (hc : 0 < c) (hT : t₀ ≤ (T:ℝ)) (hB : 0 < b T) :
    allow P N v (b T) T ≤ (1 + √(2 * weight (2*C) c)) * b T := by
  let : Nonempty (Iic T) := ⟨⟨T,le_rfl⟩⟩
  rw [add_mul,one_mul]
  refine add_le_add le_rfl (ciSup_le fun s => ?_)
  let X := fun ω => flat (N ω) s 0 - (s.val : ℝ) * v
  have m : Measurable X := ((flat_meas s 0).comp h.1).sub_const _
  have L := (second m.aemeasurable (by positivity : 0 < 2*C) hc hB
    (centered_tail h ht hT hB s.property)).2
  have e : dev P N v s = √(∫ ω, X ω ^ 2 ∂P) := by
    change lpNorm X 2 P = _
    rw [Real.sqrt_eq_rpow,lpNorm_eq_integral_norm_rpow_toReal two_ne_zero
      ENNReal.ofNat_ne_top m.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat,Real.norm_eq_abs,Real.rpow_two,sq_abs,one_div]
  rw [e]
  refine (Real.sqrt_le_sqrt L).trans_eq ?_
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hB.le]

end TetrominoDeposition.Sh.Upright.Inverse
