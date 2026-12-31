/-
Le Chen. Divergence of the line scale and of times reaching large widths. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalMatch.Target

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Ring.Matching

/-- Compare to the lower power with the initial time fixed. -/
lemma scale_atTop {B : ℝ → ℝ} {t₀ a R : ℝ} (hr : Box.firstRatios B t₀ a R) :
    Tendsto B atTop atTop := by
  have ht : 0 < t₀ := zero_lt_one.trans_le hr.1
  have hR : 0 < R := zero_lt_one.trans_le hr.2.2.1
  have hb := hr.2.2.2.1 t₀ le_rfl
  have h := (tendsto_rpow_atTop hr.2.1).comp (tendsto_id.atTop_div_const ht)
  refine tendsto_atTop_mono' atTop ?_ ((h.atTop_div_const hR).atTop_mul_const hb)
  filter_upwards [eventually_ge_atTop t₀] with t ht'
  exact (le_div_iff₀ hb).mp (hr.2.2.2.2.2 t₀ t le_rfl ht').1

/-- No bounded part of the time ray can accommodate unbounded levels. -/
lemma times_atTop {B : ℝ → ℝ} {t₀ : ℝ} (hm : MonotoneOn B (Ici t₀))
    {T : ℕ → ℝ} (ht : ∀ L, t₀ ≤ T L) (hb : ∀ L : ℕ, Real.sqrt (L:ℝ) ≤ B (T L)) :
    Tendsto T atTop atTop := by
  have h := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_atTop.2 fun s => ?_
  filter_upwards [h.eventually_gt_atTop (B (max t₀ s))] with L hL
  by_contra! hlt
  exact hL.not_ge ((hb L).trans (hm (ht L) (le_max_left _ _) (hlt.le.trans (le_max_right _ _))))

end TetrominoDeposition.Ring.Matching
