/-
Le Chen. Make the spatial widths large after fixing the cover length. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.RallyScales

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Variables (Scales)
open Filter

lemma sep_width {S : Scales} {v : ℝ → ℝ} (hp : S.Physical v) {h : ℝ} (hh : 0 < h) :
    ∀ᶠ t : ℝ in atTop, 1 ≤ h*S.W t := by
  have ht := zero_lt_one.trans_le hp.t₀_ge
  have hb := hp.pos _ ht
  have hr := zero_lt_one.trans_le hp.R_ge
  have hg := (tendsto_rpow_atTop hp.a_pos).comp (tendsto_id.atTop_div_const ht)
  filter_upwards [eventually_ge_atTop S.t₀,Selected.Rally.grows hp,hg.eventually
    (eventually_ge_atTop ((1/h*S.R)/S.B S.t₀))] with t hT hB hg'
  change (1/h*S.R)/S.B S.t₀ ≤ (t/S.t₀)^S.a at hg'
  have hu := (div_le_div_iff₀ hr hb).mp (hp.ratios S.t₀ t le_rfl hT).1
  have hw : 1/h ≤ S.B t :=
    le_of_mul_le_mul_right (((div_le_iff₀ hb).mp hg').trans hu) hr
  rw [mul_comm,← div_le_iff₀ hh]
  exact hw.trans (le_self_pow₀ hB (by decide : (2:ℕ) ≠ 0))

end TetrominoDeposition.Shells.Interior
