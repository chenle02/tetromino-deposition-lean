/-
Le Chen. Translate the tolerance and the path slack to the large scale. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.SpecializePair
public import TetrominoDeposition.Shells.Diameter.SpecializeWide
public import TetrominoDeposition.Shells.Diameter.PowerRatios
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open Set Filter MeasureTheory

namespace TetrominoDeposition.Shells.Diameter

open Variables (Scales)

lemma specialize_slack {S : Scales} {v : ℝ → ℝ} (h : S.Physical v) {T M : ℝ}
    (hM : 1 ≤ M) (hs : S.t₀ ≤ T/M) :
    0 < T ∧ M^(-(1:ℝ)/2)*S.B T ≤ S.B (T/M) := by
  have hm := zero_lt_one.trans_le hM
  have hp := zero_lt_one.trans_le (h.t₀_ge.trans hs)
  have ht := le_mul_of_one_le_right hp.le hM
  rw [div_mul_cancel₀ _ hm.ne'] at ht
  have ht₀ := hp.trans_le ht
  have hr := (h.ratios _ _ hs ht).2.2
  rw [div_div_cancel₀ ht₀.ne',Real.sqrt_eq_rpow] at hr
  rw [neg_div,Real.rpow_neg hm.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos hm _)]
  exact ⟨ht₀,(div_le_iff₀ (h.pos _ hp)).mp hr⟩

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω) {K : ℝ}

lemma Data.pair_layers (h : Family D.μ D.S K) : PairLayers D.μ D.S K := by
  intro ρ δ hρ hδ
  obtain ⟨d,hd⟩ := pick_d D.physical
  obtain ⟨C,hC,hM⟩ := D.pair_estimates h hd
  have hm := (tendsto_rpow_neg_atTop (mesh_pos D.physical hd).1).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hM,eventually_ge_atTop 1,hm.eventually (Iic_mem_nhds hρ),
    hm.eventually (Iic_mem_nhds (div_pos hδ hC))] with M hu hm' hw hc
  filter_upwards [hu] with T ht
  intro a n ends hf
  obtain ⟨hT,hb⟩ := specialize_slack D.physical (M := (M:ℝ)) (by exact_mod_cast hm') ht.1
  refine D.uniform_wide (ht.2 a n ends hf).1 hb
    (mul_le_mul_of_nonneg_right hw (power_width_pos D.physical hT).le) hδ.le ?_
  rw [mul_comm C]
  exact (le_div_iff₀ hC).mp hc

end TetrominoDeposition.Shells.Diameter
