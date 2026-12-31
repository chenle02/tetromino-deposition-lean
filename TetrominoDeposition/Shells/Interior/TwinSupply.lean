/-
Le Chen. Uniform control for all records from the initial window. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab spliceFace splicePanel)
open Variables (Scales)

open Diameter (grid grid_card power_width_linear power_width_pos)
open scoped Topology

def twinRate (K : ℝ) (m : ℕ) := 3*(K*m+1)*Real.exp (-(m:ℝ))

lemma twin_rate_small (K : ℝ) : Tendsto (twinRate K) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul K).add
    Real.tendsto_exp_neg_atTop_nhds_zero
  have he := (h.const_mul 3).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [mul_zero,add_zero] at he
  refine he.congr fun m => ?_
  simp only [comp_apply,twinRate,pow_one]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma twin_supply {K : ℝ} (hK : 0 ≤ K) :
    ∃ L r : ℝ, 0 < L ∧ D.S.t₀ ≤ r ∧ ∀ (m : ℕ), 0 < m → ∀ t, r ≤ t → ∀ a,
      D.law.real {ω | ¬ TwinControl (D.read ω) a t D.v (K*D.W (m*t))
        (D.W t) (D.B t) L m} ≤ twinRate K m := by
  obtain ⟨C,r,hC,hr,hb⟩ := D.bin_supply
  refine ⟨C+1,r,by positivity,hr,?_⟩
  intro m hm t ht a
  obtain ⟨Z,hZ,he⟩ := hb t ht a m
  have h₀ := zero_lt_one.trans_le (D.physical.t₀_ge.trans (hr.trans ht))
  have hW := power_width_pos D.physical h₀
  have hR : D.W (m*t) ≤ m*D.W t := by
    have ht' := le_mul_of_one_le_left h₀.le (Nat.one_le_cast.mpr hm)
    have hu := power_width_linear D.physical (hr.trans ht) ht'
    rwa [mul_div_cancel_right₀ _ h₀.ne'] at hu
  let I := grid (K*m+1)
  let E (i : ℤ) := {X : AxisZ | ∃ b : ℕ → ℤ, b 0 = i ∧
    C*m + (1/8)*variation m b < ∑ j ∈ Finset.range m, Z j (b j) X}
  have hu : D.μ.real (⋃ i ∈ I, E i) ≤ twinRate K m := by
    refine (measureReal_biUnion_finset_le I E).trans
      ((Finset.sum_le_sum (fun i _ => he i)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (grid_card (le_add_of_nonneg_left (mul_nonneg hK (Nat.cast_nonneg m)))) (Real.exp_pos _).le
  refine le_trans ?_ hu
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply D.meas.aemeasurable _)
  filter_upwards [D.support,hZ] with ω hω hz
  intro hbad
  by_contra hn
  apply hbad
  intro p hp hs
  have hi := twin_initial hK hW hR (D.cut _ hω.1) hp hs
  refine twin_variation (Z := fun j i => Z j i (D.read ω)) h₀ hW (D.cut _ hω.1) hp hz ?_
  exact le_of_not_gt fun hu => hn (mem_iUnion₂.mpr ⟨_,hi,_,rfl,hu⟩)

end TetrominoDeposition.Shells.Interior
