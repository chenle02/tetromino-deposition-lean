/-
Le Chen. Tightness of the weight needed on a band of duration t/8. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CheapScale
public import TetrominoDeposition.Shells.Diameter.PowerRatios
public import TetrominoDeposition.Shells.Diameter.Association

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Diameter (Data power_width_linear site_finite)
open Filter MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

lemma cheap (D : Data Ω) (hf : BandFlow) (ht : CrossingTransfer D.μ D.v)
    (hp : Force D.law D.read D.S D.v) (hq : Quiet D) :
    ∀ K : ℝ, 1 ≤ K → ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 0 < k ∧
      ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, ∀ y : ℤ,
        D.law.real {ω | ¬ Light a (a+t/8) D.v (K*D.B t)
          (siteWindow y (K*D.W t)) (D.read ω) k} ≤ δ := by
  intro K hK δ hδ
  obtain ⟨k,hk,h⟩ := cheap_scale D hf ht hp hq (show 0 < K*8 by linarith) hδ
  obtain ⟨s,hs⟩ := eventually_atTop.1 h
  refine ⟨k,hk,?_⟩
  filter_upwards [eventually_ge_atTop (8*s),eventually_ge_atTop (8*D.S.t₀)]
    with t hts htt a y
  have h₀ : D.S.t₀ ≤ t/8 := by linarith only [htt]
  have ht₀ := zero_lt_one.trans_le (D.physical.t₀_ge.trans h₀)
  have ht' : t/8 ≤ t := by linarith only [ht₀]
  have hr : t/(t/8) = 8 := by
    rw [div_eq_iff (ne_of_gt ht₀)]
    ring
  have hw : D.W t ≤ 8*D.W (t/8) := by
    simpa only [hr] using power_width_linear D.physical h₀ ht'
  have hb : D.B t ≤ 8*D.B (t/8) := by
    have hh := (D.physical.ratios (t/8) t h₀ ht').2.2
    rw [hr] at hh
    exact (div_le_iff₀ (D.physical.pos _ ht₀)).mp
      (hh.trans (by rw [Real.sqrt_le_iff]; norm_num))
  refine hs (t/8) (by linarith only [hts]) a y _ (site_finite _ _) ?_ _ ?_
  · intro i hi
    rw [mul_assoc]
    exact le_trans hi (mul_le_mul_of_nonneg_left hw (zero_le_one.trans hK))
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (zero_le_one.trans hK)

end TetrominoDeposition.Shells.Interior
