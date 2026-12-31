/-
Le Chen. Exponential decay for disjoint cheap band crossings. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CheapPanel
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Diameter (Data slab)
open MeasureTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma cheap_rare (ht : CrossingTransfer D.μ D.v) (hp : Force D.law D.read D.S D.v)
    {K H δ : ℝ} (hK : 0 < K) (hH : 0 < H) (hδ : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, ∀ y : ℤ,
      ∀ J : Set ℤ, J.Finite → J ⊆ siteWindow y (K*D.W t) →
      D.law.real {ω | ManyCrossings D.v a (a+t) (H*D.B t) J k (D.read ω)} ≤ δ := by
  obtain ⟨p,hh,hs⟩ := hp K H hK hH
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (le_max_left (0:ℝ) (1-p)) (max_lt zero_lt_one (sub_lt_self _ hh))
  obtain ⟨k,hk,hsmall⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hlim.eventually (gt_mem_nhds hδ))).exists
  refine ⟨k,hk,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hs] with t ht₀ h a y J hJ hj
  obtain ⟨A,B,ha,hb,he⟩ := ht a (a+t) (lt_add_of_pos_right _ ht₀) J hJ (H*D.B t) k hk
  have hsingle : D.μ.real B ≤ max 0 (1-p) := by
    rw [D.transport hb.1]
    refine le_trans ?_ ((h a y).trans (le_max_right _ _))
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [D.support] with ω hω hmem
    obtain ⟨q,⟨hq,hc⟩,hw⟩ := (hb.2 _ hω.1).mp hmem
    refine ⟨q,hq,hj ?_,hc⟩
    rw [cheap_start (D.cut _ hω.1) hq]
    exact hw _ ⟨.inl rfl,hq.2.1.le,hq.2.1.symm.le.trans hq.1.2.2.1⟩
  have hmany : D.μ.real A ≤ (D.μ.real B)^k := by
    rw [measureReal_def,measureReal_def,← ENNReal.toReal_pow]
    exact ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top _ _)) he
  refine le_trans ?_ (hmany.trans ((pow_le_pow_left₀ measureReal_nonneg hsingle k).trans
    (le_of_lt hsmall)))
  rw [D.transport ha.1]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω using (ha.2 _ hω.1).mpr

end TetrominoDeposition.Shells.Interior
