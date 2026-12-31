/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Loss for one
crossing and exponential decay for many disjoint crossings. Adapted from Shells.Interior,
CheapRare.
-/
module

public import TetrominoDeposition.Sh.UprightBandsProofLower
public import TetrominoDeposition.Shells.Interior.CheapPanel
public import TetrominoDeposition.Shells.Interior.CheapRare

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior.BarBand

open Cell (AxisZ)

open Variables (Scales)
open Sh.Upright (ForceBounds)
open Sh.Upright.Slab (model carry_cost two)
open Graphical (Counts Clocks)
open PanelShift (slide)

universe u

variable {S : Scales} {v K H δ : ℝ}

/-- Recenter at one unit past the end. A single loss event there precludes
every cheap start in the indicated interval, with no terminal restriction. -/
lemma loss (hf : ForceBounds.{u} S v) (hK : 0 < K) (hH : 0 < H) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ t : ℝ in atTop, ∀ (a : ℝ) (y : ℤ),
      ∀ J : Set ℤ, J ⊆ siteWindow y (K*S.W t) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Ω → Counts}, Clocks P N →
        ∀ B, Reads (fun X => ∃ q, BoxCrossing v a (a+t) (H*S.B t) J X q) B →
          (law P N).real B ≤ 1-p := by
  obtain ⟨D,p,t₁,_,hp,_,hh⟩ := hf K H hK hH
  refine ⟨p,hp,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop t₁]
    with t ht ht₁ a y J hj Ω _ P _ N hn B hb
  have h := model hn
  obtain ⟨M,hm,he⟩ := h.atCut (a+t+1)
  obtain ⟨hl,hp'⟩ := (hh t ht₁ 1 _ _ (unit_panel a ht) y _ _ M hm).2
  rw [transport hn hb.1]
  refine le_trans ?_ ((measureReal_compl₀ hl).trans_le ?_)
  · apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [h.regular,he] with ω hω hw hB hL
    obtain ⟨q,⟨hq,hc⟩,hc'⟩ := (hb.2 _ hω).mp hB
    have hi : q.start ∈ J := by
      rw [cheap_start (CuttingPlanarity.cutting _) hq]
      exact hc' _ ⟨.inl rfl,hq.2.1.le,hq.2.1.symm.le.trans hq.1.2.2.1⟩
    have hq' := hw.pull (show time (after (a+t)) < a+t+1 from lt_add_one _) hq
    have hh' := hL _ hq' (hj hi) (fun _ _ => trivial)
    rw [carry_cost] at hh'
    exact (not_lt_of_ge hc) hh'
  · rw [probReal_univ]
    exact sub_le_sub_left hp' _

lemma rare (hf : ForceBounds.{u} S v) (hK : 0 < K) (hH : 0 < H) (hδ : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ t : ℝ in atTop, ∀ (a : ℝ) (y : ℤ),
      ∀ J : Set ℤ, J.Finite → J ⊆ siteWindow y (K*S.W t) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Ω → Counts}, Clocks P N →
        (P.prod P).real {ω | ManyCrossings v a (a+t) (H*S.B t) J k (two N ω)} ≤ δ := by
  obtain ⟨p,hp,hs⟩ := loss hf hK hH
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (le_max_left (0:ℝ) (1-p)) (max_lt zero_lt_one (sub_lt_self _ hp))
  obtain ⟨k,hk,hsmall⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hlim.eventually (gt_mem_nhds hδ))).exists
  refine ⟨k,hk,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hs] with t ht h a y J hJ hj Ω _ P _ N hn
  have := (grids hn).probability
  obtain ⟨A,B,ha,hb,he⟩ := comparison hn v a (a+t) (lt_add_of_pos_right _ ht) J hJ (H*S.B t) k hk
  have hsingle := (h a y J hj hn B hb).trans (le_max_right 0 (1-p))
  have hmany : (law P N).real A ≤ ((law P N).real B)^k := by
    rw [measureReal_def,measureReal_def,← ENNReal.toReal_pow]
    exact ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top _ _)) he
  refine le_trans ?_ (hmany.trans ((pow_le_pow_left₀ measureReal_nonneg hsingle k).trans
    (le_of_lt hsmall)))
  rw [transport hn ha.1]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [(model hn).regular] with ω hω using (ha.2 _ hω).mpr

end TetrominoDeposition.Shells.Interior.BarBand
