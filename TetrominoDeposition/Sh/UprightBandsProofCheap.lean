/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. A uniform
integer bound with the scales taken at the full duration. Adapted from Shells.Interior,
CheapScale, Cheap.
-/
module

public import TetrominoDeposition.Sh.UprightBandsProofPacking
public import TetrominoDeposition.Sh.UprightBandsProofLoss
public import TetrominoDeposition.Shells.Diameter.Association

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior.BarBand

open Cell (AxisZ)

open Variables (Scales)
open Diameter (power_width_linear site_finite)
open Sh.Upright (ForceBounds SupportBounds SlabCosts)
open Sh.Upright.Slab (model two)
open Graphical (Counts Clocks)

universe u

variable {S : Scales} {g : ℝ → ℝ} {K δ : ℝ}

lemma cheap_scale (paths : Sh.UprightPaths.{u}) (hS : S.Physical g)
    (hs : SupportBounds S g) (hc : SlabCosts.{u} S g)
    (hf : ForceBounds.{u} S (g 0)) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, ∀ y : ℤ,
      ∀ J : Set ℤ, J.Finite → J ⊆ siteWindow y (K*S.W t) →
      ∀ d : ℝ, d ≤ K*S.B t →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Ω → Counts}, Clocks P N →
        (P.prod P).real {ω | ¬ Light a (a+t) (g 0) d J (two N ω) k} ≤ δ := by
  obtain ⟨R,hR,hr⟩ := lower paths hS hs hc hK (half_pos hδ)
  obtain ⟨k,hk,hs⟩ := rare hf hK (show 0 < 2*K+R by positivity) (half_pos hδ)
  refine ⟨2*k,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hr,hs] with t ht hl hu a y J hJ hj d hd Ω _ P _ N hn
  have hB := hS.pos _ ht
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    ((add_le_add (hl a y (model hn)) (hu a y J hJ hj hn)).trans_eq (add_halves δ)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [(model hn).regular] with ω hω hbad
  have hx := CuttingPlanarity.cutting (two N ω)
  obtain ⟨p,hp,ha,hp'⟩ := (alternative _ hω hx a (a+t)
    (lt_add_of_pos_right _ ht) J hJ (g 0) d _ (by positivity : 0 < 2*k)).resolve_left hbad
  apply or_iff_not_imp_left.mpr
  intro hgood
  have hb : Packed a (a+t) (g 0) (K*S.B t) J (two N ω) (2*k) :=
    ⟨p,hp,ha,hp'.trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))⟩
  change ManyCrossings (g 0) a (a+t) ((2*K+R)*S.B t) J k (two N ω)
  rw [add_mul,mul_assoc]
  exact cheap_many (by positivity) hb
    (fun q hq hi => not_not.mp hgood q hq (hj hi)) (fun _ h => cheap_start hx h)

lemma cheap (paths : Sh.UprightPaths.{u}) (hS : S.Physical g)
    (hs : SupportBounds S g) (hc : SlabCosts.{u} S g)
    (hf : ForceBounds.{u} S (g 0)) (hK : 1 ≤ K) (hδ : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, ∀ y : ℤ,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Ω → Counts}, Clocks P N →
        (P.prod P).real {ω | ¬ Light a (a+t/8) (g 0) (K*S.B t)
          (siteWindow y (K*S.W t)) (two N ω) k} ≤ δ := by
  obtain ⟨k,hk,h⟩ := cheap_scale paths hS hs hc hf (show 0 < K*8 by linarith) hδ
  obtain ⟨s,hs'⟩ := eventually_atTop.1 h
  refine ⟨k,hk,?_⟩
  filter_upwards [eventually_ge_atTop (8*s),eventually_ge_atTop (8*S.t₀)] with t hts htt a y
  have h₀ : S.t₀ ≤ t/8 := by linarith only [htt]
  have ht₀ := zero_lt_one.trans_le (hS.t₀_ge.trans h₀)
  have ht' : t/8 ≤ t := by linarith only [ht₀]
  have hr : t/(t/8) = 8 := by
    rw [div_eq_iff (ne_of_gt ht₀)]
    ring
  have hw : S.W t ≤ 8*S.W (t/8) := by
    simpa only [hr] using power_width_linear hS h₀ ht'
  have hb : S.B t ≤ 8*S.B (t/8) := by
    have hh := (hS.ratios (t/8) t h₀ ht').2.2
    rw [hr] at hh
    exact (div_le_iff₀ (hS.pos _ ht₀)).mp
      (hh.trans (by rw [Real.sqrt_le_iff]; norm_num))
  intro Ω _ P _ N hn
  refine hs' (t/8) (by linarith only [hts]) a y _ (site_finite _ _) ?_ _ ?_ hn
  · intro i hi
    rw [mul_assoc]
    exact le_trans hi (mul_le_mul_of_nonneg_left hw (zero_le_one.trans hK))
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (zero_le_one.trans hK)

end TetrominoDeposition.Shells.Interior.BarBand
