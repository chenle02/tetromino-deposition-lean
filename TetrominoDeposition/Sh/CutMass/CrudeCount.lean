/- Le Chen. B2–B4, Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Early.Reader
public import TetrominoDeposition.Sh.CutMass.Early.Reach

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

namespace Polynomial

open Search

variable {d : Data} {m : Counts} {R : ℝ}

lemma count_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hN : Clocks P N) (d : Data) (D : ℝ) :
    AEStronglyMeasurable (fun ω => d.count D (N ω)) P := by
  obtain ⟨E,hE,he⟩ := pairReader d (slack d D)
  have h := (measurable_measure_prodMk_right (μ := Measure.count) hE).ennreal_toReal.comp hN.1
  refine h.aestronglyMeasurable.congr ?_
  filter_upwards [(depth_and_good hN).2] with ω hm
  have e : (fun x => (x, N ω)) ⁻¹' E = d.pairs D (N ω) :=
    Set.ext (he (N ω) hm).2
  exact congrArg (fun U => (Measure.count U).toReal) e

/-- Every encounter contributes just one bin-site pair. Bound both
coordinates with the same interval, irrespective of slack or offers. -/
lemma count_le (hm : good m) (hs : Short d m R) (ht : (d.T : ℝ) ≤ R)
    (h1 : 1 ≤ R) (hf : Starts d) (D : ℝ) :
    ‖d.count D m‖ ≤ 10^6 * R^2 := by
  let J := Finset.Icc (-⌊201*R⌋) ⌊201*R⌋
  have mem (z : ℤ) (h : |(z:ℝ)| ≤ 201*R) : z ∈ J := by
    rw [Finset.mem_Icc, neg_le, Int.le_floor, Int.cast_neg, neg_le, Int.le_floor]
    exact abs_le.mp h
  have sub : d.pairs D m ⊆ ↑(J ×ˢ J) := by
    rintro ix ⟨t,ht',hu,e,p,_,hp,_,hx,_⟩
    obtain ⟨ha,hb⟩ := faces d t e
    obtain ⟨hpr,_,hf',hs',_⟩ := cut_path hp.1 ha.2.1 ⟨ha.2.2.1,hb.2.2.1⟩
    obtain ⟨_,⟨i,hi,_⟩,_⟩ := hp.2
    have hx' := arrival_le (arrival_best hm d.A (pre d.T) (atLayer d t e) ix.2)
      (show d.A.offer i + pay (p.restrict (pre d.T) (atLayer d t e)) ∈ _ from
        ⟨_,hpr,⟨i,hs'.trans hi,rfl⟩,hf'.trans hx⟩)
    have hr := short_reached hm hs ht hf ha ix.2 (.inl (ne_bot_of_le_ne_bot WithBot.coe_ne_bot hx'))
    refine Finset.mem_product.mpr ⟨mem _ ?_,mem _ hr⟩
    rw [abs_le]
    constructor <;> linarith [ht'.1,ht'.2,hu.1,hu.2]
  have hj : (J.card:ℝ) ≤ 403*R := by
    have h0 : 0 ≤ ⌊201*R⌋ := Int.floor_nonneg.mpr (by positivity)
    unfold J
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [Int.floor_le (201*R)]
  unfold Data.count
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_mono (by rw [Measure.count_apply_finset]; exact ENNReal.natCast_ne_top _) (measure_mono sub)).trans ?_
  rw [Measure.count_apply_finset, ENNReal.toReal_natCast, Finset.card_product, Nat.cast_mul]
  exact (mul_self_le_mul_self (by positivity) hj).trans (by nlinarith [sq_nonneg R])

end Polynomial

end TetrominoDeposition.Sh.Cuts.Parts
