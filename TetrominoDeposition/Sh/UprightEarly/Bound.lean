/- Le Chen. I12b. Readers and a deterministic rectangle bound. Cf. CutMass.CrudeCount. -/
module

public import TetrominoDeposition.Sh.UprightEarly.Embedding
public import TetrominoDeposition.Sh.UprightEarly.Tail

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

open Graphical Shells
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

variable {d : Data} {m : Counts} {R : ℝ}

lemma count_meas (A : UprightPaths.{u}) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hN : Clocks P N) (d : Data) (D : ℝ) :
    AEStronglyMeasurable (fun ω => d.count D (N ω)) P := by
  obtain ⟨E,hE,he⟩ := pairReader A d (d.slack D)
  have h := (measurable_measure_prodMk_right (μ := Measure.count) hE).ennreal_toReal.comp hN.1
  refine h.aestronglyMeasurable.congr ?_
  filter_upwards [(depth_and_good hN).2] with ω hm
  have e : (fun x => (x, N ω)) ⁻¹' E = d.pairs (d.slack D) (N ω) :=
    Set.ext (he (N ω) hm)
  exact congrArg (fun U => (Measure.count U).toReal) e


lemma frame {K J h : ℝ} (hs : d.Sizes m K J) {ix : Index} (hx : ix ∈ d.pairs h m) :
    |(ix.1 : ℝ)| ≤ (d.H : ℝ)+1 ∧ |(ix.2 : ℝ)| ≤ K := by
  obtain ⟨t,ht,ht',e,p,_,hp,_,he,_⟩ := hx
  obtain ⟨hi,hl,hu⟩ := onLayer (d := d) ht' e
  refine ⟨abs_le.mpr ⟨by linarith [ht.2,ht'.1,show (0:ℝ) ≤ d.H from d.H.2],by linarith [ht.1,ht'.2]⟩,
    hs.1.2 ⟨p,hp.1,near_start hp,atLayer d t e,⟨hi,?_,?_⟩,?_⟩⟩
  · exact hp.1.2.1.trans_le hl
  · exact hu.trans_eq hp.1.2.2.symm
  · rw [← he]; rfl

theorem readers (A : UprightPaths.{u}) : Readers := by
  refine ⟨?_,portPair A⟩
  intro d h
  obtain ⟨E,hE,he⟩ := pairReader A d h
  obtain ⟨K,J,_,_,hz⟩ := sizeVersions A d
  refine ⟨E,hE,fun m hm => ⟨?_,he _ hm⟩⟩
  exact ((box_finite ((d.H:ℝ)+1)).prod (box_finite (K m))).subset fun _ hi =>
    frame (hz _ hm) hi

lemma count_le {K L : ℝ} (hs : d.Sizes m K L) (ht : (d.H : ℝ) ≤ R)
    (h1 : 1 ≤ R) (hk : K ≤ 3000*R) (D : ℝ) :
    ‖d.count D m‖ ≤ 10^8 * R^2 := by
  let J := Finset.Icc (-⌊3000*R⌋) ⌊3000*R⌋
  have mem (z : ℤ) (h : |(z:ℝ)| ≤ 3000*R) : z ∈ J := by
    rw [Finset.mem_Icc, neg_le, Int.le_floor, Int.cast_neg, neg_le, Int.le_floor]
    exact abs_le.mp h

  have sub : d.pairs (d.slack D) m ⊆ ↑(J ×ˢ J) := by
    intro ix hi
    obtain ⟨ha,hb⟩ := frame hs hi
    exact Finset.mem_product.mpr ⟨mem _ (ha.trans (by linarith)),mem _ (hb.trans hk)⟩
  have hj : (J.card:ℝ) ≤ 6001*R := by
    have h0 : 0 ≤ ⌊3000*R⌋ := Int.floor_nonneg.mpr (by positivity)
    unfold J
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [Int.floor_le (3000*R)]
  unfold Data.count
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_mono (by rw [Measure.count_apply_finset]; exact ENNReal.natCast_ne_top _) (measure_mono sub)).trans ?_
  rw [Measure.count_apply_finset, ENNReal.toReal_natCast, Finset.card_product, Nat.cast_mul]
  exact (mul_self_le_mul_self (by positivity) hj).trans (by nlinarith [sq_nonneg R])

end TetrominoDeposition.Sh.Upright.Cuts
