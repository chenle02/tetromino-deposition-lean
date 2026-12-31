/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Gains/Pay.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.SiteRedraw
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.Layer

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.Gains

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical

universe u

open Cell (ClockField fieldOf)
open Cell.Redraw (gate failed)

/-- At a fixed site, select one test list and keep the charge on that
site after resampling. We take the whole space for the prefix gate. -/
lemma price (hr : Replay.BarRange.{u}) {om : ℝ} (ho : 0 < om) (ho' : om < 1) :
    ∃ J D c : ℝ, 0 < J ∧ 1 ≤ D ∧ 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ (t s : Time), 0 < s → s ≤ t →
      ∀ (n : ℕ) (a : ℤ) (m : ℕ),
      (∑' i : ℤ, P (failure N t s n a m i)) ≤
        ∑' j : ℕ, if 32 * (2:ℝ)^m ≤ D * 2^j then
          ENNReal.ofReal (J * Real.exp (-c * ((2:ℝ)^j)^(1-om))) *
            M t s n a (D*2^j) P N else 0 := by
  obtain ⟨K,c,hK,hc,ht⟩ := tests hr om ho ho'
  obtain ⟨J,D,c',hJ,hD,_,hc',hmain⟩ :=
    site_redraw hr om ho ho' (1/32) K c (by norm_num) (by linarith) hc
  refine ⟨J,D,c',zero_lt_one.trans_le hJ,hD,hc',?_⟩
  intro Ω _ P _ N hN t s hs hst n a m
  let q := fun j : ℕ => ENNReal.ofReal (J * Real.exp (-c' * ((2:ℝ)^j)^(1-om)))
  let E := fun (i : ℤ) (j : ℕ) => {w | atSite (N w) t s n a (D*2^j) i}
  have hm : 1 ≤ 32 * (2:ℝ)^m :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  have hi (i : ℤ) : P (failure N t s n a m i) ≤
      ∑' j : ℕ, if 32 * (2:ℝ)^m ≤ D * 2^j then q j * P (E i j) else 0 := by
    obtain ⟨Ψ,hΨ,hbad⟩ := ht Ω P N hN s i m
    have h := hmain Ω P N hN t s hs hst n a i (32*2^m) hm _ _ _ Ψ hΨ univ MeasurableSet.univ
    have eg : gate N (fun _ => full) s univ = univ := by ext; simp [gate]
    rw [eg,univ_inter,site_prob hN hst] at h
    refine le_trans ?_ (h.trans_eq ?_)
    · refine measure_mono_ae ?_
      filter_upwards [hbad] with w hw hmem
      exact ⟨hw hmem.1,hmem.2⟩
    · refine tsum_congr fun j => ?_
      rw [site_prob hN hst]
      simp only [mem_univ,true_and,q,E]
  refine (tsum_le_tsum hi).trans ?_
  rw [tsum_comm]
  refine tsum_le_tsum fun j => ?_
  by_cases h : 32 * (2:ℝ)^m ≤ D * 2^j
  · simp only [h,↓reduceIte]
    rw [ENNReal.tsum_mul_left, M, count_sum hN hst]
    exact le_rfl
  · simp [h]

end TetrominoDeposition.Sh.UprightSpatial.Moments.Gains
