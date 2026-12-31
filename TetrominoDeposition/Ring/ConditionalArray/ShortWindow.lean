/-
Le Chen. Enlarging short windows through the first duration. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.CoverWord

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Passages

open Graphical Lift Confined Box Returns

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval} {L : ℕ} [NeZero L]
  {B : ℝ → ℝ} {v K p A D r T t₀ a b R F c : ℝ} {s t : Time} {j : ℕ}

/-- A shorter prefix can only decrease the uncentred height. Staying
pays for its lower bound. This includes a zero duration. -/
lemma short_window {n : Counts} {m : Cell.Bits} (hn : regular n) (hL : 3 ≤ L)
    (hst : s ≤ t) (hs : (t:ℝ)-s ≤ t₀) (hv : 0 ≤ v) {e : ℝ} (he : v*t₀ ≤ e)
    (u : Time) (hu : (u:ℝ)-s = t₀)
    (h : whole (sliceWord L n m s u) (v*t₀) e) :
    whole (sliceWord L n m s t) (v*((t:ℝ)-s)) (2*e) := by
  have htu : t ≤ u := NNReal.coe_le_coe.mp (by linarith only [hs,hu])
  have hd := mul_nonneg hv (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
  have hs' := (mul_le_mul_of_nonneg_left hs hv).trans he
  intro x hx
  have hhi := (h x hx).1
  rw [slice_append L hn m hst htu,run_append] at hhi
  have hg := run_grows (window_fits hL n m t u) (run (sliceWord L n m s t) 0) (x : ZMod L)
  change run (sliceWord L n m s t) 0 (x : ZMod L) ≤
    run (sliceWord L n m t u) (run (sliceWord L n m s t) 0) (x : ZMod L) at hg
  obtain ⟨q,hq,hp⟩ := word_stays (sliceWord L n m s t) x
  have hq' : (0:ℝ) ≤ q := by exact_mod_cast hq
  exact ⟨by linarith only [hhi,hg,hd,he],q,{x},hp,by linarith only [hs',hd,hq']⟩

lemma short_risk (hm : MarkedClocks α P N M) (hL : 3 ≤ L) (hst : s ≤ t)
    (hs : (t:ℝ)-s ≤ t₀) (hv : 0 ≤ v) {e G : ℝ} (he : v*t₀ ≤ e)
    (u : Time) (hu : (u:ℝ)-s = t₀)
    (h : P.real {ω | ¬ whole (sliceWord L (N ω) (M ω) s u) (v*t₀) e} ≤ G) :
    P.real {ω | ¬ whole (sliceWord L (N ω) (M ω) s t) (v*((t:ℝ)-s)) (2*e)} ≤ G := by
  refine le_trans ?_ h
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [regular_ae hm.1] with ω hn
  exact fun bad good => bad (short_window hn hL hst hs hv he u hu good)

end TetrominoDeposition.Ring.Passages
