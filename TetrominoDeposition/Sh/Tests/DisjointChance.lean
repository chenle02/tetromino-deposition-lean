/-
Le Chen. Chapter 20. The one-window rate bound. Adapted from Cell.PowerReturnChance
and PowerReturnExclude.
-/
module

public import TetrominoDeposition.Sh.Tests.DisjointKeys
public import TetrominoDeposition.Sh.Tests.LocalTail

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

open Cell Shells Anchor CuttingPlanarity
open Function
open scoped Classical

namespace SquareBK

open Cell.Competition Cell.DisjCert

open Cell.Return

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {I : ℝ → ℝ}

lemma zero_score {n : Counts} (hn : good n) (s : Time) (i : ℤ) :
    PaidScore n full s s i = 0 := by
  have he := ((pathMaxima 1 ⟨zero_le_one,le_rfl⟩).2 n hn full).1.1 s (initialLine 0)
  rw [PaidScore,straight,Sh.run,he.1.1 s le_rfl]
  simp [initialLine]

lemma same_site (h₀ : AnchorLaws.{u}) (h : Clocks P N) (t : Time) (y : ℤ) :
    IdentDistrib (fun ω => free (N ω) t y) (fun ω => free (N ω) t 0) P P := by
  let f := fun X : AnchorField => (X 0 (initialWindow t)).2 .output 0
  have mf : Measurable f := by fun_prop
  have e := ((h₀ 1 ⟨zero_lt_one,le_rfl⟩ Ω P N h).1 y).comp mf
  simp only [comp_def,f,shift,zero_add] at e
  exact e

lemma sq_flat_law (h₀ : AnchorLaws.{u}) (h : Clocks P N) {s t : Time} (hst : s ≤ t)
    (y : ℤ) (c : ℝ) : P {ω | c ≤ PaidScore (N ω) full s t y} =
      P {ω | c ≤ free (N ω) (t-s) 0} :=
  ((window_score h₀ h hst y 0).trans (same_site h₀ h _ y)).measure_mem_eq
    (measurableSet_Ici (a := c))

/-- The infimum form of the rate: a gain of β per unit time over j units has
chance at most exp(−j I(β)). -/
lemma sq_gain_le (hI : AnchorRate.{u} I) (h : Clocks P N) {β : ℝ} (hβ : 0 < β)
    {j : ℕ} (hj : 1 ≤ j) : gainProb P N β j ≤ Real.exp (-(j * I β)) := by
  obtain ⟨hpos,hglb,-⟩ := hI.1 Ω P N h β hβ
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have g : I β ≤ -(Real.log (gainProb P N β j) / j) := hglb.1 ⟨j,hj,rfl⟩
  have g' : Real.log (gainProb P N β j) ≤ -(j * I β) := by
    have := mul_le_mul_of_nonneg_left g hj'.le
    have e : (j:ℝ) * -(Real.log (gainProb P N β j) / j) = -Real.log (gainProb P N β j) := by
      field_simp
    linarith
  exact (Real.log_le_iff_le_exp (hpos j hj)).1 g'

/-- One flat-height event of the slab. Over the grid window from s₀ + a to
s₀ + b, inside a slab of L units, the chance that the flat height earns v times
the duration plus G is at most exp(−L I(G/L)). -/
theorem sq_window_chance (h₀ : AnchorLaws.{u}) (hI : AnchorRate.{u} I) (h : Clocks P N) (s₀ : Time)
    {a b L : ℕ} (hab : a ≤ b) (hbL : b ≤ L) {G : ℝ} (hG : 0 < G) (y : ℤ) :
    P {ω | anchorSpeed P N 0 * ((b - a : ℕ) : ℝ) + G ≤
        PaidScore (N ω) full (s₀ + (a : Time)) (s₀ + (b : Time)) y} ≤
      ENNReal.ofReal (Real.exp (-(L * I (G/L)))) := by
  rcases hab.eq_or_lt with rfl | hlt
  · refine (measure_mono_ae (t := ∅) ?_).trans (by simp)
    filter_upwards [search_event h] with ω hω hmem
    have hmem' : anchorSpeed P N 0 * ((a - a : ℕ) : ℝ) + G ≤
      PaidScore (N ω) full (s₀ + (a : Time)) (s₀ + (a : Time)) y := hmem
    rw [zero_score hω.1, Nat.sub_self, Nat.cast_zero, mul_zero, zero_add] at hmem'
    exact absurd hmem' (not_le.2 hG)
  obtain ⟨j,hj⟩ : ∃ j, j = b - a := ⟨_,rfl⟩
  have hj1 : 1 ≤ j := by omega
  have hjL : j ≤ L := by omega
  have hj' : (0:ℝ) < j := by exact_mod_cast hj1
  have hjL' : (j:ℝ) ≤ L := by exact_mod_cast hjL
  have hL' : (0:ℝ) < L := hj'.trans_le hjL'
  have hst : s₀ + (a : Time) ≤ s₀ + (b : Time) := by gcongr
  have hdur : s₀ + (b : Time) - (s₀ + (a : Time)) = (j : Time) := by
    rw [add_tsub_add_eq_tsub_left, hj, Nat.cast_tsub]
  rw [sq_flat_law h₀ h hst y, hdur, ← hj, ← ofReal_measureReal (measure_ne_top P _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : anchorSpeed P N 0 * (j:ℝ) + G = (anchorSpeed P N 0 + G/j) * j := by
    field_simp
  rw [e]
  refine (sq_gain_le hI h (div_pos hG hj') hj1).trans (Real.exp_le_exp.2 ?_)
  have r := rate_ray hI.2.2.2.1 hI.2.1 (div_pos hG hL') (div_le_div_of_nonneg_left hG.le hj' hjL')
  have r' : I (G/L) * L ≤ I (G/j) * j := by
    have := mul_le_mul_of_nonneg_right r (show (0:ℝ) ≤ j * L / G by positivity)
    calc I (G/L) * L = I (G/L) * (G/j) * (j * L / G) := by field_simp
      _ ≤ I (G/j) * (G/L) * (j * L / G) := this
      _ = I (G/j) * j := by field_simp
  linarith

/-- One output and one grid window: the flat height exceeds by g, up to the
rounding, with chance at most exp(−L I(x)) when g − 2v is at least x L. -/
lemma sq_place_chance (h₀ : AnchorLaws.{u}) (hI : AnchorRate.{u} I) (h : Clocks P N) (s₀ : Time)
    {i : ℤ} {w L : ℕ} (hL : 1 ≤ L) {g x : ℝ} (hx : 0 < x)
    (hg : x * L ≤ g - 2 * anchorSpeed P N 0) {p : ℤ × ℕ × ℕ} (hp : p ∈ places i w L) :
    P {ω | anchorSpeed P N 0 * ((p.2.2 - p.2.1 : ℕ) : ℝ) +
          (g - 2 * anchorSpeed P N 0) ≤
        PaidScore (N ω) full (s₀ + (p.2.1 : Time)) (s₀ + (p.2.2 : Time)) p.1} ≤
      ENNReal.ofReal (Real.exp (-(L * I x))) := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hG := (mul_pos hx hL').trans_le hg
  obtain ⟨hab,hbL⟩ := places_window hp
  refine (sq_window_chance h₀ hI h s₀ hab hbL hG p.1).trans (ENNReal.ofReal_le_ofReal ?_)
  have hxG := (le_div_iff₀ hL').2 hg
  have := hI.2.2.1 (mem_Ici.2 hx.le) (mem_Ici.2 (hx.le.trans hxG)) hxG
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left this hL'.le))

end SquareBK

end TetrominoDeposition.Sh.AnchorTest
