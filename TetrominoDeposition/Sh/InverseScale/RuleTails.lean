/-
Le Chen. T:sh-order. The word of the path rule: its law on every slab, its two one-sided
tails and the exponential moment (Chapter 20).
-/
module

public import TetrominoDeposition.Sh.InverseScale.Rule
public import TetrominoDeposition.Sh.InverseScale.Tails
public import TetrominoDeposition.Shells.SelectedInputs.ExpTail
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.InverseScale

open Graphical Cell

universe u

local instance wordSpace : MeasurableSpace (List ℤ) := ⊤

variable {n : Counts} {A B v C c κ : ℝ} {t : Time} {dir : Bool}

lemma pick_measurable (A : ℝ) (t : Time) (dir : Bool) : Measurable (pick A t dir) :=
  measurable_to_countable' fun w => pick_meas A t dir w

/-- The cost of a word: its input over the width and its loss over the height. -/
def cost (B v : ℝ) (t : Time) (w : List ℤ) : ℝ :=
  |(w.sum : ℝ)| / B ^ 2 + max ((t : ℝ) * v - reward 1 w) 0 / B

/-- Without the two tail events the cost is bounded. -/
lemma cost_le (hn : good n) (hB : 0 < B) (hκ : 0 ≤ κ) {z : ℝ} (hz : 0 ≤ z)
    (low : ¬z * B < t * v - flat n t 0) (up : ¬inverseExcess n t {0} v B z) :
    cost B v t (pick (κ * B) t dir n) ≤ 5 * z + 3 * κ := by
  obtain ⟨hl, hf⟩ := (near_iff hn).mp (pick_spec hn (by positivity : 0 ≤ κ * B) t dir).1
  set w := pick (κ * B) t dir n
  obtain ⟨q, hq⟩ := (link_self hn.1).mp hl
  have h₁ : t * v - w.length ≤ (z + κ) * B := by linarith [not_lt.mp low]
  have h₂ : |(w.sum : ℝ)| / (2 * B) ≤ (2 * z + κ) * B := by
    by_contra! h
    refine up ((inverse_over n t {0} v B z).mpr (over_route hn hq ?_))
    have e : 1 / B / 2 * |(w.sum : ℝ) - (0 : ℤ)| = |(w.sum : ℝ)| / (2 * B) := by
      rw [Int.cast_zero, sub_zero, div_div, one_div, mul_comm B 2, div_eq_inv_mul]
    rw [e]
    linarith
  have a₁ : max ((t : ℝ) * v - reward 1 w) 0 / B ≤ z + κ := by
    rw [div_le_iff₀ hB, reward_one]
    exact max_le h₁ (by positivity)
  have a₂ : |(w.sum : ℝ)| / B ^ 2 ≤ 4 * z + 2 * κ := by
    rw [div_le_iff₀ (by positivity)] at h₂ ⊢
    nlinarith
  unfold cost
  linarith

section Laws

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {b : ℝ → ℝ} {t₀ : ℝ}

lemma cost_tail (h : Clocks P N) (hT : AnchorInverseTails P N v b C c t₀) (ht : t₀ ≤ (t : ℝ))
    (hB : 0 < b t) (hκ : 0 ≤ κ) {z : ℝ} (hz : 1 ≤ z) :
    P.real {ω | 5 * z + 3 * κ < cost (b t) v t (pick (κ * b t) t dir (N ω))} ≤
      2 * C * Real.exp (-(c * z)) := by
  obtain ⟨h₁, h₂⟩ := hT t ht t le_rfl z hz
  have h₁ := (h₁ {0} (by
    rintro i rfl j rfl
    rw [sub_self, abs_zero]
    positivity)).2
  have h₂ := (h₂ 0).2
  set E := {ω | inverseExcess (N ω) t {0} v (b t) z}
  set F := {ω | z * b t < (t : ℝ) * v - run 1 (N ω) full 0 0 t 0}
  have hs : {ω | 5 * z + 3 * κ < cost (b t) v t (pick (κ * b t) t dir (N ω))} ≤ᵐ[P]
      (E ∪ F : Set Ω) := by
    filter_upwards [good_ae h] with ω hn hω
    by_contra hh
    have hh := not_or.mp hh
    exact (cost_le hn hB hκ (by linarith) hh.2 hh.1).not_gt hω
  calc _ ≤ P.real (E ∪ F) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)
    _ ≤ P.real E + P.real F := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- The exponential moment, with constants that depend on C, c and κ only. -/
lemma cost_exp (hC : 0 < C) (hc : 0 < c) (hκ : 0 ≤ κ) : ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts)
      (v : ℝ) (b : ℝ → ℝ) (t₀ : ℝ) (t : Time) (dir : Bool), Clocks P N →
      AnchorInverseTails P N v b C c t₀ → t₀ ≤ (t : ℝ) → 0 < b t →
      Integrable (fun ω => Real.exp (c' * cost (b t) v t (pick (κ * b t) t dir (N ω)))) P ∧
        ∫ ω, Real.exp (c' * cost (b t) v t (pick (κ * b t) t dir (N ω))) ∂P ≤ C' := by
  set k := 5 + 3 * κ with hk
  have k0 : 0 < k := by positivity
  have hd : 0 < c / k := by positivity
  set C₁ := max (2 * C) (Real.exp c)
  have hr : Real.exp (-(c / k / 2)) < 1 :=
    (Real.exp_lt_exp.mpr (by linarith [half_pos hd])).trans_eq Real.exp_zero
  refine ⟨max C₁ 1 * Real.exp (c / k / 2) / (1 - Real.exp (-(c / k / 2))), c / k / 2, ?_,
    half_pos hd, ?_⟩
  · have : 0 < max C₁ 1 := zero_lt_one.trans_le (le_max_right _ _)
    have : 0 < 1 - Real.exp (-(c / k / 2)) := by linarith
    positivity
  intro Ω _ P _ N v b t₀ t dir h hT ht hB
  have hm : Measurable fun ω => cost (b t) v t (pick (κ * b t) t dir (N ω)) :=
    (measurable_from_top (f := cost (b t) v t)).comp ((pick_measurable _ t dir).comp h.1)
  refine Shells.SelectedInputs.exp_of_tail hm.aemeasurable hd fun z hz => ?_
  have e : c / k * z = c * (z / k) := by ring
  rw [e]
  rcases le_total 1 (z / k) with h₁ | h₁
  · have hz' : 5 * (z / k) + 3 * κ ≤ z := by
      have : k * (z / k) = z := mul_div_cancel₀ z k0.ne'
      nlinarith
    calc _ ≤ P.real {ω | 5 * (z / k) + 3 * κ < cost (b t) v t (pick (κ * b t) t dir (N ω))} :=
          measureReal_mono fun ω hω => hz'.trans_lt hω
      _ ≤ 2 * C * Real.exp (-(c * (z / k))) := cost_tail h hT ht hB hκ h₁
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · calc _ ≤ (1 : ℝ) := measureReal_le_one
      _ ≤ Real.exp c * Real.exp (-(c * (z / k))) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- On every slab, and with an unused coin, the word has the law of the word from time zero. -/
lemma word_same (h : Clocks P N) (A : ℝ) (a t : Time) (y : ℤ) (dir : Bool) (ν : Measure Bool)
    [IsProbabilityMeasure ν] :
    IdentDistrib (fun p : Ω × Bool => pick A t dir (anchorSlab (N p.1) a t y))
      (fun ω => pick A t dir (N ω)) (P.prod ν) P := by
  have hp : MeasurePreserving Prod.fst (P.prod ν) P := measurePreserving_fst
  have h₁ : IdentDistrib (fun ω => pick A t dir (anchorSlab (N ω) a t y))
      (fun ω => pick A t dir (N ω)) P P := by
    have e := (slab_same h a y).comp (pick_measurable A t dir)
    refine IdentDistrib.trans (IdentDistrib.symm (IdentDistrib.of_ae_eq e.aemeasurable_fst ?_)) e
    filter_upwards [pick_slab h A a t y dir] with ω hω using hω.symm
  refine IdentDistrib.trans
    ⟨h₁.aemeasurable_fst.comp_quasiMeasurePreserving hp.quasiMeasurePreserving,
    h₁.aemeasurable_fst, ?_⟩ h₁
  have hm : AEMeasurable (fun ω => pick A t dir (anchorSlab (N ω) a t y))
      ((P.prod ν).map Prod.fst) := hp.map_eq.symm ▸ h₁.aemeasurable_fst
  have e := AEMeasurable.map_map_of_aemeasurable hm hp.measurable.aemeasurable
  rw [hp.map_eq] at e
  exact e.symm

/-- The word is a path of the original counts. -/
lemma word_moves (h : Clocks P N) (hA : 0 ≤ A) (a t : Time) (y : ℤ) (dir : Bool) :
    ∀ᵐ ω ∂P, let w := pick A t dir (anchorSlab (N ω) a t y)
      moves 1 (N ω) full a y (Ioc a (a + t)) w (y + w.sum) (reward 1 w) := by
  have hs : Clocks P (fun ω => shift y (N ω)) := (shifted_inputs (square_marks h) y).1
  filter_upwards [good_ae h, good_ae hs, pick_slab h A a t y dir] with ω hn hn' e
  have hl := (pick_spec (elapsed_good hn' a) hA t dir).1.1
  rw [← e, ← link_slab hn.1] at hl
  refine ⟨(link_iff hn.1 fun i u hu => ?_).mp hl, rfl⟩
  simp only [anchorSlab, elapsed, min_eq_left hu]

/-- The two directions have opposite means. -/
lemma mean_opposite (h : Clocks P N) (hA : 0 ≤ A) (t : Time) :
    ∫ ω, ((pick A t false (N ω)).sum : ℝ) ∂P = -∫ ω, ((pick A t true (N ω)).sum : ℝ) ∂P := by
  have hr := mirror_clocks h
  have e : ∫ ω, ((pick A t false (N ω)).sum : ℝ) ∂P =
      ∫ ω, -((pick A t true (reflectCounts (N ω))).sum : ℝ) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [good_ae h, good_ae hr] with ω hn hn'
    exact_mod_cast pick_reflect hn hn' hA t
  rw [e, integral_neg]
  have e' := ((same_clocks hr h).comp (pick_measurable A t true)).comp
    (measurable_from_top (f := fun w : List ℤ => (w.sum : ℝ)))
  exact congrArg Neg.neg e'.integral_eq

end Laws

end TetrominoDeposition.Sh.InverseScale
