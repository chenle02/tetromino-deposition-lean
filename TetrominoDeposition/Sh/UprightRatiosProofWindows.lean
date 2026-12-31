/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. The simultaneous penalty
and flat lower test in physical units. The measurable slab tests use
Cell.PhysicalModulus.penWinPred.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofUnits
public import TetrominoDeposition.Cell.PhysicalModulusCellTest
public import TetrominoDeposition.Cell.ScoreMGF
public import TetrominoDeposition.Cell.FixedTailsTilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

open Cell.PhysicalModulus (penWinPred)
universe u
variable {g B : ℝ → ℝ}

def tests (n : Counts) (v b u : ℝ) (t : Time) (z : ℝ) : Prop :=
  penWinPred n M v b u 0 t z ∧
    (t:ℝ) * v - Cell.lineScore n M 0 (Cell.initialWindow t) .output 0 ≤ u*b

def WindowTail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Counts) (v : ℝ) (B : ℝ → ℝ) (t₀ C c : ℝ) : Prop :=
  ∀ t : Time, t₀ ≤ (t:ℝ) → ∀ z u : ℝ, 1 ≤ u →
    P.real {ω | ¬ tests (N ω) v (B t) u t z} ≤ C * Real.exp (-(c*u))

def Windows (v B : ℝ → ℝ) : Prop :=
  ∃ t₀ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → WindowTail P N (v 0) B t₀ C c

lemma upper_test {n : Counts} (hn : good n) {t : Time} {z u : ℝ} (hu : 1 ≤ u)
    (hB : Cell.PhysicalScaleProps g B) (ht : 0 < (t:ℝ))
    (hw : ¬ ∃ s : Time, s ≤ t ∧ ∃ y ∈ {y : ℤ | |(y:ℝ)-z| ≤ width B t ^ 2},
      ∃ (x : ℤ) (q : ℝ), best (3/4) n full s t x y = ↑q ∧
        u/16 * B t < q - ((t:ℝ)-s) * g 0 + |(x:ℝ)-y|/(2*B t)) :
    penWinPred n M (velocity g 0) (width B t) u 0 t z := by
  intro x y q hy hq
  obtain ⟨r,hr,-⟩ := Cell.optimal_weight hn zero_le
    (mt Cell.passage_bot.mp (Set.ne_empty_iff_nonempty.mpr ⟨q,hq⟩))
  have hqr : (q:ℝ) ≤ r := by exact_mod_cast ((Cell.passage_coe hn zero_le).mp hr).2 hq
  have he := (barConversion.2 n hn).2.1 0 t zero_le x y
  rw [hr, WithBot.map_coe] at he
  have hl := le_of_not_gt fun h => hw ⟨0,zero_le,y,hy,x,(r:ℝ)/4,he,h⟩
  have hb := hB.1 _ ht
  have hw₀ := (units hB).1 _ ht
  have hw₁ := (width_bounds hB ht).1
  have hp : |(x:ℝ)-y|/(2*width B t) ≤ 4 * (|(x:ℝ)-y|/(2*B t)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hw₁ (abs_nonneg ((x:ℝ)-y))]
  rw [velocity_zero]
  linarith only [hp,hqr,hl,mul_le_mul_of_nonneg_left hw₁ (zero_le_one.trans hu)]

/-- The new width is at most B. The conversion of the value and the
reverse factor of four in the width together cost at most sixteen. -/
lemma windows (hB : Cell.PhysicalScaleProps g B) (h : FixedTails.{u} (g 0) B) :
    Windows.{u} (velocity g) (width B) := by
  obtain ⟨C,c,t₀,hC,hc,ht₀,h⟩ := h
  refine ⟨t₀,max (C+C) (Real.exp c),c/16,lt_max_of_lt_left (by positivity),by positivity,?_⟩
  intro Ω _ P _ N hn t ht z u hu
  by_cases hsmall : u < 16
  · refine (measureReal_le_one).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.one_le_exp_iff]
    nlinarith
  have hu' : 1 ≤ u/16 := by linarith
  have ht' := one_pos.trans_le (ht₀.trans ht)
  have hw' := (units hB).1 _ ht'
  obtain ⟨h₁,h₂⟩ := h Ω P N hn t ht (u/16) hu'
  specialize h₁ {y : ℤ | |(y:ℝ)-z| ≤ width B t ^ 2} (by
    intro i hi j hj
    simp only [Set.mem_ofPred_eq] at hi hj
    have hi' := abs_le.mp hi
    have hj' := abs_le.mp hj
    have ha := pow_le_pow_left₀ hw'.le (width_bounds hB ht').2 2
    rw [abs_le]
    constructor <;> linarith only [hi'.1,hi'.2,hj'.1,hj'.2,ha])
  specialize h₂ t le_rfl
  rw [show c/16*u = c*(u/16) by ring]
  refine (Cell.real_event_le ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_))
  · filter_upwards [Cell.search_event hn,four hn t 0] with ω hw he hbad
    by_contra hgood
    have hG := not_or.mp (show ¬ (_ ∨ _) from hgood)
    apply hbad
    refine ⟨upper_test hw.1 hu hB ht' hG.1,?_⟩
    have hlow : (t:ℝ)*g 0 - field N t 0 0 ω ≤ u/16 * B t := le_of_not_gt hG.2
    rw [velocity_zero]
    unfold Cell.scoreFromZero at he
    rw [he]
    linarith only [hlow,mul_le_mul_of_nonneg_left (width_bounds hB ht').1 (zero_le_one.trans hu)]
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end TetrominoDeposition.Sh.Upright.Ratios
