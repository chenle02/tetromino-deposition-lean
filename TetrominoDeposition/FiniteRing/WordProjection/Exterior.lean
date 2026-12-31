/-
Le Chen. L:word-projection, the cost of keeping the remaining letters outside a translated
interval in a block of fixed size. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.WordProjection.Commute
public import TetrominoDeposition.Ring.WordAverage
import TetrominoDeposition.Ring.StationaryStep
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.FiniteRing.Test

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L]

private lemma region_mass (μ : Measure Mark) [IsProbabilityMeasure μ]
    (P : Finset (ZMod L)) (z : ZMod L) :
    (letterLaw L μ).real {a | inRegion P z a = true} = (P.card : ℝ) / L := by
  let A := P.image (fun y => y + z)
  have hc : A.card = P.card :=
    Finset.card_image_of_injective P (fun _ _ h => add_right_cancel h)
  have he : {a : Letter L | inRegion P z a = true} = (A : Set (ZMod L)) ×ˢ (univ : Set Mark) := by
    ext a
    change decide (a.1-z ∈ P) = true ↔ a.1 ∈ A ∧ a.2 ∈ (univ : Set Mark)
    rw [decide_eq_true_eq, and_iff_left (mem_univ a.2)]
    constructor
    · exact fun h => Finset.mem_image.mpr ⟨a.1-z,h,sub_add_cancel _ _⟩
    · intro h
      obtain ⟨y,hy,e⟩ := Finset.mem_image.mp h
      change y + z = a.1 at e
      rwa [← e, add_sub_cancel_right]
  rw [he, letterLaw, measureReal_prod_prod, probReal_univ, mul_one, measureReal_def,
    uniformOn_univ, Measure.count_apply_finset, hc, ZMod.card, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma avoid_avg (μ : Measure Mark) [IsProbabilityMeasure μ]
    (P : Finset (ZMod L)) (z : ZMod L) (n : ℕ) :
    avg L μ n (fun w => if w.filter (inRegion P z) = [] then (1:ℝ) else 0) =
      (1 - (P.card : ℝ) / L) ^ n := by
  let F := fun w : List (Letter L) => if w.filter (inRegion P z) = [] then (1:ℝ) else 0
  let B := {a : Letter L | inRegion P z a = true}
  change avg L μ n F = _
  induction n with
  | zero =>
    rw [avg_prefix (stream_iid L μ)]
    simp [F]
  | succ n ih =>
    have e (a : Letter L) : avg L μ n (fun w => F ([a] ++ w)) =
        Bᶜ.indicator (fun _ => avg L μ n F) a := by
      cases h : inRegion P z a with
      | false =>
        rw [Set.indicator_of_mem (show a ∈ Bᶜ from by simp [B,h])]
        simp only [F,List.singleton_append,List.filter_cons,h,Bool.false_eq_true,ite_false]
      | true =>
        rw [Set.indicator_of_notMem (show a ∉ Bᶜ from by simp [B,h])]
        simp only [F,List.singleton_append,List.filter_cons,h,ite_true,List.cons_ne_nil,
          ite_false,avg,integral_zero]
    rw [pow_succ', Nat.add_comm n 1,
      avg_add (stream_iid L μ) 1 n, avg_one (stream_iid L μ)]
    simp_rw [e]
    have hm : MeasurableSet B := (Set.to_countable _).measurableSet
    rw [integral_indicator_const _ hm.compl, smul_eq_mul, probReal_compl_eq_one_sub hm,
      show (letterLaw L μ).real B = (P.card : ℝ) / L from region_mass μ P z, ih]

lemma exterior (μ : Measure Mark) [IsProbabilityMeasure μ] {P : Finset (ZMod L)}
    (hP : P.card ≤ 20) (z : ZMod L) (n : ℕ) (hn : n ≤ L / 1024) :
    (5 : ℝ)/6 ≤ avg L μ n (fun w => if w.filter (inRegion P z) = [] then (1:ℝ) else 0) := by
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hcard : P.card ≤ L := by simpa only [ZMod.card] using Finset.card_le_univ P
  have hq : (P.card : ℝ) / L ≤ 1 := (div_le_one hL).mpr (by exact_mod_cast hcard)
  have hs : (n : ℝ) * 1024 ≤ L := by exact_mod_cast (show n * 1024 ≤ L by omega)
  have ht : (n : ℝ) * P.card ≤ (n : ℝ) * 20 :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hP) (Nat.cast_nonneg _)
  rw [avoid_avg, sub_eq_add_neg]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith only [hq]) n)
  rw [mul_neg, ← mul_div_assoc, ← sub_eq_add_neg, le_sub_comm, div_le_iff₀ hL]
  linarith only [hs, ht, Nat.cast_nonneg (α := ℝ) n]

end TetrominoDeposition.FiniteRing.Test
