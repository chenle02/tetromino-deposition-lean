/-
Le Chen. T:sh-order, I4a, following SQ1 Q4d. Events on deterministic blocks. Book,
Chapter 20. Adapted from Sh/Scales/BlockPassage.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PathField

public import TetrominoDeposition.Ages.ChainTail

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Mult

open Graphical
open Cell hiding later

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B l C c z V D h : ℝ} {F : Finset ℤ}

def narrow (F : Finset ℤ) (w : ℝ) := ∀ i ∈ F, ∀ j ∈ F, (i : ℝ) - j ≤ w

def high (t : Time) (b : ℝ) (F : Finset ℤ) : Set AnchorField :=
  {X | ∃ i ∈ F, b < flat t i X}

def excess (t : Time) (b l : ℝ) (F : Finset ℤ) : Set AnchorField :=
  {X | ∃ y ∈ F, ∃ x : ℤ, let q := (X y (initialWindow t)).1 (x-y)
                        0 ≤ q ∧ b < q + l/2 * |(x:ℝ)-y|}

lemma excess_m (t : Time) (b l : ℝ) (F : Finset ℤ) :
    MeasurableSet (excess t b l F) := by
  simp only [excess,ofPred_exists,ofPred_and]
  refine MeasurableSet.iUnion fun y => MeasurableSet.inter (by by_cases h : y ∈ F <;> simp [h])
    (MeasurableSet.iUnion fun x => ?_)
  exact (measurableSet_le measurable_const (by fun_prop)).inter
    (measurableSet_lt measurable_const (by fun_prop))

lemma high_m (t : Time) (b : ℝ) (F : Finset ℤ) : MeasurableSet (high t b F) := by
  simp only [high,ofPred_exists,ofPred_and]
  exact MeasurableSet.iUnion fun y => MeasurableSet.inter (by by_cases h : y ∈ F <;> simp [h])
    (measurableSet_lt measurable_const (flat_m _ _))

lemma excess_iff {n : Counts} (hn : good n) (s t : Time) (b l : ℝ) (F : Finset ℤ) :
    later s (anchorField (3/4) n) ∈ excess t b l F ↔
      ∃ y ∈ F, ∃ (x : ℤ) (q : ℝ), best (3/4) n full s (s+t) x y = ↑q ∧
        b < q + l/2 * |(x:ℝ)-y| := by
  simp only [excess,mem_ofPred_eq,later,anchorField,pairValue,moveWindow,initialWindow,
    add_zero,add_sub_cancel]
  refine exists_congr fun y => and_congr_right fun _ => exists_congr fun x => ?_
  by_cases he : best (3/4) n full s (s+t) x y = ⊥
  · simp [he]
  obtain ⟨q,hq,d,_,rfl⟩ := optimal hn (le_add_of_nonneg_right bot_le) he
  have hp := (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (Nat.cast_nonneg (α := ℝ) d.length)).trans
    (reward_bounds (by constructor <;> norm_num) d).1
  simp [hq,hp]

lemma excess_zero {n : Counts} (hn : good n) (t : Time) (b l : ℝ) (F : Finset ℤ) :
    anchorField (3/4) n ∈ excess t b l F ↔
      ∃ y ∈ F, ∃ (x : ℤ) (q : ℝ), best (3/4) n full 0 t x y = ↑q ∧
        b < q + l/2 * |(x:ℝ)-y| := by
  have e : later 0 (anchorField (3/4) n) = anchorField (3/4) n := by
    funext i w
    simp [later,moveWindow]
  simpa only [e,zero_add] using excess_iff hn 0 t b l F

lemma flat_cut {n : Counts} (hn : good n) (s t : Time) (y : ℤ) :
    ∃ (x : ℤ) (q : ℝ), best (3/4) n full s (s+t) x y = ↑q ∧
      flat (s+t) y (anchorField (3/4) n) ≤ flat s x (anchorField (3/4) n) + q := by
  obtain ⟨u,a,e,he,ha⟩ :=
    (run_max (ρ := 3/4) (b := full) (s := 0) (t := s+t) (y := y) hn 0).1
  rw [Pi.zero_apply,zero_add] at ha
  have hh : s ≤ s+t := le_add_of_nonneg_right bot_le
  obtain ⟨x,d,f,m,b,hd,hf,_,rfl⟩ := (split_moves bot_le hh).mp he
  have hval : b ∈ valuesAt (3/4) n full s (s+t) x y := ⟨d,hd⟩
  obtain ⟨q,hq,_⟩ := optimal hn hh (best_bot.not.mpr (Set.nonempty_of_mem hval).ne_empty)
  refine ⟨x,q,hq,?_⟩
  rw [flat_run hn,flat_run hn,ha]
  exact add_le_add (flat_word_le hn hf) (((best_coe hn hh).mp hq).2 hval)

end TetrominoDeposition.Sh.UprightScales.Mult
