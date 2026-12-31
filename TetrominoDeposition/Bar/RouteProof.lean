/-
Le Chen. The upright bar in T:sh-order, unit 2. Book, Chapter 20, in units of one cell.
-/
module

public import TetrominoDeposition.Bar.RouteTarget
public import TetrominoDeposition.Cell.RouteSearch
public import TetrominoDeposition.Graphical.Row
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Bar

open Graphical Cell

universe u

/-- Compute both contact rules from shape 1 of the catalogue. -/
theorem barData : BarData := by
  intro e
  cases e <;> decide

theorem barRule : BarRule := by
  intro e h
  obtain ⟨_, hr, hw⟩ := barData e
  obtain ⟨⟨c, hc, he⟩, hm⟩ := raise_max ((1, e) : Mark) 0 h
  rw [hw c hc] at he
  have hb (d : ℤ) (hd : d ∈ readers ((1, e) : Mark)) :
      (h d : ℤ) + (if d = 0 then 4 else 3) ≤ raise ((1, e) : Mark) 0 h := by
    rw [← hw d hd]
    exact hm d hd
  have h0 := hb 0 (by rw [hr]; split <;> simp)
  cases e
  · simp only [hr, Bool.false_eq_true, ite_false, Finset.mem_singleton] at hc
    subst c
    simp only [Bool.false_eq_true, ite_false, ite_true] at he ⊢
    omega
  · have hl := hb (-1) (by simp [hr])
    have hu := hb 1 (by simp [hr])
    simp [hr] at hc
    simp only [ite_true]
    rcases hc with rfl | rfl | rfl <;> norm_num at * <;> omega

theorem barCover : BarCover := by
  intro n b a t
  constructor
  · rintro ⟨i, g, ⟨h, rfl⟩, ha⟩
    rw [barMarks, (barData _).1, Finset.mem_singleton, sub_eq_zero] at ha
    exact ha.symm ▸ h
  · intro h
    refine ⟨a, _, ⟨h, rfl⟩, ?_⟩
    simp [barMarks, (barData _).1]

theorem barFit : BarFit := by
  intro b i j hj c hc
  rw [barMarks, (barData _).1] at hj
  rw [barMarks, (barData _).2.1] at hc
  refine ⟨hj, ?_⟩
  split at hc
  · exact hc
  · simp_all

/-- A step contributes its offset to the starting site and earns three
cells plus one for a stay. Track the range in the same induction. -/
private lemma route_stats {n : Counts} {b : Bits} {s : Time} {w : Set Time}
    {cs : List ℤ} {x y q : ℤ} (h : Route n (barMarks b) s y w cs x q) :
    |x-y| ≤ (cs.length : ℤ) ∧ x = y + cs.sum ∧
      q = 3 * (cs.length : ℤ) + (cs.count 0 : ℤ) := by
  induction h with
  | stop => simp
  | @step y w u a g c rest x q _ fire hit _ read _ ih =>
    obtain ⟨hj, hc⟩ := fits_launch (barFit b) fire hit read
    simp only [Finset.mem_singleton, Finset.mem_insert] at hj hc
    have hw : weight g (y-a) c = if c = 0 then 4 else 3 := by
      rw [hj, ← fire.2]
      rw [← fire.2] at read
      exact (barData _).2.2 c read
    rw [hw]
    simp only [abs_le, List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons,
      List.count_cons] at ih ⊢
    rcases hc with rfl | rfl | rfl <;> norm_num <;> omega

theorem barSize : BarSize := by
  intro n b s w cs x y q h
  obtain ⟨dist, _, reward⟩ := route_stats h
  have := List.count_le_length (a := (0 : ℤ)) (l := cs)
  exact ⟨dist, by omega, by omega⟩

theorem barValue : BarValue := by
  intro n b s w cs x y q h
  exact (route_stats h).2

theorem barInputs : BarInputs.{u} := by
  intro α S _ P _ N B h
  let mark : Bool → Mark := fun e => (1, e)
  have mm := measurable_of_countable mark
  have mb : Measurable barMarks :=
    Measurable.of_eval fun i => mm.comp (measurable_pi_apply i)
  have hl : HasLaw mark (barLaw α) (bernoulliMeasure true false α) :=
    ⟨mm.aemeasurable, map_bernoulliMeasure _ _ _ _⟩
  exact ⟨h.1, mb.comp h.2.1, h.2.2.1.comp measurable_id mb,
    h.2.2.2.1.comp (fun _ => mark) (fun _ => mm), fun i => hl.comp (h.2.2.2.2 i)⟩

theorem edgeInputs : EdgeInputs.{u} := by
  intro S _ P _ N h
  refine ⟨h, measurable_const, indepFun_const_right _ _, ?_, fun i => ?_⟩
  · -- Reindex independent site clocks by the mark indices and apply constant maps.
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat (ℤ × ℕ)
    have hi := h.2.2.1.precomp (Int.ofNat_injective.comp hf)
    exact hi.comp (fun _ _ => ((1, true) : Mark)) (fun _ => measurable_const)
  · exact hasLaw_dirac_iff.mpr (ae_of_all _ fun _ => rfl)

end TetrominoDeposition.Bar
