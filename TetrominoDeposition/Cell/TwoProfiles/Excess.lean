/-
Le Chen. The excess of a real profile's height over the score from one start. Its part from
starts on the left is nonincreasing in the output, its part from starts on the right is
nondecreasing. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Monge
public import TetrominoDeposition.Cell.RealMaximum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell

variable {n : Counts} {b : Marks} {t : Time} {X : Profile ℝ} {x i j : ℤ}

/-- Offers at output i from starts on one side of x (included). -/
def sideValues (left : Bool) (n : Counts) (b : Marks) (t : Time) (X : Profile ℝ)
    (x i : ℤ) : Set ℝ :=
  {v | ∃ y q : ℤ, (if left then y ≤ x else x ≤ y) ∧ q ∈ weightsAt n b 0 t y i ∧
    v = X y + q}

/-- The best weight from x to i, read as a real number (0 when unreachable). -/
def fromStart (n : Counts) (b : Marks) (t : Time) (x i : ℤ) : ℝ :=
  ((passage n b 0 t x i).unbotD 0 : ℤ)

/-- The part of the excess over the score from x due to one side. -/
def sideExcess (left : Bool) (n : Counts) (b : Marks) (t : Time) (X : Profile ℝ)
    (x i : ℤ) : ℝ :=
  sSup (sideValues left n b t X x i) - X x - fromStart n b t x i

lemma side_finite (hn : good n) (left : Bool) :
    (sideValues left n b t X x i).Finite := by
  apply (((path_formula hn b 0 t (zero_le (a := t)) i).1).image (offer X)).subset
  rintro v ⟨y, q, -, ⟨cs, hr⟩, rfl⟩
  exact ⟨(cs, y, q), hr, rfl⟩

lemma fromStart_eq (hn : good n) (h : passage n b 0 t x i ≠ ⊥) :
    ∃ q : ℤ, passage n b 0 t x i = ↑q ∧ q ∈ weightsAt n b 0 t x i ∧
      fromStart n b t x i = q := by
  obtain ⟨q, hq, hw⟩ := optimal_weight hn (zero_le (a := t)) h
  exact ⟨q, hq, hw, by simp [fromStart, hq]⟩

lemma start_mem (hn : good n) (left : Bool) (h : passage n b 0 t x i ≠ ⊥) :
    X x + fromStart n b t x i ∈ sideValues left n b t X x i := by
  obtain ⟨q, -, hw, he⟩ := fromStart_eq hn h
  exact ⟨x, q, by cases left <;> simp, hw, by rw [he]⟩

lemma sideExcess_nonneg (hn : good n) (left : Bool) (h : passage n b 0 t x i ≠ ⊥) :
    0 ≤ sideExcess left n b t X x i := by
  have := le_csSup (side_finite (b := b) (t := t) (X := X) (x := x) (i := i) hn left).bddAbove
    (start_mem (X := X) hn left h)
  unfold sideExcess; linarith

/-- The height is the larger side maximum. -/
lemma height_eq_max (hn : good n) (h : passage n b 0 t x i ≠ ⊥) :
    flow realStep n b 0 X t i - X x - fromStart n b t x i =
      max (sideExcess true n b t X x i) (sideExcess false n b t X x i) := by
  have hg := profile_max (b := b) (s := 0) (t := t) (y := i) hn X
  have hsub : ∀ left, sideValues left n b t X x i ⊆ offer X '' routes n b 0 t i := by
    rintro left v ⟨y, q, -, ⟨cs, hr⟩, rfl⟩
    exact ⟨(cs, y, q), hr, rfl⟩
  have hle : ∀ left, sSup (sideValues left n b t X x i) ≤ flow realStep n b 0 X t i :=
    fun left => csSup_le ⟨_, start_mem hn left h⟩ fun v hv => hg.2 (hsub left hv)
  have hmem : flow realStep n b 0 X t i ∈
      sideValues true n b t X x i ∪ sideValues false n b t X x i := by
    obtain ⟨⟨cs, y, q⟩, hr, he⟩ := hg.1
    rcases le_total y x with hyx | hxy
    · exact Or.inl ⟨y, q, by simpa using hyx, ⟨cs, hr⟩, he.symm⟩
    · exact Or.inr ⟨y, q, by simpa using hxy, ⟨cs, hr⟩, he.symm⟩
  have hge : flow realStep n b 0 X t i ≤
      max (sSup (sideValues true n b t X x i)) (sSup (sideValues false n b t X x i)) := by
    rcases hmem with hm | hm
    · exact (le_csSup (side_finite hn true).bddAbove hm).trans (le_max_left _ _)
    · exact (le_csSup (side_finite hn false).bddAbove hm).trans (le_max_right _ _)
  have hm := max_le (hle true) (hle false)
  unfold sideExcess
  rw [max_sub_sub_right, max_sub_sub_right]
  linarith [le_antisymm hge hm]

/-- The left part is nonincreasing between reached outputs. -/
lemma left_antitone (hn : good n) (hi : passage n b 0 t x i ≠ ⊥)
    (hj : passage n b 0 t x j ≠ ⊥) (hij : i < j) :
    sideExcess true n b t X x j ≤ sideExcess true n b t X x i := by
  obtain ⟨qi, hpi, -, hei⟩ := fromStart_eq hn hi
  obtain ⟨qj, hpj, -, hej⟩ := fromStart_eq hn hj
  have hb := (side_finite (b := b) (t := t) (X := X) (x := x) (i := i) hn true).bddAbove
  have key : sSup (sideValues true n b t X x j) ≤
      sSup (sideValues true n b t X x i) - fromStart n b t x i + fromStart n b t x j := by
    refine csSup_le ⟨_, start_mem hn true hj⟩ ?_
    rintro v ⟨y, q, hyx, hq, rfl⟩
    simp only [ite_true] at hyx
    have hm := passage_monge (b := b) (s := 0) (t := t) (y := y) (x := x) hn (zero_le (a := t)) hyx hij
    have hqy := best_weight hn (zero_le (a := t)) hq
    rw [hpi, hpj] at hm
    have hm' : (q : WithBot ℤ) + qi ≤ passage n b 0 t y i + qj :=
      (add_le_add_left hqy _).trans hm
    have hne : passage n b 0 t y i ≠ ⊥ := by
      intro he
      rw [he, WithBot.bot_add, le_bot_iff, ← WithBot.coe_add] at hm'
      exact WithBot.coe_ne_bot hm'
    obtain ⟨p, hp, hpw⟩ := optimal_weight hn (zero_le (a := t)) hne
    rw [hp, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at hm'
    have hv : X y + p ≤ sSup (sideValues true n b t X x i) :=
      le_csSup hb ⟨y, p, by simpa using hyx, hpw, rfl⟩
    rw [hei, hej]
    have : (q : ℝ) + qi ≤ p + qj := by exact_mod_cast hm'
    linarith
  unfold sideExcess; linarith

/-- The right part is nondecreasing between reached outputs. -/
lemma right_monotone (hn : good n) (hi : passage n b 0 t x i ≠ ⊥)
    (hj : passage n b 0 t x j ≠ ⊥) (hij : i < j) :
    sideExcess false n b t X x i ≤ sideExcess false n b t X x j := by
  obtain ⟨qi, hpi, -, hei⟩ := fromStart_eq hn hi
  obtain ⟨qj, hpj, -, hej⟩ := fromStart_eq hn hj
  have hb := (side_finite (b := b) (t := t) (X := X) (x := x) (i := j) hn false).bddAbove
  have key : sSup (sideValues false n b t X x i) ≤
      sSup (sideValues false n b t X x j) - fromStart n b t x j + fromStart n b t x i := by
    refine csSup_le ⟨_, start_mem hn false hi⟩ ?_
    rintro v ⟨y, q, hxy, hq, rfl⟩
    simp only [Bool.false_eq_true, ite_false] at hxy
    have hm := passage_monge (b := b) (s := 0) (t := t) (y := x) (x := y) hn (zero_le (a := t)) hxy hij
    have hqy := best_weight hn (zero_le (a := t)) hq
    rw [hpi, hpj] at hm
    have hm' : (qj : WithBot ℤ) + q ≤ qi + passage n b 0 t y j :=
      (add_le_add_right hqy _).trans hm
    have hne : passage n b 0 t y j ≠ ⊥ := by
      intro he
      rw [he, WithBot.add_bot, le_bot_iff, ← WithBot.coe_add] at hm'
      exact WithBot.coe_ne_bot hm'
    obtain ⟨p, hp, hpw⟩ := optimal_weight hn (zero_le (a := t)) hne
    rw [hp, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at hm'
    have hv : X y + p ≤ sSup (sideValues false n b t X x j) :=
      le_csSup hb ⟨y, p, by simpa using hxy, hpw, rfl⟩
    rw [hei, hej]
    have : (qj : ℝ) + q ≤ qi + p := by exact_mod_cast hm'
    linarith
  unfold sideExcess; linarith

end TetrominoDeposition.Cell.TwoProfiles
