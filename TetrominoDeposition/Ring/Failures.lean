/-
Le Chen. First success and restart of a sequence of trials. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.RenewalTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {E : Type}

def later (n : ℕ) (z : ℕ → E) (i : ℕ) := z (n+i)

lemma exists_first (c : E) (z : ℕ → E) : ∃ i, z i = c ∨ ∀ j, z j ≠ c := by
  by_cases h : ∃ i, z i = c
  · exact ⟨h.choose, Or.inl h.choose_spec⟩
  · exact ⟨0, Or.inr (not_exists.mp h)⟩

/-- Zero on the exceptional event that the word never occurs. -/
def failures (c : E) (z : ℕ → E) : ℕ := by
  classical
  exact Nat.find (exists_first c z)

def afterHit (c : E) (z : ℕ → E) := later (failures c z + 1) z

def gaps (c : E) (z : ℕ → E) : ℕ → ℕ
  | 0 => failures c z
  | i+1 => gaps c (afterHit c z) i

def Recurrent (c : E) (z : ℕ → E) := ∀ n, ∃ i, later n z i = c

lemma first_spec {c : E} {z : ℕ → E} (h : ∃ i, z i = c) :
    z (failures c z) = c ∧ ∀ i < failures c z, z i ≠ c := by
  classical
  unfold failures
  exact ⟨(Nat.find_spec (exists_first c z)).resolve_right
    (fun hh => hh h.choose h.choose_spec),
    fun _ hi he => Nat.find_min (exists_first c z) hi (Or.inl he)⟩

lemma first_eq {c : E} {z : ℕ → E} (h : ∃ i, z i = c) (n : ℕ) :
    failures c z = n ↔ (∀ i < n, z i ≠ c) ∧ z n = c := by
  obtain ⟨he,hl⟩ := first_spec h
  constructor
  · rintro rfl
    exact ⟨hl, he⟩
  · rintro ⟨hp,hc⟩
    exact le_antisymm (not_lt.mp fun hh => hl n hh hc) (not_lt.mp fun hh => hp _ hh he)

lemma Recurrent.exists {c : E} {z : ℕ → E} (h : Recurrent c z) : ∃ i, z i = c := by
  simpa only [later,zero_add] using h 0

lemma Recurrent.after {c : E} {z : ℕ → E} (h : Recurrent c z) :
    Recurrent c (afterHit c z) := by
  intro n
  simpa only [later,afterHit,add_assoc] using h (failures c z + 1 + n)

variable [MeasurableSpace E] [MeasurableSingletonClass E]

lemma failures_meas (c : E) : Measurable (failures c) := by
  classical
  refine measurable_find (exists_first c) fun k => ?_
  have mh (i : ℕ) : MeasurableSet {z : ℕ → E | z i = c} :=
    (show Measurable (fun z : ℕ → E => z i) from measurable_pi_apply i) (measurableSet_singleton c)
  exact (mh k).union (test_forall (p := fun z j => z j ≠ c) fun j => (mh j).compl)

lemma after_meas (c : E) : Measurable (afterHit c) := by
  have md : Measurable (fun p : (ℕ → E) × ℕ => later (p.2+1) p.1) :=
    measurable_from_prod_countable_left fun n => Measurable.of_eval fun i =>
      measurable_pi_apply (n+1+i)
  exact md.comp (measurable_id.prodMk (failures_meas c))

lemma gaps_meas (c : E) : Measurable (gaps c) := by
  apply Measurable.of_eval
  intro n
  induction n with
  | zero => exact failures_meas c
  | succ n ih => exact ih.comp (after_meas c)

end TetrominoDeposition.Ring
