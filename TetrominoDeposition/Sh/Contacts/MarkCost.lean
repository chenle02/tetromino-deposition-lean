/-
Le Chen. T:sh-order. Counting the retained marks after a successful slab. Book,
Chapter 20. Physical time runs opposite to age.
-/
module

public import TetrominoDeposition.Sh.Contacts.Mark
public import TetrominoDeposition.Sh.Contacts.Time
public import TetrominoDeposition.Cell.ContactLastAge

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

open Cell.LastAge

variable {n : Counts} {t : Time} {A B : Sources} {a : ℤ} {M b ℓ s e R : ℝ}

/-- The times with two qualifying labels, whether adjacent or not. -/
def qualify (n : Counts) (t : Time) (A B : Sources) (a : ℤ) (d : ℝ) : Set ℝ :=
  {u ∈ Ioc (0 : ℝ) (t : ℝ) | Both n t u.toNNReal A B a d}

lemma qualify_anti (n : Counts) (t : Time) (A B : Sources) (a : ℤ) :
    Antitone (qualify n t A B a) :=
  fun _ _ h _ hu => ⟨hu.1, hu.2.mono h⟩

/-- Retain physical times within R of the early end of the qualifying set.
The measure-based version of the end test also admits isolated times. -/
def markedCuts (n : Counts) (t : Time) (A B : Sources) (a i : ℤ) (R : ℝ) : Set ℝ :=
  marked (qualify n t A B a (jointBest n t A B a - i)) R

/-- On the new record the original observation receives a mark at its
original price. The highest level tested here includes the rounding loss. -/
lemma slab_marked (hsize : 1000 ≤ b * ℓ)
    (hlo : M + 0.999 * b * ℓ ≤ jointBest n t A B a)
    (hhi : jointBest n t A B a ≤ M + 3.001 * b * ℓ)
    (hs : s ∈ Ioc (0 : ℝ) (t : ℝ))
    (hsuc : Both n t s.toNNReal A B a (M + 0.999 * b * ℓ))
    (hno : ∀ u ∈ Ioc (0 : ℝ) (t : ℝ), u < e →
      ¬ Both n t u.toNNReal A B a (M + 0.998 * b * ℓ)) (he : s - R ≤ e) :
    ∃ i : ℤ, 0 ≤ i ∧ (i : ℝ) ≤ 4 * b * ℓ ∧ s ∈ markedCuts n t A B a i R := by
  obtain ⟨i, hi, hi', hq, hrest⟩ := retained_after_slab (qualify_anti n t A B a)
    hsize hlo hhi ⟨hs, hsuc⟩ (fun u hu hm => hno u hm.1 hu hm.2) he
  exact ⟨i, hi, hi', mem_marked hq hrest⟩

/-- For each allowance i the total time over all marked prices is at
most (2i+1)R. This includes an empty qualifying set and i = 0. -/
lemma markedCuts_sum (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hA : A ≠ []) (hB : B ≠ []) (t : Time) {i : ℤ} (hi : 0 ≤ i) (R : ℝ) :
    ∑' a, volume (markedCuts n t A B a i R) ≤
      ENNReal.ofReal (2 * (i : ℝ) + 1) * ENNReal.ofReal R := by
  refine price_sum_le (classBest n t A - classBest n t B)
    (by exact_mod_cast hi) _ _ ?_ (fun _ => marked_volume)
  intro a ha
  obtain ⟨u, hu⟩ := nonempty_of_measure_ne_zero ha
  exact hu.1.2.price hp hs hn (Real.toNNReal_le_iff_le_coe.mpr hu.1.1.2) hA hB

end TetrominoDeposition.Sh.Contacts
