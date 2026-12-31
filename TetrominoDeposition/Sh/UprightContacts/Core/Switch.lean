/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ Switch.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.IntegerDefs

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

variable {n : Counts} {t r s : Time} {A B : Sources} {a i j : ℤ}

/-- The sum after uncrossing dominates the sum before uncrossing.
If a crossed arrival is missing, the left side is already bottom. -/
def ArrivalMonge (n : Counts) (t s : Time) (A B : Sources) : Prop :=
  ∀ ⦃i j : ℤ⦄, i < j →
    arrivalScore n t s A j + arrivalScore n t s B i ≤
      arrivalScore n t s A i + arrivalScore n t s B j

lemma offer_le_arrivalScore (n : Counts) (t s : Time) (i : ℤ)
    {x : ℤ × ℝ} (hx : x ∈ A) :
    best (3/4) n full s t i x.1 + (x.2 : WithBot ℝ) ≤ arrivalScore n t s A i :=
  Finset.le_sup (f := fun z : ℤ × ℝ => best (3/4) n full s t i z.1 + (z.2 : WithBot ℝ))
    (List.mem_toFinset.mpr hx)

lemma exists_offer_eq_arrivalScore (n : Counts) (t s : Time) (i : ℤ) (hA : A ≠ []) :
    ∃ x ∈ A, arrivalScore n t s A i = best (3/4) n full s t i x.1 + (x.2 : WithBot ℝ) := by
  obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup A.toFinset
    ((List.toFinset_nonempty_iff A).mpr hA)
    (fun z => best (3/4) n full s t i z.1 + (z.2 : WithBot ℝ))
  exact ⟨x, List.mem_toFinset.mp hx, he⟩

/-- Pick the two crossed maximizing offers. Each offer appears exactly once
on each side of the path exchange. -/
theorem arrivalMonge_of_best (hAB : Separated A B)
    (h : ∀ i j x y : ℤ, i < j → x < y →
      best (3/4) n full s t j x + best (3/4) n full s t i y ≤
        best (3/4) n full s t i x + best (3/4) n full s t j y) :
    ArrivalMonge n t s A B := by
  intro i j hij
  obtain ⟨x, hx, he⟩ := exists_offer_eq_arrivalScore n t s j hAB.1
  obtain ⟨y, hy, hf⟩ := exists_offer_eq_arrivalScore n t s i hAB.2.1
  have hxy := hAB.2.2 x hx y hy
  rw [he, hf, add_add_add_comm]
  exact (add_le_add (h i j x.1 y.1 hij hxy) le_rfl).trans (by
    rw [add_add_add_comm]
    exact add_le_add (offer_le_arrivalScore n t s i hx) (offer_le_arrivalScore n t s j hy))

/-- With A winning at i and B at j, their sum strictly dominates the
swapped assignment. The common B price cancels, including for missing paths. -/
lemma winning_sum_gt
    (hi : (priced n t s A B a i).1 ≠ ⊥)
    (hA : (priced n t s A B a i).2 ≤ (priced n t s A B a i).1)
    (hB : (priced n t s A B a j).1 < (priced n t s A B a j).2) :
    arrivalScore n t s A j + arrivalScore n t s B i <
      arrivalScore n t s A i + arrivalScore n t s B j := by
  have h : (priced n t s A B a j).1 + (priced n t s A B a i).2 <
      (priced n t s A B a i).1 + (priced n t s A B a j).2 := by
    rw [add_comm (priced n t s A B a i).1]
    exact (add_le_add le_rfl hA).trans_lt (WithBot.add_lt_add_right hi hB)
  simp only [priced, ← add_assoc] at h
  exact (WithBot.add_lt_add_iff_right WithBot.coe_ne_bot).mp h

/-- At any price every A winner precedes every B winner, even across gaps. -/
theorem ArrivalMonge.winners_ordered (hm : ArrivalMonge n t s A B)
    (hi : (priced n t s A B a i).1 ≠ ⊥)
    (hA : (priced n t s A B a i).2 ≤ (priced n t s A B a i).1)
    (hB : (priced n t s A B a j).1 < (priced n t s A B a j).2) :
    i < j := by
  rcases lt_trichotomy i j with h | h | h
  · exact h
  · subst j
    exact (hB.not_ge hA).elim
  · exact ((winning_sum_gt hi hA hB).not_ge (hm h)).elim

theorem ArrivalMonge.opposite_ordered (hm : ArrivalMonge n t s A B) (hij : i < j)
    (h : opposite (priced n t s A B a i) (priced n t s A B a j)) :
    (priced n t s A B a i).1 ≠ ⊥ ∧
    (priced n t s A B a i).2 ≤ (priced n t s A B a i).1 ∧
    (priced n t s A B a j).1 < (priced n t s A B a j).2 := by
  rcases h with h | ⟨hj, hA, hB⟩
  · exact h
  · exact (hij.asymm (hm.winners_ordered hj hA hB)).elim

/-- Two adjacent changes of colour at a fixed cut and price coincide. -/
theorem ArrivalMonge.opposite_unique (hm : ArrivalMonge n t s A B)
    (hi : opposite (priced n t s A B a i) (priced n t s A B a (i + 1)))
    (hj : opposite (priced n t s A B a j) (priced n t s A B a (j + 1))) :
    i = j := by
  obtain ⟨hi₀, hiA, hiB⟩ := hm.opposite_ordered (show i < i + 1 by omega) hi
  obtain ⟨hj₀, hjA, hjB⟩ := hm.opposite_ordered (show j < j + 1 by omega) hj
  have hij := hm.winners_ordered hi₀ hiA hjB
  have hji := hm.winners_ordered hj₀ hjA hiB
  omega

/-- Sites at physical time r through which the optimal arrival at i can
factor. We use this only when the arrival is reached. -/
def optimalCutSites (n : Counts) (t r s : Time) (A : Sources) (i : ℤ) : Set ℤ :=
  {z | arrivalScore n t s A i = best (3/4) n full s r i z + arrivalScore n t r A z}

section Cut

variable (hjoin : ∀ i z x : ℤ,
    best (3/4) n full s r i z + best (3/4) n full r t z x ≤ best (3/4) n full s t i x)
include hjoin

lemma join_le_arrivalScore (A : Sources) (i z : ℤ) :
    best (3/4) n full s r i z + arrivalScore n t r A z ≤ arrivalScore n t s A i := by
  by_cases hA : A = []
  · simp [hA, arrivalScore]
  obtain ⟨x, hx, he⟩ := exists_offer_eq_arrivalScore n t r z hA
  rw [he, ← add_assoc]
  exact (add_le_add (hjoin i z x.1) le_rfl).trans (offer_le_arrivalScore n t s i hx)

/-- At every intermediate cut the optimal prefixes of opposite winners
have disjoint possible sites. Only the concatenation inequality is needed. -/
theorem optimalCutSites_disjoint
    (hi : (priced n t s A B a i).1 ≠ ⊥)
    (hA : (priced n t s A B a i).2 ≤ (priced n t s A B a i).1)
    (hB : (priced n t s A B a j).1 < (priced n t s A B a j).2) :
    Disjoint (optimalCutSites n t r s A i) (optimalCutSites n t r s B j) := by
  rw [Set.disjoint_left]
  intro z hzA hzB
  change arrivalScore n t s A i = best (3/4) n full s r i z + arrivalScore n t r A z at hzA
  change arrivalScore n t s B j = best (3/4) n full s r j z + arrivalScore n t r B z at hzB
  apply (winning_sum_gt hi hA hB).not_ge
  rw [hzA, hzB, add_add_add_comm, add_comm (best (3/4) n full s r i z), ← add_add_add_comm]
  exact add_le_add (join_le_arrivalScore hjoin A j z) (join_le_arrivalScore hjoin B i z)

end Cut

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
