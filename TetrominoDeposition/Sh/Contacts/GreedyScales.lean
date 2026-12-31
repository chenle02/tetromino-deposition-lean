/-
Le Chen. T:sh-order. A single test at the list scale and one at each larger dyadic
scale. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Greedy
public import TetrominoDeposition.Sh.AnchorTestsTarget
public import TetrominoDeposition.Cell.SlabList
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Contacts

open Graphical
open Cell (ClockField)

/-- The first entry combines all short tests. For each longer scale a
single test checks the entire list. An unused index gives the empty set. -/
def greedyEvent (E : ℕ → ℕ → Set ClockField) (m : ℕ) : ℕ → Set ClockField
  | 0 => allBad E m (Nat.log 2 m) 0
  | j+1 => if m < 2^j then ⋃ q : Fin m, E q.val j else ∅

def greedyRadius (m : ℕ) (ℓ : Time) : ℕ → ℝ
  | 0 => m * (ℓ : ℝ)
  | j+1 => (2 : ℝ)^j * ℓ

variable {m : ℕ} {ℓ : Time} {E : ℕ → ℕ → Set ClockField}

/-- The same q avoids every level, including arbitrarily large ones. -/
lemma greedy_good {x : ClockField} (hx : ∀ e, x ∉ greedyEvent E m e) :
    ∃ q < m, ∀ j, x ∉ E q j := by
  by_contra h
  apply hx 0
  change x ∈ allBad E m (Nat.log 2 m) 0
  intro q _ hqm
  by_contra hshort
  apply h
  refine ⟨q,hqm,fun j hj => ?_⟩
  rcases le_or_gt j (Nat.log 2 m) with hle | hgt
  · exact hshort ⟨j,hle,hj⟩
  · have hbig : m < 2^j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) hgt)
    apply hx (j+1)
    rw [greedyEvent,ite_eq_left hbig]
    exact mem_iUnion.mpr ⟨⟨q,hqm⟩,hj⟩

lemma greedyRadius_lower (hm : 1 ≤ m) (hℓ : 1 ≤ (ℓ : ℝ)) (e : ℕ) :
    (ℓ : ℝ) ≤ greedyRadius m ℓ e ∧ (e : ℝ) ≤ greedyRadius m ℓ e := by
  cases e with
  | zero =>
    rw [greedyRadius,Nat.cast_zero]
    exact ⟨le_mul_of_one_le_left ℓ.2 (by exact_mod_cast hm),by positivity⟩
  | succ j =>
    rw [greedyRadius]
    have h : (j.succ : ℝ) ≤ (2 : ℝ)^j := by
      exact_mod_cast (show j.succ ≤ 2^j from Nat.lt_two_pow_self)
    exact ⟨le_mul_of_one_le_left ℓ.2 (one_le_pow₀ one_le_two),
      h.trans (le_mul_of_one_le_right (by positivity) hℓ)⟩

lemma greedy_count {K : ℝ} (hm : 1 ≤ m) (hℓ : 1 ≤ (ℓ : ℝ)) (hK : 1 ≤ K) (j : ℕ) :
    {e : ℕ | greedyRadius m ℓ e ≤ 2^j ∧ (2 : ℝ)^j ≤ 2 * greedyRadius m ℓ e}.encard ≤
      ((⌈K * (1 + (2 : ℝ)^j)^K⌉₊ : ℕ) : ℕ∞) := by
  have sub : {e : ℕ | greedyRadius m ℓ e ≤ 2^j ∧ (2 : ℝ)^j ≤ 2 * greedyRadius m ℓ e} ⊆
      (Finset.range (2^j + 1) : Set ℕ) := by
    rintro e ⟨he,-⟩
    have h : e ≤ 2^j := by exact_mod_cast ((greedyRadius_lower hm hℓ e).2.trans he)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  refine (encard_le_encard sub).trans ?_
  rw [encard_coe_eq_coe_finsetCard,Finset.card_range]
  have hy : (1 : ℝ) ≤ 1 + 2^j := le_add_of_nonneg_right (by positivity)
  have hz : 1 + (2 : ℝ)^j ≤ (1 + (2 : ℝ)^j)^K := by
    simpa using Real.rpow_le_rpow_of_exponent_le hy hK
  have hnum : ((2^j + 1 : ℕ) : ℝ) ≤ K * (1 + (2 : ℝ)^j)^K := by
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,add_comm]
    exact hz.trans (le_mul_of_one_le_left (by positivity) hK)
  have h : 2^j + 1 ≤ ⌈K * (1 + (2 : ℝ)^j)^K⌉₊ := by
    exact_mod_cast hnum.trans (Nat.le_ceil _)
  exact_mod_cast h

end TetrominoDeposition.Sh.Contacts
