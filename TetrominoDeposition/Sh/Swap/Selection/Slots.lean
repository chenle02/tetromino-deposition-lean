/- Le Chen. J3-C. Count failed attempts in the retained half of each block. -/
module

public import TetrominoDeposition.Sh.Swap.MassPartsTarget
public import TetrominoDeposition.Exchange.Radii.Meet
public import TetrominoDeposition.Ordered.Slots

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Supply

open Ordered

variable {ρ : ℝ} {n b J : ℕ} {Ω : Type*}

/-- There are at least ten block half-widths. Throwing out the incomplete
last block therefore leaves at least two fifths of all positions available. -/
lemma slot_count {m : ℕ} (hb : 0 < b) (hm : 10*b ≤ m) :
    2*m ≤ 5*((m/(2*b))*b) := by
  have h : m < 2*b*(m/(2*b)+1) := Nat.lt_mul_div_succ _ (by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm b (m/(2*b))] at h
  omega

/-- Count misses using the enumeration in decreasing order. -/
lemma retained (E : ℕ → Set Ω) (x : Ω)
    (idx : Fin J → Fin b → Fin (dyadicCount n ρ)) (hin : Injective (uncurry idx))
    (hJ : 2 * dyadicCount n ρ ≤ 5 * (J*b))
    (h : 9 * (levels n ρ).card ≤ 10 * ((levels n ρ).filter fun j => x ∈ E j).card) :
    4 * (∑ j, ∑ k, if x ∈ E (Radii.level ρ n (idx j k)) then (0:ℝ) else 1) ≤
      (J:ℝ)*b := by
  let F := fun j => (E j)ᶜ
  have ha : (∑ j, ∑ k, if x ∈ E (Radii.level ρ n (idx j k)) then 0 else 1 : ℕ) ≤
      failures (fun i => F (Radii.level ρ n i)) x := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_le_sum_of_injOn (uncurry idx) hin.injOn (Finset.subset_univ _) ?_
      (fun _ _ _ => Nat.zero_le _)
    rintro ⟨j,k⟩ _
    simp only [uncurry,F,mem_compl_iff,ite_not]
    exact le_rfl
  rw [Radii.failures_card] at ha
  have hb' : ((levels n ρ).filter fun i => x ∈ E i).card +
      ((levels n ρ).filter fun i => x ∈ F i).card = (levels n ρ).card :=
    Finset.card_filter_add_card_filter_not (s := levels n ρ) (fun i => x ∈ E i)
  have hc : (levels n ρ).card = dyadicCount n ρ := Radii.indices_card ρ n
  have hmiss : (∑ j, ∑ k, if x ∈ E (Radii.level ρ n (idx j k)) then 0 else 1 : ℕ) ≤
      ((levels n ρ).filter fun i => x ∈ F i).card := by
    apply ha.trans
    apply Finset.card_le_card
    intro i hi
    have hmem := (@Finset.mem_filter ℕ (fun j => x ∈ F j)
      (fun _ => Classical.propDecidable _) _ i).mp hi
    exact Finset.mem_filter.mpr hmem
  have h' : 4 * (∑ j, ∑ k, if x ∈ E (Radii.level ρ n (idx j k)) then 0 else 1 : ℕ) ≤ J*b := by
    omega
  exact_mod_cast h'

end Supply

end TetrominoDeposition.Sh.Swap
