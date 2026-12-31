/-
Le Chen. Use a single finite list of queries before specifying the clock space. Book, Chapter
15.
-/
module

public import TetrominoDeposition.Cell.PowerConnectionRounding
public import TetrominoDeposition.Cell.LocalTests

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.PowerConnection

open Graphical SpatialTest

open scoped Finset Classical

variable {α : unitInterval} {S : Scale α} {s₀ : Time} {i : ℤ} {C : ℝ}

abbrev Index := (ℕ × ℤ) × ℕ × ℤ

def ends (L : Time) (i : ℤ) := times L ×ˢ sites i L

def queries (S : Scale α) (s₀ : Time) (i : ℤ) : Finset Index := by
  classical
  exact (ends S.L i ×ˢ ends S.L i).filter fun p =>
    Query S s₀ i (atIndex s₀ p.1.1) (atIndex s₀ p.2.1) p.1.2 p.2.2

def failure (S : Scale α) (s₀ : Time) (i : ℤ) (C : ℝ) (p : Index) : Set ClockField :=
  let a := atIndex s₀ p.1.1
  let b := atIndex s₀ p.2.1
  testAt (slabBox S s₀ i C) a b p.1.2 p.2.2 (limit S.L) (price S a b)

def badSlab (S : Scale α) (s₀ : Time) (i : ℤ) (C : ℝ) : Set ClockField :=
  ⋃ p ∈ queries S s₀ i, failure S s₀ i C p

lemma slab_local : IsLocal (slabBox S s₀ i C) (badSlab S s₀ i C) := by
  rw [badSlab, ← Set.iUnion_subtype (fun p => p ∈ queries S s₀ i)
    (fun p => failure S s₀ i C p.val)]
  exact IsLocal.iUnion fun _ => test_local

lemma from_query {p : Index} (hp : p ∈ queries S s₀ i) :
    Query S s₀ i (atIndex s₀ p.1.1) (atIndex s₀ p.2.1) p.1.2 p.2.2 :=
  (Finset.mem_filter.mp hp).2

lemma size_ends (S : Scale α) (i : ℤ) : ((ends S.L i).card : ℝ) ≤ 15 * (S.L : ℝ)^2 := by
  have h : ((times S.L).card : ℝ) ≤ 3 * S.L := by
    rw [times, Finset.card_range, Nat.cast_add, Nat.cast_one]
    linarith only [S.large, Nat.ceil_lt_add_one S.L.coe_nonneg]
  have g : ((sites i S.L).card : ℝ) ≤ 5 * S.L := by
    linarith [S.large, card_sites i S.L.coe_nonneg]
  rw [ends, Finset.card_product, Nat.cast_mul]
  exact (mul_le_mul h g (by positivity) (by positivity)).trans_eq (by ring)

lemma size_queries (S : Scale α) (s₀ : Time) (i : ℤ) :
    ((queries S s₀ i).card : ℝ) ≤ 225 * (S.L : ℝ)^4 := by
  have h := size_ends S i
  have le : (queries S s₀ i).card ≤ (ends S.L i ×ˢ ends S.L i).card :=
    Finset.card_filter_le _ _
  rw [Finset.card_product] at le
  refine (Nat.cast_le.mpr le).trans ?_
  rw [Nat.cast_mul]
  exact (mul_le_mul h h (by positivity) (by positivity)).trans_eq (by ring)

lemma connected {n : Counts} {M : Bits} (hn : good n) (hC : 300 ≤ C)
    (h : fieldOf n M ∉ badSlab S s₀ i C) :
    ConnectedSlab n M S.v s₀ S.L i S.W S.ε C := by
  intro x y hx hy s t hs ht hd
  obtain ⟨m, hm, r, hr, ha, hb, hl, H⟩ := rounding (S := S) hs ht hd
  have Q : Query S s₀ i (atIndex s₀ m) (atIndex s₀ r) x y :=
    ⟨hs.trans ha, hb.le.trans ht, H, hx, hy⟩
  have hp : ((m, x), (r, y)) ∈ queries S s₀ i := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, Q⟩
    · exact Finset.mem_product.mpr ⟨hm, mem_sites (hx.trans S.narrow)⟩
    · exact Finset.mem_product.mpr ⟨hr, mem_sites (hy.trans S.narrow)⟩
  exact Q.extend hC hn (fun he => h (mem_biUnion hp he)) ha hb hl

end TetrominoDeposition.Cell.PowerConnection
