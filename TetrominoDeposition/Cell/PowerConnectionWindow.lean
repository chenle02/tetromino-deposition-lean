/-
Le Chen. Cutoff and localization of the test on a grid interval. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerConnectionTest
public import TetrominoDeposition.Cell.PowerConnectionLayers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.PowerConnection

open Graphical SpatialTest

variable {α : unitInterval}
  {S : Scale α} {s₀ a b s t : Time} {i x y : ℤ} {C : ℝ}

def limit (L : Time) := ⌈73 * (L : ℝ)⌉₊

def slabBox (S : Scale α) (s₀ : Time) (i : ℤ) (C : ℝ) : Tag → Set Time :=
  box (s₀ + S.L) S.L i (C * S.L)

/-- Only demand tests for the grid intervals and endpoints in range. -/
structure Query (S : Scale α) (s₀ : Time) (i : ℤ) (a b : Time) (x y : ℤ) : Prop where
  start : s₀ ≤ a
  finish : b ≤ s₀ + S.L
  span : Span S a b
  input : |(x : ℝ) - i| ≤ S.W
  output : |(y : ℝ) - i| ≤ S.W

namespace Query

variable (Q : Query S s₀ i a b x y) (hC : 300 ≤ C)
include Q hC

omit Q in
lemma room (S : Scale α) : 4 * (limit S.L : ℝ) + S.W ≤ C * S.L := by
  have hk : (limit S.L : ℝ) < 73 * S.L + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith only [hk, S.narrow, S.large, mul_le_mul_of_nonneg_right hC S.L.coe_nonneg]

lemma reads : readsWindow (slabBox S s₀ i C) a b y (limit S.L) := by
  intro p hp r hr
  have hy : |p.1 - y| ≤ 4 * (limit S.L : ℤ) := by
    rw [around, Finset.mem_Icc] at hp
    rw [abs_le]
    omega
  have he : |(p.1 : ℝ) - y| ≤ 4 * (limit S.L : ℝ) := by exact_mod_cast hy
  refine ⟨?_, ?_, hr.2.trans Q.finish⟩
  · linarith only [abs_sub_le (p.1 : ℝ) y i, he, Q.output, room hC S]
  · rw [add_tsub_cancel_right]
    exact Q.start.trans_lt hr.1

/-- Extend the certified route on (a,b] by stays on both omitted
end pieces, then include the layer at s exactly when it was requested. -/
lemma extend {n : Counts} {M : Bits} (hn : good n)
    (hoff : fieldOf n M ∉ testAt (slabBox S s₀ i C) a b x y (limit S.L) (price S a b))
    (hs : s ≤ a) (ht : b < t) (hl : (t : ℝ) - s ≤ (b : ℝ) - a + 2)
    (w : Set Time) (hi : Ioo s t ⊆ w) (ho : w ⊆ Icc s t) :
    ∃ (q : ℤ) (V : Set ℤ), Ring.Box.segment n M s w y x q V ∧
      V ⊆ {z | |(z : ℝ) - i| ≤ C * S.L} ∧ S.v * ((t : ℝ) - s) - S.ε * S.L ≤ q := by
  obtain ⟨p, V, h, hV, hp⟩ := test_off hn Q.span.ordered (Q.reads hC) hoff
  obtain ⟨q, hq, hle⟩ := extend_trace hn.1 hs Q.span.ordered ht h hi ho
  refine ⟨q, V, hq, ?_, ?_⟩
  · intro z hz
    change |(z : ℝ) - i| ≤ C * S.L
    linarith only [abs_sub_le (z : ℝ) y i, Q.output, room hC S, hV z hz,
      (Nat.cast_nonneg (limit S.L) : (0 : ℝ) ≤ _)]
  · unfold price at hp
    exact (sub_le_sub (mul_le_mul_of_nonneg_left hl S.hv) le_rfl).trans (hp.trans (Int.cast_le.mpr hle))

end Query

end TetrominoDeposition.Cell.PowerConnection
