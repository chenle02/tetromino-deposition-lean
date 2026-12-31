/-
Le Chen. The endpoint of a block. One of the at most 8 K m + 1 endpoints carries
its share of the chance of a score. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerReturnTops
public import TetrominoDeposition.Cell.PowerReturnMove

@[expose] public section
noncomputable section

open Function Set MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Return

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- Almost surely a score at small depth is a block with some endpoint. -/
lemma score_block (h : MarkedClocks α P N B) (K m z : ℕ) :
    ∀ᵐ ω ∂P, ω ∈ scoreSet N B K m z →
      ∃ x ∈ Finset.Icc (-(4*((K*m:ℕ):ℤ))) (4*((K*m:ℕ):ℤ)),
        fieldOf (N ω) (B ω) ∈ blockTest 0 (m:Time) 0 x z (K*m) := by
  filter_upwards [search_event h.1] with ω hω ⟨hz,hd⟩
  obtain ⟨⟨x,q⟩,hc,e⟩ := (score_is_max (b := marks (B ω)) (z := 0) (w := initialWindow (m : Time))
    (side := .output) (u := 0) hω.1 hω.2).1
  have e' : height N B m ω = (q : ℝ) := by
    refine (show height N B m ω = _ from e.symm).trans ?_
    simp [pay]
  have hq : q = (z:ℤ) := by rw [hz] at e'; exact_mod_cast e'.symm
  have hx : |x| ≤ 4 * (depthOf N m ω : ℤ) := (bound_choice hω.1 hω.2 hc).1
  have hx' : |x| ≤ 4 * ((K*m:ℕ):ℤ) := hx.trans (by exact_mod_cast Nat.mul_le_mul_left 4 hd)
  refine ⟨x,Finset.mem_Icc.2 (abs_le.1 hx'),(blockTest_iff hω.1 (zero_le : (0:Time) ≤ m)).2 ⟨?_,fun hch => ?_⟩⟩
  · have hc' : passage (N ω) (marks (B ω)) 0 (m:Time) (0+x) 0 = (q : WithBot ℤ) := hc
    rw [zero_add] at hc'
    rw [hc', hq]
  · have s := (hω.2 .output outputs inputs 0 (m:Time) zero_le 0 (K*m+1)).1
      ((chain_series _ _ _ _ _).1 hch)
    exact absurd (s.trans hd) (by omega)

/-- The choice of the endpoint. -/
theorem end_exists (h : MarkedClocks α P N B) (K m z : ℕ) :
    ∃ x : ℤ, |x| ≤ 4*((K*m:ℕ):ℤ) ∧
      scoreProb P N B K m z ≤ (8*((K*m:ℕ):ℝ)+1) * chance P N B (m:Time) x z (K*m) := by
  obtain ⟨D,hD⟩ : ∃ D, D = K*m := ⟨_,rfl⟩
  let S := Finset.Icc (-(4*(D:ℤ))) (4*(D:ℤ))
  have hcard : (S.card : ℝ) = 8*(D:ℝ)+1 := by
    have : S.card = 8*D+1 := by simp only [S, Int.card_Icc]; omega
    rw [this]; push_cast; ring
  have cover : scoreProb P N B K m z ≤ ∑ x ∈ S, chance P N B (m:Time) x z (K*m) := by
    have a : P (scoreSet N B K m z) ≤
        P (⋃ x ∈ S, {ω | fieldOf (N ω) (B ω) ∈ blockTest 0 (m:Time) 0 x z (K*m)}) := by
      refine measure_mono_ae ?_
      filter_upwards [score_block h K m z] with ω hω hmem
      obtain ⟨x,hx,hb⟩ := hω hmem
      rw [← hD] at hx
      exact mem_biUnion hx hb
    exact (ENNReal.toReal_mono (measure_ne_top P _) a).trans (measureReal_biUnion_finset_le _ _)
  have hne : S.Nonempty := ⟨0,Finset.mem_Icc.2 (by omega)⟩
  obtain ⟨x,hx,hmax⟩ := S.exists_max_image (fun x => chance P N B (m:Time) x z (K*m)) hne
  refine ⟨x,abs_le.2 (hD ▸ Finset.mem_Icc.1 hx),cover.trans ?_⟩
  refine (Finset.sum_le_card_nsmul S _ _ hmax).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, hcard, hD]

end Return

end TetrominoDeposition.Cell
