/-
Le Chen. Cover low variation paths by a small family of lists of integer boxes. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.GapRound
public import TetrominoDeposition.Ages.TransferConeCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

private lemma count_interval {R : ℝ} (hR : 0 < R) (s : ℝ) :
    ∃ B : Finset ℤ, B.Nonempty ∧ (∀ i ∈ B, ∀ j ∈ B, (i:ℝ)-j ≤ R) ∧
      ∀ i : ℤ, |(i:ℝ)-s| ≤ R/2 → i ∈ B := by
  have hmem : ∀ i : ℤ, |(i:ℝ)-s| ≤ R/2 → i ∈ coneInterval (s-R/2) R := by
    intro i hi
    obtain ⟨hl,hu⟩ := abs_le.mp hi
    exact mem_coneInterval.mpr ⟨by linarith only [hl],by linarith only [hu]⟩
  by_cases h : (coneInterval (s-R/2) R).Nonempty
  · exact ⟨_,h,coneInterval_diameter _ _,hmem⟩
  refine ⟨{0},Finset.singleton_nonempty _,?_,fun i hi => (h ⟨i,hmem i hi⟩).elim⟩
  simpa using hR.le

/-- A real box missing the lattice may be replaced by a singleton.
No path covered by the list can visit that empty box. -/
lemma gap_count_lists {d : ℝ} (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ R : ℝ, 0 < R →
      ∃ (L : Finset (ℕ → ℤ)) (F : (ℕ → ℤ) → ℕ → Finset ℤ),
        (L.card:ℝ)*Real.exp (-d*n) ≤ 1/4 ∧
        (∀ y j, (F y j).Nonempty) ∧ (∀ y j, ∀ i ∈ F y j, ∀ l ∈ F y j, (i:ℝ)-l ≤ R) ∧
        ∀ x : ℕ → ℤ, x 0 = 0 → (∑ j ∈ Finset.range n, |(x (j+1):ℝ)-x j|) ≤ δ*n*R →
          ∃ y ∈ L, ∀ j < n, x j ∈ F y j := by
  obtain ⟨δ,hδ,hlists⟩ := gap_round (half_pos hd)
  obtain ⟨N,hN⟩ := exists_nat_ge (6/d)
  refine ⟨δ,hδ,N,?_⟩
  intro n hn R hR
  obtain ⟨L,hL,hl⟩ := hlists n
  choose B hB hw hm using count_interval hR
  refine ⟨L,fun y j => B (R/2*(y j:ℝ)),?_,fun _ _ => hB _,fun _ _ => hw _,?_⟩
  · refine (mul_le_mul_of_nonneg_right hL (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,show d/2*n + -d*n = -(d/2*n) by ring,
      Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    have hh := (div_le_iff₀' hd).mp (hN.trans (Nat.cast_le.mpr hn))
    linarith only [hh,Real.add_one_le_exp (d/2*n)]
  intro x hx hv
  obtain ⟨y,hy,hr⟩ := hl (fun i => (x i:ℝ)) R hR (by rw [hx,Int.cast_zero]) hv
  exact ⟨y,hy,fun j hj => hm _ _ (hr j hj)⟩

end TetrominoDeposition.Ages.Diagram
