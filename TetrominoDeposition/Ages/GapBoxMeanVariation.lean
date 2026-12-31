/-
Le Chen. Summing the flat and stationary gradient differences across a box. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapSetup
public import TetrominoDeposition.Ages.StationaryProfileError

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap t : ℝ}

def boxVariation (X : Diagram Ω) (t : ℝ) (a : ℤ) (n : ℕ) (z : Profile ℝ × Ω) : ℝ :=
  ∑ k ∈ Finset.range n,
    |X.profileDelta t (a+k+1) z - X.profileDelta t (a+k) z|

lemma le_boxVariation (X : Diagram Ω) (t : ℝ) {a i : ℤ} {n : ℕ}
    (ha : a ≤ i) (hi : i ≤ a+n) (z : Profile ℝ × Ω) :
    X.profileDelta t a z - X.profileDelta t i z ≤ X.boxVariation t a n z := by
  let m := (i-a).toNat
  have hm : a+m = i := by omega
  have hmn : m ≤ n := by omega
  have he := Finset.sum_range_sub' (fun k => X.profileDelta t (a+k) z) m
  simp only [Nat.cast_add,Nat.cast_one,← add_assoc,Nat.cast_zero,add_zero,hm] at he
  rw [← he]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hmn) (fun _ _ _ => abs_nonneg _))
  exact Finset.sum_le_sum fun k _ => (le_abs_self _).trans_eq (abs_sub_comm _ _)

lemma GapSetup.box_variation_cost (G : X.GapSetup ν cap) (ht : 1 ≤ t) (a : ℤ) (n : ℕ) :
    Integrable (X.boxVariation t a n) (ν.prod X.law) ∧
    (∫ z, X.boxVariation t a n z ∂ν.prod X.law) ≤ n*(G.D*X.slope 0 (1/8) cap t) := by
  have hi := profileDelta_integrable G.line G.limit G.inv (zero_le_one.trans ht)
  let f (k : ℕ) (z : Profile ℝ × Ω) :=
    |X.profileDelta t (a+k+1) z - X.profileDelta t (a+k) z|
  have hj (k : ℕ) (_ : k ∈ Finset.range n) : Integrable (f k) (ν.prod X.law) :=
    ((hi _).sub (hi _)).abs
  have hb (k : ℕ) (_ : k ∈ Finset.range n) :
      (∫ z, f k z ∂ν.prod X.law) ≤ G.D*X.slope 0 (1/8) cap t := by
    simp_rw [f,profileDelta_step]
    exact ((stationary_gradient_law G.line G.inv t (a+k)).comp
      continuous_abs.measurable).integral_eq.trans_le ((G.stat.2 ν G.limit).2 t ht).2.2
  refine ⟨integrable_finsetSum _ hj,(integral_finsetSum _ hj).trans_le
    ((Finset.sum_le_sum hb).trans_eq ?_)⟩
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end TetrominoDeposition.Ages.Diagram
