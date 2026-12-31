/-
Le Chen. Few centre lists suffice for paths of small total variation. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapRoundStep
public import TetrominoDeposition.Ages.GapRoundCount
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

variable {n : ℕ} {R δ : ℝ} {x : ℕ → ℝ}

def gapChanges (n : ℕ) (y : ℕ → ℤ) (i : Fin n) := y (i.val+1) - y i.val

def gapCentres (f : Fin n → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => gapCentres f i + if h : i < n then f ⟨i,h⟩ else 0

lemma gap_centres {y : ℕ → ℤ} (hy : y 0 = 0) (i : ℕ) (hi : i ≤ n) :
    gapCentres (gapChanges n y) i = y i := by
  induction i with
  | zero => exact hy.symm
  | succ i ih =>
    rw [gapCentres,ih (Nat.le_of_succ_le hi),dite_eq_left (show i < n from hi)]
    exact add_sub_cancel _ _

lemma gap_changes_bound (hR : 0 < R) (hx : x 0 = 0)
    (hv : (∑ i ∈ Finset.range n, |x (i+1)-x i|) ≤ δ*n*R) :
    (∑ i, |(gapChanges n (gapGreedy (R/2) x) i:ℝ)|) ≤ 6*δ*n := by
  have hh := (gap_greedy (half_pos hR) hx n).2
  have hs := le_trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (abs_nonneg _))) hh
  have he := hs.trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  rw [Finset.sum_range] at he
  exact (mul_le_mul_iff_right₀ (half_pos hR)).mp (he.trans_eq (by ring))

/-- The mesh is R/2. The finite family is fixed before the path and
the scale, and the cardinality bound holds for every length. -/
lemma gap_round {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∃ L : Finset (ℕ → ℤ),
      (L.card:ℝ) ≤ Real.exp (c*n) ∧
      ∀ (x : ℕ → ℝ) (R : ℝ), 0 < R → x 0 = 0 →
        (∑ i ∈ Finset.range n, |x (i+1)-x i|) ≤ δ*n*R →
        ∃ y ∈ L, ∀ i < n, |x i - R/2*(y i:ℝ)| ≤ R/2 := by
  classical
  obtain ⟨k,hk,hw⟩ := gap_round_weight hc
  let δ := c/(12*k)
  refine ⟨δ,by unfold δ; positivity,fun n => ?_⟩
  have hb : k * (6*δ*n) ≤ c/2*n := by
    unfold δ
    exact le_of_eq (by field_simp; ring)
  obtain ⟨A,hA,ha⟩ := gap_round_count hk n hb hw
  refine ⟨A.image gapCentres,(Nat.cast_le.mpr Finset.card_image_le).trans hA,?_⟩
  intro x R hR hx hv
  let y := gapGreedy (R/2) x
  have hy : y 0 = 0 := rfl
  have hm := ha _ (gap_changes_bound hR hx hv)
  refine ⟨gapCentres (gapChanges n y),Finset.mem_image.mpr ⟨_,hm,rfl⟩,fun i hi => ?_⟩
  rw [gap_centres hy i hi.le]
  exact (gap_greedy (half_pos hR) hx i).1

end TetrominoDeposition.Ages.Diagram
