/-
Le Chen. Orthogonal projections of random profiles. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.SpreadClosure
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]

def L2Columns (P : Measure Ω) (X : Ω → Surface L) : Prop :=
  ∀ x, MemLp (fun ω => X ω x) 2 P

def dotMean (P : Measure Ω) (X Y : Ω → Surface L) : ℝ :=
  ∫ ω, ∑ x, X ω x * Y ω x ∂P

variable {P : Measure Ω} {X Y Z : Ω → Surface L}

lemma dotMean_sum (hx : L2Columns P X) (hy : L2Columns P Y) :
    dotMean P X Y = ∑ x, ∫ ω, X ω x * Y ω x ∂P :=
  integral_finsetSum Finset.univ (f := fun x ω => X ω x * Y ω x)
    fun x _ => (hx x).integrable_mul (hy x)

private lemma dotMean_swap (X Y : Ω → Surface L) : dotMean P X Y = dotMean P Y X := by
  unfold dotMean
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
    Finset.sum_congr rfl fun x _ => mul_comm (X ω x) (Y ω x))

lemma dotMean_sub_left (hx : L2Columns P X) (hy : L2Columns P Y)
    (hz : L2Columns P Z) :
    dotMean P (X - Y) Z = dotMean P X Z - dotMean P Y Z := by
  have hu : L2Columns P (X - Y) := fun x => (hx x).sub (hy x)
  rw [dotMean_sum hu hz, dotMean_sum hx hz, dotMean_sum hy hz, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.sub_apply, sub_mul]
  exact integral_sub ((hx x).integrable_mul (hz x)) ((hy x).integrable_mul (hz x))

/-- Subtract the last vector. Orthogonality leaves all the earlier inner
products unchanged, so the induction applies to the residual profile. -/
lemma projection_bound (hx : L2Columns P X) (m : ℕ) (V : ℕ → Ω → Surface L)
    (hv : ∀ i < m, L2Columns P (V i))
    (ho : ∀ i < m, ∀ j < m, i ≠ j → dotMean P (V i) (V j) = 0) :
    (∑ i ∈ Finset.range m, (2 * dotMean P X (V i) - dotMean P (V i) (V i))) ≤
      dotMean P X X := by
  induction m generalizing X with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact integral_nonneg fun ω => Finset.sum_nonneg fun x _ => mul_self_nonneg (X ω x)
  | succ m ih =>
    have hm := hv m (Nat.lt_succ_self m)
    have hr : L2Columns P (X - V m) := fun x => (hx x).sub (hm x)
    have hv' (i : ℕ) (hi : i < m) := hv i (Nat.lt_succ_of_lt hi)
    have hb := ih (X := X - V m) hr hv' (fun i hi j hj =>
      ho i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
    have he : (∑ i ∈ Finset.range m, (2 * dotMean P X (V i) - dotMean P (V i) (V i))) =
        ∑ i ∈ Finset.range m, (2 * dotMean P (X - V m) (V i) - dotMean P (V i) (V i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [dotMean_sub_left hx hm (hv' i hi'),
        ho m (Nat.lt_succ_self m) i (Nat.lt_succ_of_lt hi') hi'.ne', sub_zero]
    rw [dotMean_sub_left hx hm hr, dotMean_swap X (X - V m), dotMean_swap (V m) (X - V m),
      dotMean_sub_left hx hm hx, dotMean_sub_left hx hm hm, dotMean_swap (V m) X] at hb
    rw [Finset.sum_range_succ, he]
    linarith only [hb]

end TetrominoDeposition.Ring
