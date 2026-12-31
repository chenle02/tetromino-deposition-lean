/-
Le Chen. Displacement charge under concatenation and enlargement. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.DyadicBox.Concatenate
public import TetrominoDeposition.Ring.DyadicBox.Grid
public import TetrominoDeposition.Ring.DyadicBox.Tiling

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Box

open Graphical Lift Confined

variable {n : Counts} {m : Cell.Bits} {x y z q r : ℤ} {J : Set ℤ}
  {s a b t : Time} {v d A B : ℝ}

lemma bound.merge (hd : 0 ≤ d) (h₁ : bound v d A a b z y q)
    (h₂ : bound v d B b t x z r) :
    bound v d (A+B) a t x y (q+r) := by
  have tri := mul_le_mul_of_nonneg_left (abs_sub_le (x : ℝ) z y) hd
  unfold bound at *
  rw [Int.cast_add]
  linarith only [h₁,h₂,tri]

lemma bound.shorten (hv : 0 ≤ v) (hq : q ≤ r) (e : ℝ)
    (hl : (t : ℝ) - s ≤ (b : ℝ) - a + 2 * e)
    (h : bound v d A s t x y r) : bound v d (A+2*v*e) a b x y q := by
  have hr : (q : ℝ) ≤ r := by exact_mod_cast hq
  unfold bound at *
  linarith only [hr,h,mul_le_mul_of_nonneg_left hl hv]

def paid (n : Counts) (m : Cell.Bits) (J : Set ℤ) (v d : ℝ) (s t : Time) (E : ℝ) : Prop :=
  ∀ (x y q : ℤ) (V : Set ℤ), V ⊆ J → traceLine n m s (Ioc s t) x y q V →
    bound v d E s t x y q

lemma paid.empty (n : Counts) (m : Cell.Bits) (J : Set ℤ) (v d : ℝ) (s : Time) :
    paid n m J v d s s 0 := by
  intro x y q V _ h
  have no : ∀ u ∈ Ioc s s, ¬ring n x u := fun _ hz => (hz.1.not_ge hz.2).elim
  obtain ⟨rfl,rfl,_⟩ := (route_empty no).mp h
  simp [bound]

lemma paid.raise (he : A ≤ B) (h : paid n m J v d s t A) : paid n m J v d s t B := by
  intro x y q V hv hq
  have ha := h x y q V hv hq
  unfold bound at *
  linarith only [ha,he]

lemma paid.merge (hd : 0 ≤ d) (hsa : s ≤ a) (hat : a ≤ t)
    (hl : paid n m J v d s a A) (hr : paid n m J v d a t B) :
    paid n m J v d s t (A+B) := by
  intro x y q V hv hq
  obtain ⟨z,r,l,U,W,h₁,h₂,rfl,rfl⟩ := trace_cut hsa hat hq
  rw [union_subset_iff] at hv
  exact bound.merge hd (hl z y l W hv.2 h₂) (hr x z r U hv.1 h₁)

/-- Apply the dyadic tiling to the charge for every possible pair of sites. -/
lemma aligned (hd : 0 ≤ d) {k : ℕ} {E : ℕ → ℝ} (he : ∀ j ≤ k, 0 ≤ E j)
    (hc : ∀ j ≤ k, ∀ i < 2^j, paid n m J v d (grid s t j i) (grid s t j (i+1)) (E j))
    {p q : ℕ} (hp : p ≤ q) (hq : q ≤ 2^k) :
    paid n m J v d (grid s t k p) (grid s t k q) (2 * ∑ j ∈ Finset.range (k+1), E j) := by
  refine tile (fun i j => paid n m J v d (grid s t k i) (grid s t k j)) k E he
    (fun _ _ => paid.empty n m J v d _) (fun _ _ _ _ h => paid.raise h) ?_ ?_ p q hp hq
  · intro i j l _ _ hij hjl _
    exact paid.merge hd (grid_mono s t k hij) (grid_mono s t k hjl)
  · intro j hj i hi
    rw [grid_refine s t hj,grid_refine s t hj]
    exact hc j hj i hi

end TetrominoDeposition.Ring.Box
