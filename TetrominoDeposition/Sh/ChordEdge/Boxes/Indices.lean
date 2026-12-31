/-
Le Chen. P:sh-chord B1. Unit boxes along all paths obeying the travel bound. Adapted from
Cell/Edge/BoxClaim. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Events
public import TetrominoDeposition.Cell.Edge.BoxClaim

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

open Finset (range mem_range card_range)
open Edge (signedBall listOf listOf_zero div_sub_div_le mem_signedBall_of)
variable {r D : ℝ} {k : ℕ}

def budget (D : ℝ) := 2 * ⌈D⌉₊ + 1

def start (r : ℝ) (j : ℤ) := j * (⌊r⌋₊ : ℤ)

/-- An index list with integer variation budget depending only on D. -/
lemma indices (hr : 1 ≤ r) {p : ℕ → ℤ} (hpk : p k = 0) (hd : travel r k p ≤ D * k) :
    ∃ sv ∈ signedBall k (budget D * k), ∀ i ≤ k,
      p (k - i) ∈ Icc (start r (listOf sv i)) (start r (listOf sv i) + (⌊r⌋₊ : ℤ)) := by
  have hr0 : 0 < r := by linarith
  let w := ⌊r⌋₊
  have hw : 0 < w := Nat.floor_pos.mpr hr
  have hwR : (0:ℝ) < w := by exact_mod_cast hw
  have hw2 : r ≤ 2 * w := by
    have hh : (1:ℝ) ≤ w := by exact_mod_cast hw
    have hf : r < w + (1:ℝ) := Nat.lt_floor_add_one r
    linarith
  have hvarR : ∑ j ∈ range k, |(p j : ℝ) - p (j+1)| ≤ D * k * r := by
    have h := mul_le_mul_of_nonneg_right hd hr0.le
    simpa only [travel,disp,abs_div,abs_of_pos hr0,← Finset.sum_div,div_mul_cancel₀ _ hr0.ne']
      using h
  set Lst : ℕ → ℤ := fun i => p (k - i) / w
  set sv : Fin k → ℤ := fun m => Lst (m + 1) - Lst m
  have hlist : ∀ i ≤ k, listOf sv i = Lst i := by
    intro i
    induction i with
    | zero => intro _; simp [listOf_zero, Lst, hpk]
    | succ i ih =>
      intro hi
      have e : listOf sv (i + 1) = listOf sv i + Edge.ext sv i := by
        simp [listOf, Finset.sum_range_succ]
      rw [e, ih (by omega)]
      simp only [Edge.ext, dite_eq_left (show i < k by omega), sv]
      ring
  have hrefl : ∀ F : ℤ → ℤ → ℝ, ∑ i ∈ range k, F (p (k - (i + 1))) (p (k - i)) =
      ∑ j ∈ range k, F (p j) (p (j + 1)) := by
    intro F
    rw [← Finset.sum_range_reflect (fun j => F (p j) (p (j + 1))) k]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show k - 1 - i = k - (i + 1) by omega, show k - (i + 1) + 1 = k - i by omega]
  refine ⟨sv, ?_, ?_⟩
  swap
  · intro i hi
    rw [hlist i hi]
    have h := Edge.mem_box.mp (Edge.mem_box_div hw (p (k-i)))
    exact ⟨h.1,h.2.le⟩
  apply mem_signedBall_of
  have hsum : ∑ m, |sv m| = ∑ i ∈ range k, |Lst (i + 1) - Lst i| :=
    Fin.sum_univ_eq_sum_range (fun i => |Lst (i + 1) - Lst i|) k
  have hstep : ∀ i ∈ range k, ((w:ℝ) * |Lst (i + 1) - Lst i| : ℝ) ≤
      |(p (k - (i + 1)) : ℝ) - p (k - i)| + w := fun i _ => by
    exact_mod_cast div_sub_div_le hw (p (k - (i + 1))) (p (k - i))
  have hR : (w:ℝ) * ((∑ m, |sv m| : ℤ) : ℝ) ≤ (w:ℝ) * ((budget D:ℝ) * k) := by
    rw [hsum]; push_cast
    rw [Finset.mul_sum]
    calc ∑ i ∈ range k, (w:ℝ) * |(Lst (i + 1) : ℝ) - Lst i|
        ≤ ∑ i ∈ range k, (|(p (k - (i + 1)) : ℝ) - p (k - i)| + w) :=
          Finset.sum_le_sum fun i hi => by exact_mod_cast hstep i hi
      _ = ∑ j ∈ range k, |(p j : ℝ) - p (j + 1)| + k * w := by
          rw [Finset.sum_add_distrib, hrefl (fun x y => |(x : ℝ) - y|), Finset.sum_const,
            card_range, nsmul_eq_mul]
      _ ≤ D * k * r + k * w := by linarith
      _ ≤ (⌈D⌉₊:ℝ) * k * (2 * w) + k * w := by
          have hv := Nat.le_ceil D
          gcongr
      _ = (w:ℝ) * ((budget D:ℝ) * k) := by unfold budget; push_cast; ring
  have hu := le_of_mul_le_mul_left hR hwR
  exact_mod_cast hu

end TetrominoDeposition.Sh.ChordEdge.Boxes
