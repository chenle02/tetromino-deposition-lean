/- Le Chen. B2–B4. A joint depth and connection event over the finite grid of D. -/
module

public import TetrominoDeposition.Sh.CutMass.Gradient.Window
public import TetrominoDeposition.Sh.CutMass.Gradient.Walk
@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

namespace Gradient

def sites (Q : ℝ) := Finset.Icc (-⌊Q⌋) ⌊Q⌋

def grid (T : Time) (Q : ℝ) :=
  Finset.range (⌊(T : ℝ)⌋₊ + 1) ×ˢ (sites Q ×ˢ sites Q)

lemma in_sites {Q : ℝ} {x : ℤ} (h : |(x : ℝ)| ≤ Q) : x ∈ sites Q := by
  have hi : |x| ≤ ⌊Q⌋ := Int.le_floor.mpr (by simpa using h)
  exact Finset.mem_Icc.mpr (abs_le.mp hi)

lemma card_grid {T : Time} {Q : ℝ} (hT : (T:ℝ) ≤ Q) (hQ : 1 ≤ Q) :
    ((grid T Q).card : ℝ) ≤ 18*Q^3 := by
  have hx : (↑(⌊(T:ℝ)⌋₊ + 1) : ℝ) ≤ 2*Q := by
    push_cast
    have ht : (↑⌊(T:ℝ)⌋₊ : ℝ) ≤ (T:ℝ) := Nat.floor_le (show 0 ≤ (T:ℝ) from T.2)
    linarith
  have hy : ((sites Q).card : ℝ) ≤ 3*Q := by
    have h₀ : 0 ≤ ⌊Q⌋ := Int.floor_nonneg.mpr (by linarith)
    rw [sites,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [Int.floor_le Q]
  rw [grid,Finset.card_product,Finset.card_product,Finset.card_range,Nat.cast_mul,Nat.cast_mul]
  exact (mul_le_mul hx (mul_le_mul hy hy (by positivity) (by positivity))
    (by positivity) (by positivity)).trans_eq (by ring)

/-- A failed test at a deterministic grid point. Elapsed age is rounded
down, then converted to physical clock time c. -/
def bad (n : Counts) (T : Time) (w : ℕ) (R : ℝ) (j : ℕ × ℤ × ℤ) : Prop :=
  let c := T - (j.1 : Time)
  let s := c - (w : Time)
  chain n s (200*w+1) j.2.1 (Ioc s c) ∨
    |(j.2.2:ℝ)-j.2.1| ≤ R + 3 ∧
    Cell.passage n (Cell.marks full) s (s + ((w-1:ℕ) : Time)) j.2.2 j.2.1 < 0

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T : Time} {δ n R C₀ J : ℝ} {w : ℕ}

lemma trial (hN : Clocks P N) (hf : Fast.{u} δ) (hn : 0 < n)
    (hw : power C₀ J * Real.log n ≤ w)
    (hR : R + 3 + power C₀ J * Real.log n ≤ δ * ((w-1:ℕ) : ℝ)) (j : ℕ × ℤ × ℤ) :
    P.real {ω | bad (N ω) T w R j} ≤ 2 * n^(-power C₀ J) := by
  let c := T - (j.1 : Time)
  let s := c - (w : Time)
  let A := {ω | chain (N ω) s (200*w+1) j.2.1 (Ioc s c)}
  let B := {ω | |(j.2.2:ℝ)-j.2.1| ≤ R + 3 ∧
    Cell.passage (N ω) (Cell.marks full) s (s + ((w-1:ℕ) : Time)) j.2.2 j.2.1 < 0}
  have hsc : s ≤ c := tsub_le_self
  have hcs : (c:ℝ) ≤ s + (w:ℝ) := by
    exact_mod_cast (show c ≤ s + (w:Time) from tsub_le_iff_right.mp le_rfl)
  rw [two_mul,Real.rpow_def_of_pos hn]
  refine (measureReal_union_le A B).trans (add_le_add ?_ ?_)
  · refine (depth hN hsc (k := 200*w+1) ?_ (by omega)).trans (Real.exp_le_exp.mpr ?_)
    · push_cast; linarith
    · push_cast; linarith [Nat.cast_nonneg (α := ℝ) w]
  · by_cases hb : |(j.2.2:ℝ)-j.2.1| ≤ R + 3
    · refine (measureReal_mono (show B ⊆ {ω | Cell.passage (N ω) (Cell.marks full) s (s + ((w-1:ℕ) : Time)) j.2.2 j.2.1 < 0} from fun _ h => h.2) (measure_ne_top P _)).trans
        ((hf Ω P N hN s (w-1) j.2.2 j.2.1).trans (Real.exp_le_exp.mpr ?_))
      rw [Int.cast_sub]; linarith
    · have he : B = ∅ := eq_empty_of_forall_notMem fun _ h => hb h.1
      rw [he,measureReal_empty]; positivity

theorem trials (hN : Clocks P N) (hf : Fast.{u} δ) (hn : 0 < n)
    (hw : power C₀ J * Real.log n ≤ w)
    (hR : R + 3 + power C₀ J * Real.log n ≤ δ * ((w-1:ℕ) : ℝ))
    (ht : 1 ≤ (T:ℝ)) (ht' : (T:ℝ) ≤ n^(C₀+1)) :
    ∃ F : Set Ω, MeasurableSet F ∧ P.real Fᶜ ≤ 36 * n^(-J) ∧
      ∀ ω ∈ F, ∀ j ∈ grid T (n^(C₀+1)), ¬bad (N ω) T w R j := by
  let A := fun j => {ω | bad (N ω) T w R j}
  have hu : P.real (⋃ j ∈ grid T (n^(C₀+1)), A j) ≤ 36 * n^(-J) := by
    refine (measureReal_biUnion_finset_le _ A).trans
      ((Finset.sum_le_sum (fun j _ => trial (T := T) hN hf hn hw hR j)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (card_grid ht' (ht.trans ht'))
      (by positivity : 0 ≤ 2*n^(-power C₀ J))).trans_eq ?_
    rw [← Real.rpow_mul_natCast hn.le]
    calc _ = 36*(n^((C₀+1)*(3:ℕ))*n^(-power C₀ J)) := by ring
         _ = _ := by rw [← Real.rpow_add hn]; unfold power; push_cast; ring_nf
  obtain ⟨F,hF,hP,h⟩ := avoid hu
  exact ⟨F,hF,hP,fun ω hω j hj hj' =>
    h ω hω (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hj'⟩⟩)⟩

end Gradient

end TetrominoDeposition.Sh.Cuts.Parts
