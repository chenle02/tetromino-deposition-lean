/-
Le Chen. Shifted boxes for restarts and their exponential weights. Book, Chapter 14.
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

/-- An empty starting set still gives a cover, based at zero. -/
def shiftBase (F : Finset ℤ) : ℝ := if h : F.Nonempty then (F.min' h : ℝ) else 0

/-- Sites in a half-open interval of real width D after a shift s. -/
def shiftBox (F : Finset ℤ) (D s : ℝ) (j : ℤ) : Finset ℤ :=
  Finset.Ico ⌈shiftBase F + s + j*D⌉ ⌈shiftBase F + s + j*D + D⌉

variable {F : Finset ℤ} {D s : ℝ} {x y j : ℤ}

lemma mem_shiftBox : x ∈ shiftBox F D s j ↔
    shiftBase F + s + j*D ≤ (x : ℝ) ∧ (x : ℝ) < shiftBase F + s + j*D + D := by
  rw [shiftBox, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]

lemma shiftBox_cover (F : Finset ℤ) (hD : 0 < D) (s : ℝ) (x : ℤ) :
    ∃ j : ℤ, x ∈ shiftBox F D s j := by
  let k := ⌊((x:ℝ) - shiftBase F - s) / D⌋
  have hlo : (k:ℝ)*D ≤ (x:ℝ) - shiftBase F - s :=
    (le_div_iff₀ hD).mp (Int.floor_le _)
  have hhi : (x:ℝ) - shiftBase F - s < ((k:ℝ)+1)*D :=
    (div_lt_iff₀ hD).mp (Int.lt_floor_add_one _)
  refine ⟨k, mem_shiftBox.mpr ?_⟩
  constructor <;> linarith only [hlo, hhi]

lemma shiftBox_diameter (F : Finset ℤ) (D s : ℝ) (j : ℤ) :
    ∀ x ∈ shiftBox F D s j, ∀ y ∈ shiftBox F D s j, (x:ℝ) - y ≤ D := by
  intro x hx y hy
  linarith only [(mem_shiftBox.mp hx).2, (mem_shiftBox.mp hy).1]

lemma shiftBase_bounds (hF : ∀ i ∈ F, ∀ k ∈ F, (i:ℝ) - k ≤ D) (hy : y ∈ F) :
    shiftBase F ≤ (y:ℝ) ∧ (y:ℝ) - shiftBase F ≤ D := by
  have hn : F.Nonempty := ⟨y, hy⟩
  rw [shiftBase, dite_eq_left hn]
  exact ⟨Int.cast_le.mpr (F.min'_le y hy), hF y hy _ (F.min'_mem hn)⟩

/-- At most one box width is lost when measuring from any original site. -/
lemma shiftBox_penalty (hF : ∀ i ∈ F, ∀ k ∈ F, (i:ℝ) - k ≤ D)
    (hx : x ∈ shiftBox F D s j) (hy : y ∈ F) :
    (|(j:ℝ)| - 1) * D ≤ |(x:ℝ) - y - s| := by
  obtain ⟨ha, hb⟩ := shiftBase_bounds hF hy
  obtain ⟨hc, hd⟩ := mem_shiftBox.mp hx
  rcases le_total 0 (j:ℝ) with h | h
  · rw [abs_of_nonneg h]
    exact le_trans (by linarith only [hb, hc]) (le_abs_self _)
  · rw [abs_of_nonpos h]
    exact le_trans (by linarith only [ha, hd]) (neg_le_abs _)

lemma shiftBox_summable : Summable (fun j : ℤ => Real.exp (-|(j:ℝ)| / 2)) := by
  have h : Summable (fun n : ℕ => Real.exp (-(n:ℝ) / 2)) := by
    simpa only [← mul_div_assoc, mul_neg_one] using
      Real.summable_exp_nat_mul_iff.mpr (by norm_num : (-1:ℝ)/2 < 0)
  rw [summable_int_iff_summable_nat_and_neg]
  simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] using And.intro h h

lemma shiftBox_exp_bound : ∃ C : ℝ, 0 < C ∧ ∀ J : Finset ℤ,
    (∑ j ∈ J, Real.exp (-|(j:ℝ)| / 2)) ≤ C :=
  ⟨∑' j : ℤ, Real.exp (-|(j:ℝ)| / 2),
    shiftBox_summable.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _),
    fun J => shiftBox_summable.sum_le_tsum J (fun _ _ => (Real.exp_pos _).le)⟩

end TetrominoDeposition.Ages.Diagram
