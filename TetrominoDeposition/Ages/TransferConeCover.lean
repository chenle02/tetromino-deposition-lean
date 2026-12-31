/-
Le Chen. Consecutive boxes on both sides of a real centre. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RealPartition
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Ages.Diagram

def coneInterval (s w : ℝ) : Finset ℤ := Finset.Icc ⌈s⌉ ⌊s+w⌋

lemma mem_coneInterval {s w : ℝ} {x : ℤ} :
    x ∈ coneInterval s w ↔ s ≤ (x:ℝ) ∧ (x:ℝ) ≤ s+w := by
  rw [coneInterval, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

lemma coneInterval_diameter (s w : ℝ) :
    ∀ x ∈ coneInterval s w, ∀ y ∈ coneInterval s w, (x:ℝ)-y ≤ w := by
  intro x hx y hy
  linarith only [(mem_coneInterval.mp hx).2, (mem_coneInterval.mp hy).1]

/-- A per-box estimate at distance at least j*w can be summed over both
sides of the centre. The two boxes may meet at an endpoint. -/
lemma transfer_cone_cover {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {w : ℝ} (hw : 0 < w) (m : ℝ) (E : ℤ → Ω → Prop)
    {A : ℕ → ℝ} (hA : Summable A)
    (hF : ∀ j : ℕ, ∀ F : Finset ℤ, (∀ x ∈ F, ∀ y ∈ F, (x:ℝ)-y ≤ w) →
      (∀ x ∈ F, (j:ℝ)*w ≤ |(x:ℝ)-m|) → P.real {ω | ∃ x ∈ F, E x ω} ≤ A j) :
    P.real {ω | ∃ x : ℤ, E x ω} ≤ 2 * ∑' j, A j := by
  let T (j : ℕ) := {ω | ∃ x ∈ coneInterval (m+j*w) w, E x ω} ∪
    {ω | ∃ x ∈ coneInterval (m-j*w-w) w, E x ω}
  have hT (j : ℕ) : P.real (T j) ≤ 2*A j := by
    rw [two_mul]
    refine (measureReal_union_le _ _).trans (add_le_add
      (hF j _ (coneInterval_diameter (m+j*w) w) ?_)
      (hF j _ (coneInterval_diameter (m-j*w-w) w) ?_))
    · intro x hx
      exact le_trans (by linarith only [(mem_coneInterval.mp hx).1]) (le_abs_self _)
    · intro x hx
      exact le_trans (by linarith only [(mem_coneInterval.mp hx).2]) (neg_le_abs _)
  refine real_cover (A := T) ?_ hT (hA.hasSum.mul_left 2)
  filter_upwards with ω hω
  obtain ⟨x,hx⟩ := hω
  let d := |(x:ℝ)-m|
  let j := ⌊d/w⌋₊
  have hl : (j:ℝ)*w ≤ d := (le_div_iff₀ hw).mp
    (Nat.floor_le (div_nonneg (abs_nonneg _) hw.le))
  have hu : d < ((j:ℝ)+1)*w := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
  refine ⟨j,?_⟩
  unfold d at hl hu
  rcases le_total m (x:ℝ) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hl hu
    refine Or.inl ⟨x,mem_coneInterval.mpr ?_,hx⟩
    constructor <;> linarith only [hl,hu]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hl hu
    refine Or.inr ⟨x,mem_coneInterval.mpr ?_,hx⟩
    constructor <;> linarith only [hl,hu]

end TetrominoDeposition.Ages.Diagram
