/-
Le Chen. A union bound over exactly n terminal intervals. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Horizon
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {w A : ℝ} {n : ℕ}

/-- Shared endpoints are allowed, including the far endpoint n*w. -/
private lemma spread_index (hw : 0 < w) (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Icc 0 (n*w)) :
    ∃ k ∈ Finset.range n, x ∈ Icc ((k:ℝ)*w) (((k:ℝ)+1)*w) := by
  rcases hx.2.eq_or_lt with he | ht
  · have h : ((n-1:ℕ):ℝ)+1 = n := by exact_mod_cast Nat.sub_add_cancel hn
    refine ⟨n-1,Finset.mem_range.mpr (by omega),?_,?_⟩
    · rw [he,← h,add_mul,one_mul]
      exact le_add_of_nonneg_right hw.le
    · rw [h,he]
  have hx' := div_nonneg hx.1 hw.le
  refine ⟨⌊x/w⌋₊,Finset.mem_range.mpr ?_,?_,?_⟩
  · exact (Nat.floor_lt hx').mpr ((div_lt_iff₀ hw).mpr ht)
  · exact (le_div_iff₀ hw).mp (Nat.floor_le hx')
  · exact ((div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)).le

lemma spread (hw : 0 < w) (hn : 1 ≤ n) (E : ℤ → Set Ω)
    (h : ∀ F : Finset ℤ, (∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ w) →
      P.real {ω | ∃ i ∈ F, ω ∈ E i} ≤ A)
    (G : Finset ℤ) (hG : ∀ i ∈ G, ∀ j ∈ G, (i:ℝ)-j ≤ n*w) :
    P.real {ω | ∃ i ∈ G, ω ∈ E i} ≤ n*A := by
  classical
  obtain ⟨a,ha⟩ : ∃ a : ℤ, ∀ i ∈ G, (i:ℝ)-a ∈ Icc 0 (n*w) := by
    rcases G.eq_empty_or_nonempty with hG' | hG'
    · exact ⟨0,by simp [hG']⟩
    exact ⟨G.min' hG',fun i hi => ⟨sub_nonneg.mpr (Int.cast_le.mpr (G.min'_le i hi)),
      hG _ hi _ (G.min'_mem hG')⟩⟩
  let F (k : ℕ) := G.filter fun i : ℤ => (i:ℝ)-a ∈ Icc ((k:ℝ)*w) (((k:ℝ)+1)*w)
  let B (k : ℕ) := {ω | ∃ i ∈ F k, ω ∈ E i}
  have hb (k : ℕ) : P.real (B k) ≤ A := by
    refine h (F k) ?_
    intro i hi j hj
    have hu := (Finset.mem_filter.mp hi).2.2
    have hl := (Finset.mem_filter.mp hj).2.1
    linarith only [hu,hl]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le (Finset.range n) B).trans ?_)
  · rintro ω ⟨i,hi,he⟩
    obtain ⟨k,hk,hk'⟩ := spread_index hw hn (ha i hi)
    exact mem_iUnion₂.mpr ⟨k,hk,i,Finset.mem_filter.mpr ⟨hi,hk'⟩,he⟩
  · refine (Finset.sum_le_sum fun k _ => hb k).trans_eq ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end TetrominoDeposition.Ages.Diagram
