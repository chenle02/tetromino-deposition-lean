/-
Le Chen. The local tests of the regular region, each at its size Y: the depth of the search
from one site between two times, and the heights at two sites at one time. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SlabReach
public import TetrominoDeposition.Cell.ReplayDepth

@[expose] public section

open Set Filter MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical SpatialTest IncrementSupply Competition

universe u

namespace Slab

/-- The depth test from the output z at the time c, back to a, at the size Y. -/
theorem depth_test {a c : Time} (hac : a ≤ c) (z : ℤ) {Y : ℝ} (hY : 1 ≤ Y)
    (hl : (c:ℝ) - a ≤ Y) :
    ∃ F : Set ClockField, IsLocal (box c Y.toNNReal z (296 * Y)) F ∧
      ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        (∀ᵐ ω ∂P, fieldOf (N ω) (B ω) ∉ F → ¬ chain (N ω) a ⌈73 * Y⌉₊ z (Ioc a c)) ∧
        P {ω | fieldOf (N ω) (B ω) ∈ F} ≤ ENNReal.ofReal (Real.exp (-Y)) := by
  let k := ⌈73 * Y⌉₊
  let Λ := Finset.Icc (z - 4*(k:ℤ)) (z + 4*k)
  let A := box c Y.toNNReal z (296 * Y)
  have hk : (k:ℝ) ≤ 73 * Y + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hA : ∀ p : Tag, p.1 ∈ Λ → Ioc a c ⊆ A p := by
    intro p hp v hv
    rw [Finset.mem_Icc] at hp
    have a₁ : (z:ℝ) - 4*k ≤ p.1 := by exact_mod_cast hp.1
    have a₂ : (p.1:ℝ) ≤ z + 4*k := by exact_mod_cast hp.2
    refine ⟨abs_le.2 ⟨by linarith,by linarith⟩,lt_of_le_of_lt ?_ hv.1,hv.2⟩
    rw [tsub_le_iff_right, ← NNReal.coe_le_coe, NNReal.coe_add,
      Real.coe_toNNReal _ (by linarith)]
    linarith
  have hΛ : ∀ i ∈ ({z} : Finset ℤ), Finset.Icc (i - 4*(k:ℤ)) (i + 4*k) ⊆ Λ := by
    intro i hi
    rw [Finset.mem_singleton.1 hi]
  refine ⟨deepSet {z} k a c Λ A,deepSet_local _ _ _ _ _ _,fun α Ω _ P _ N B h => ⟨?_,?_⟩⟩
  · filter_upwards [regular_ae h.1] with ω hn hF hc
    obtain ⟨L,hL,-⟩ := schedule_exists hn a c Λ
    refine hF ⟨z,Finset.mem_singleton_self z,?_⟩
    rw [word_read hn (B ω) hac hA hL]
    exact (depth_word hn (B ω) hL (hΛ z (Finset.mem_singleton_self z))).1 hc
  · refine (deepSet_prob h hac hA hΛ hl (by linarith) (Nat.le_ceil _)).trans ?_
    simp

/-- The tests of the heights at the sites y and z at the time s, at the sizes
(|z − y| + x) A^j. -/
theorem space_test {α : unitInterval} (hL : LocalCover.{u} α) {om : ℝ} (h0 : 0 < om)
    (h1 : om < 1) :
    ∃ A K c : ℝ, 1 < A ∧ 1 ≤ K ∧ 0 < c ∧ ∀ (s : Time) (y z : ℤ) (x : ℝ), 1 ≤ x →
      let Y := fun j : ℕ => (|(z:ℝ) - y| + x) * A^j
      ∃ F : ℕ → Set ClockField,
        (∀ j, IsLocal (box s (K * Y j).toNNReal y (K * Y j)) (F j)) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
          (∀ᵐ ω ∂P, (∀ j, fieldOf (N ω) (B ω) ∉ F j) →
            |rest (N ω) (marks (B ω)) s y - rest (N ω) (marks (B ω)) s z| ≤ |(y:ℝ) - z| + x) ∧
          ∀ j, P {ω | fieldOf (N ω) (B ω) ∈ F j} ≤
            ENNReal.ofReal (K * (1 + Y j)^K * Real.exp (-(c * (Y j)^(1-om)))) := by
  obtain ⟨D,-,hL⟩ := hL
  obtain ⟨A,C,c,hA,hC,hc,hL⟩ := hL om h0 h1
  refine ⟨A,C+1,c,hA,by linarith,hc,fun s y z x hx => ?_⟩
  intro Y
  have hA0 : 0 < A := by linarith
  have hd : 0 ≤ |(z:ℝ) - y| := abs_nonneg _
  have hY : ∀ j, A^j ≤ Y j := fun j => le_mul_of_one_le_left (by positivity) (by linarith)
  have hY1 : ∀ j, 1 ≤ Y j := fun j => (one_le_pow₀ hA.le).trans (hY j)
  have hYd : ∀ j, |(z:ℝ) - y| ≤ Y j := fun j =>
    (show |(z:ℝ) - y| ≤ |(z:ℝ) - y| + x by linarith).trans
      (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hA.le))
  rcases eq_or_ne y z with rfl | hyz
  · refine ⟨fun _ => ∅,fun _ => isLocal_empty _,fun Ω _ P _ N B h => ⟨?_,fun j => by simp⟩⟩
    exact Eventually.of_forall fun ω _ => by simp; linarith
  let i := min y z
  let n := (z - y).natAbs
  have hn : 1 ≤ n := Int.natAbs_pos.2 (sub_ne_zero.2 hyz.symm)
  have hnr : (n:ℝ) = |(z:ℝ) - y| := by
    simp only [n, Nat.cast_natAbs]; push_cast; rfl
  obtain ⟨F,hF,hP⟩ := hL s i n hn 1 x one_pos le_rfl (by linarith)
  have hS : ∀ j, scaleAt (n+x) A j = Y j := fun j => by rw [scaleAt, hnr]
  have hi : |(i:ℝ) - y| ≤ |(z:ℝ) - y| := by
    rcases le_total y z with g | g
    · rw [show i = y from min_eq_left g, sub_self, abs_zero]; exact hd
    · rw [show i = z from min_eq_right g]
  refine ⟨F,fun j => (hF j).mono fun p => ?_,fun Ω _ P _ N B h => ⟨?_,fun j => ?_⟩⟩
  · rw [hS]
    refine box_mono (Real.toNNReal_le_toNNReal ?_) ?_ p
    · nlinarith [hY1 j]
    · linarith [hYd j]
  · filter_upwards [(hP Ω P N B h).1] with ω hω hno
    have key : |rest (N ω) (marks (B ω)) s (i+n) - rest (N ω) (marks (B ω)) s i| ≤ n + x := by
      by_contra hlt
      obtain ⟨j,hj⟩ := hω (by rw [one_mul]; exact not_le.1 hlt)
      exact hno j hj
    rw [abs_sub_comm (y:ℝ), ← hnr]
    rcases le_total y z with g | g
    · rw [show i = y from min_eq_left g, show y + (n:ℤ) = z by omega, abs_sub_comm] at key
      exact key
    · rw [show i = z from min_eq_right g, show z + (n:ℤ) = y by omega] at key
      exact key
  · have g := (hP Ω P N B h).2 j
    rw [hS, Real.one_rpow, mul_one] at g
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    refine ENNReal.ofReal_le_ofReal (g.trans ?_)
    have y0 : 0 < Y j := by linarith [hY1 j]
    have p₁ : (1 + Y j)^C ≤ (1 + Y j)^(C+1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have p₂ : (Y j)^(1-om) ≤ Y j * A^(-((j:ℝ)*om)) := by
      rw [sub_eq_add_neg, Real.rpow_add y0, Real.rpow_one]
      refine mul_le_mul_of_nonneg_left ?_ y0.le
      rw [Real.rpow_neg y0.le, Real.rpow_neg hA0.le, Real.rpow_mul hA0.le, Real.rpow_natCast]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (hY j) h0.le)
    have p₃ : Real.exp (-(c * Y j * A^(-((j:ℝ)*om)))) ≤ Real.exp (-(c * (Y j)^(1-om))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left p₂ hc.le
    have q₀ : 0 ≤ (1 + Y j)^C := Real.rpow_nonneg (by linarith) _
    exact mul_le_mul (mul_le_mul (by linarith) p₁ q₀ (by linarith)) p₃ (Real.exp_pos _).le
      (by positivity)

end Slab

end TetrominoDeposition.Cell
