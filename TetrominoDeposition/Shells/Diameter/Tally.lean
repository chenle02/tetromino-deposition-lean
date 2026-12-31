/-
Le Chen. The finite counting estimate for a small interval. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.TallyCounts
public import TetrominoDeposition.Shells.Diameter.TallyGain
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Shells.Diameter.Data

open Cell (AxisZ)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma tally (I : Finset (ℕ × ℤ)) (J : Finset ℤ) (Y : ℤ → Set AxisZ)
    (V E : ℤ → ℕ × ℤ → Set AxisZ) (A B : Set Ω) {m : ℕ} {p t δ : ℝ}
    (hm : 0 < m) (hp : 0 < p) (ht : 0 < t)
    (hY : ∀ j ∈ J, MeasurableSet (Y j))
    (hV : ∀ j ∈ J, ∀ i ∈ I, MeasurableSet (V j i))
    (hE : ∀ j ∈ J, ∀ i ∈ I, MeasurableSet (E j i))
    (hramp : ∀ j ∈ J, ∀ i ∈ I, p * D.μ.real (V j i \ Y j) ≤
      D.μ.real (E j i ∩ Y j) - D.μ.real (E j i) * D.μ.real (Y j))
    (htail : ∀ j ∈ J, D.μ.real {X | t ≤ ∑ i ∈ I, centered D.μ (E j i) X} ≤ δ)
    (hupper : ∀ᵐ ω ∂D.law, ω ∉ B → ∃ L : Finset ℤ, L.card ≤ 10 ∧
      ∀ j ∈ J, D.read ω ∈ Y j → j ∈ L)
    (hlower : ∀ᵐ ω ∂D.law, ω ∉ B → ω ∈ A → ∃ j ∈ J, D.read ω ∉ Y j ∧
      ∃ L : Finset (ℕ × ℤ), L ⊆ I ∧ m ≤ 2*L.card ∧ ∀ i ∈ L, D.read ω ∈ V j i) :
    D.law.real A ≤ D.law.real B +
      (t * (10 + (J.card:ℝ) * D.law.real B) + (J.card:ℝ) * (I.card:ℝ) * δ) / (p*m/2) := by
  have hu := D.tally_upper J Y B hY hupper
  have hl := D.tally_lower I J Y V A B hY hV hlower
  have hg (j) (hj : j ∈ J) :=
    tally_gain I (Y j) (V j) (E j) ht (hE j hj) (hramp j hj) (htail j hj)
  have hm' : 0 < p*m/2 := div_pos (mul_pos hp (Nat.cast_pos.mpr hm)) two_pos
  rw [← sub_le_iff_le_add',le_div_iff₀' hm']
  calc
    _ = p * ((m:ℝ)/2 * (D.law.real A - D.law.real B)) := by ring
    _ ≤ p * (∑ j ∈ J, ∑ i ∈ I, D.μ.real (V j i \ Y j)) := mul_le_mul_of_nonneg_left hl hp.le
    _ ≤ ∑ j ∈ J, (t * D.μ.real (Y j) + I.card * δ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hg
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hu ht.le) le_rfl

end TetrominoDeposition.Shells.Diameter.Data
