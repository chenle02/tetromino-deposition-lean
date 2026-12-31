/-
Le Chen. Exponential tail for the rise over two terminal boxes. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Spread
public import TetrominoDeposition.Ages.WideRiseLaw
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {k K u r l D ξ : ℝ}

lemma rise_small_tail (hk : X.KernelInput) (ht : X.Tails k K u r l D ξ)
    (hr : 0 ≤ r) (hl : 0 < l) (hD : 0 < D) (z : ℝ) (hz : 1 ≤ z) :
    X.law.real {ω | z*D < X.rise u r (D/l) ω} ≤ 2*K * Real.exp (-k*z) := by
  let E (y : ℤ) := {ω | ∃ x q, X.HasScore 0 r u x y ω q ∧
    z*D < q - r*X.speed u + l/2 * |(x:ℝ)-y-ξ*r|}
  have hf (F : Finset ℤ) (hF : ∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ D/l) :
      X.law.real {ω | ∃ y ∈ F, ω ∈ E y} ≤ K * Real.exp (-k*z) :=
    tails_piece hk ht hr hl hD le_rfl ⟨hr,le_rfl⟩ hz F hF
  let G := Finset.Icc ⌈-(D/l)⌉ ⌊D/l⌋
  have hm (y : ℤ) : y ∈ G ↔ |(y:ℝ)| ≤ D/l := by
    rw [abs_le, show G = Finset.Icc ⌈-(D/l)⌉ ⌊D/l⌋ from rfl,
      Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  have hG : ∀ i ∈ G, ∀ j ∈ G, (i:ℝ)-j ≤ ((2:ℕ):ℝ)*(D/l) := by
    intro i hi j hj
    rw [Nat.cast_ofNat]
    linarith only [(abs_le.mp ((hm i).mp hi)).2, (abs_le.mp ((hm j).mp hj)).1]
  have he := spread (div_pos hD hl) (by decide : 1 ≤ (2:ℕ)) E hf G hG
  rw [Nat.cast_ofNat, ← mul_assoc] at he
  refine le_trans ?_ he
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hω hhigh
  obtain ⟨y,hy,hmax⟩ := X.rise_winner u r (div_pos hD hl).le ω
  obtain ⟨x,hx⟩ := score_winner (X := X) hω.1 hω.2 0 r u y
  change z*D < X.rise u r (D/l) ω at hhigh
  rw [hmax, lt_max_iff] at hhigh
  have hs := hhigh.resolve_right (not_lt_of_ge (mul_nonneg (zero_le_one.trans hz) hD.le))
  exact ⟨y, (hm y).mpr hy, x, _, hx, hs.trans_le
    (le_add_of_nonneg_right (mul_nonneg (half_pos hl).le (abs_nonneg _)))⟩

end TetrominoDeposition.Ages.Diagram
