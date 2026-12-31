/-
Le Chen. Repeated independent selections with a prescribed number of each sign. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.SteerAim
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

open Cell

variable {u a B δ m S R k K s D w z : ℝ} {f g : ClockField → ℤ}

lemma Aim.repeat_choice (hp : X.Aim u a B δ m S R) (h : LineInput.{v}) (hk : X.KernelInput)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hf : Measurable f)
    (hg : X.GoodStart k K u s D w (f ∘ X.record s)) (hc : 0 < k)
    (hw : 0 < w) (hz : 1 ≤ z) (n : ℕ) :
    X.Aim u (a+n*s) (B+n*(z*D)) (δ+n*(K*Real.exp (-k*z)))
      (m+n*(∫ v, (f (X.record s v):ℝ) ∂X.law)) (S+n*(tailMomentConstant k K*w)^2) R := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    simpa only [Nat.cast_succ,add_mul,one_mul,add_assoc] using
      ih.step h hk (add_nonneg ha (mul_nonneg (Nat.cast_nonneg _) hs)) hs hf hg hc hw hz

lemma Aim.split (hp : X.Aim u a B δ m 0 R) (h : LineInput.{v}) (hk : X.KernelInput)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hf : Measurable f) (hg : Measurable g)
    (hf' : X.GoodStart k K u s D w (f ∘ X.record s))
    (hg' : X.GoodStart k K u s D w (g ∘ X.record s)) (hc : 0 < k)
    (hw : 0 < w) (hz : 1 ≤ z) {n j : ℕ} (hj : j ≤ n) :
    X.Aim u (a+n*s) (B+n*(z*D)) (δ+n*(K*Real.exp (-k*z)))
      (m+(j*(∫ v, (f (X.record s v):ℝ) ∂X.law) +
        ((n-j:ℕ):ℝ)*(∫ v, (g (X.record s v):ℝ) ∂X.law))) (n*(tailMomentConstant k K*w)^2) R := by
  have h₁ := hp.repeat_choice h hk ha hs hf hf' hc hw hz j
  have h₂ := h₁.repeat_choice h hk (add_nonneg ha (mul_nonneg (Nat.cast_nonneg _) hs))
    hs hg hg' hc hw hz (n-j)
  have he (x : ℝ) : j*x+((n-j:ℕ):ℝ)*x = n*x := by rw [← add_mul,← Nat.cast_add,Nat.add_sub_of_le hj]
  simpa only [zero_add,add_assoc,he] using h₂

end Diagram

end TetrominoDeposition.Ages
