/-
Le Chen. Physical parameters for a fixed sticky affine piece. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Interfaces
public import TetrominoDeposition.Ages.SlabScore

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
namespace TetrominoDeposition.Speed.RaysPaths
open Graphical Cell Ages Rays

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {l r u ν h : ℝ}

lemma physical_piece (w : Piece X l r u ν h) :
    0 < h/X.d ∧ h/X.d ≤ 1 ∧
    ∀ θ : ℝ, |θ| ≤ h/X.d →
      velocity X.law X.N (marks ∘ X.B) (u/X.d + θ) =
        velocity X.law X.N (marks ∘ X.B) (u/X.d) + ((X.α:ℝ) * ν) * θ := by
  refine ⟨div_pos w.pos X.d_pos, (div_le_one X.d_pos).mpr w.small, ?_⟩
  intro θ ht
  have hab : |θ*X.d| ≤ h := by
    rw [abs_mul, abs_of_pos X.d_pos]
    exact (le_div_iff₀ X.d_pos).mp ht
  obtain ⟨hl,hr⟩ := abs_le.mp hab
  have he := w.line (u + θ*X.d) ⟨by linarith [w.left], by linarith [w.right]⟩
  unfold Diagram.speed at he
  rw [add_div, mul_div_cancel_right₀ _ X.d_pos.ne'] at he
  have hd : X.d ^ 2 = X.α := Real.sq_sqrt X.pos.le
  rw [← hd]
  have e := congrArg (fun z => z * X.d) he
  rw [sub_mul, add_mul, sub_mul, div_mul_cancel₀ _ X.d_pos.ne',
      div_mul_cancel₀ _ X.d_pos.ne'] at e
  linarith

lemma physical_offset (w : Piece X l r u ν h) {θ : ℝ} (ht : offset h θ) :
    |θ/X.d| ≤ h/X.d/4 := by
  rw [abs_div,abs_of_pos X.d_pos,div_right_comm]
  apply div_le_div_of_nonneg_right _ X.d_pos.le
  have h4 : 0 < h/4 := div_pos w.pos (by norm_num)
  rcases ht with rfl | rfl | rfl
  · rw [abs_zero]; exact h4.le
  · exact (abs_of_pos h4).le
  · rw [abs_neg]; exact (abs_of_pos h4).le

lemma phys_age (X : Diagram Ω) {T s : ℝ} (hs : s ∈ Icc 0 T) (ν : ℝ) :
    X.physical s ≤ X.physical T ∧
    ((X.α : ℝ) * ν) * ((X.physical T : ℝ) - X.physical s) = ν * (T-s) := by
  refine ⟨Real.toNNReal_mono (div_le_div_of_nonneg_right hs.2 X.pos.le),?_⟩
  unfold Diagram.physical
  rw [Real.coe_toNNReal _ (div_nonneg (hs.1.trans hs.2) X.pos.le),
      Real.coe_toNNReal _ (div_nonneg hs.1 X.pos.le)]
  field_simp [X.pos.ne']

lemma phys_centre (X : Diagram Ω) (v T : ℝ) (hT : 0 ≤ T) (q : ℤ) (x y : ℤ) :
    X.d * q - X.drift * T + v * ((x : ℝ) - y) - T * X.speed v =
    X.d * (q + v/X.d * ((x : ℝ) - y) -
      X.physical T * velocity X.law X.N (marks ∘ X.B) (v/X.d)) := by
  unfold Diagram.speed Diagram.physical
  rw [Real.coe_toNNReal _ (div_nonneg hT X.pos.le)]
  have hd : X.d ^ 2 = X.α := Real.sq_sqrt X.pos.le
  rw [← hd]
  field_simp [X.d_pos.ne']
  ring

end TetrominoDeposition.Speed.RaysPaths
