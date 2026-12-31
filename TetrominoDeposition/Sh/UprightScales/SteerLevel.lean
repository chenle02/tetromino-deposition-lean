/-
Le Chen. I4a, following SQ1 Q4c. Steering around zero with signed, potentially unequal
means. Adapted for the anchor field from this project's Ages modules, SteerGridCount and
SteerLevel. Adapted from Sh/Scales/SteerLevel.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.SteerAim
public import TetrominoDeposition.Ages.SteerStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe v

namespace Diagram

open Ages.Diagram (tail_moments tailMomentConstant)

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {g : ℝ → ℝ} {L : Time → ℝ} {ν : Measure (Profile ℝ)}
  {k K C w D sign a B δ R z : ℝ} {r : Time}

lemma start_of_choice (X : Diagram Ω) (hm : Model.{v} g L ν)
    (hc : 0 < k) (hw : 0 < w) (hK : C ≤ K)
    (hp : Choice.{v} (g 0) r D w C k sign) :
    ∃ f : Counts → ℤ, Measurable f ∧ X.GoodStart k K 0 r D w (f ∘ X.record r) ∧
      let y := ∫ ω, (f (X.record r ω):ℝ) ∂X.law
      k*w ≤ sign*y ∧ |y| ≤ tailMomentConstant k C*w := by
  obtain ⟨f,hf,h⟩ := hp
  obtain ⟨hi,_,he,ht⟩ := h Ω X.law X.N X.clocks
  have hrec : X.record r = fun ω => Control.stop r (X.N ω) := by
    funext ω
    simp only [record,physical,Real.toNNReal_coe]
  refine ⟨f,hf,?_,?_⟩
  · rw [hrec]
    refine ⟨hi,fun z hz => ?_⟩
    simp only [comp_apply,fail_iff,X.speed_eq hm,neg_mul]
    exact (ht z hz).trans (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)
  rw [hrec]
  refine ⟨he,?_⟩
  have hb := (tail_moments (C := C) hi.abs.aemeasurable
    (Eventually.of_forall fun _ => abs_nonneg _) hc hw (by
      intro z hz
      rw [neg_mul]
      refine le_trans (measureReal_mono ?_) (ht z hz)
      exact fun _ hω => Or.inl hω)).2.2.1
  exact (abs_integral_le_integral_abs).trans hb

section

variable {c x b : ℝ}

lemma steer_grid_real (hc : 0 < c) (hw : 0 < w) (h₁ : c*w ≤ -a) (h₂ : c*w ≤ b) (hhi : b-a ≤ C*w)
    (n : ℕ) (hx : |x| ≤ c*n*w/2) :
    ∃ m : ℕ, m ≤ n ∧ |x - (m*a + ((n:ℝ)-m)*b)| ≤ C*w := by
  have hg : 0 < b-a := by linarith only [h₁,h₂,mul_pos hc hw]
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have ha : n*a ≤ x := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hn,(abs_le.mp hx).1,
      mul_nonneg (mul_pos hc hw).le hn]
  have hb : x ≤ n*b := by
    linarith only [mul_le_mul_of_nonneg_left h₂ hn,(abs_le.mp hx).2,
      mul_nonneg (mul_pos hc hw).le hn]
  let t := (n*b-x)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hb) hg.le
  have ht' : t ≤ (n:ℝ) := (div_le_iff₀ hg).mpr (by linarith only [ha])
  have hl : (⌊t⌋₊ : ℝ)*(b-a) ≤ n*b-x := (le_div_iff₀ hg).mp (Nat.floor_le ht)
  have hu : n*b-x < ((⌊t⌋₊ : ℝ)+1)*(b-a) := (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one t)
  refine ⟨⌊t⌋₊, Nat.floor_le_of_le ht', abs_le.mpr ?_⟩
  constructor <;> linarith only [hl,hu,hhi,hg]

lemma steer_grid (hc : 0 < c) (hw : 0 < w) (h₁ : c*w ≤ -a) (h₂ : c*w ≤ b) (hhi : b-a ≤ C*w)
    (n : ℕ) (hx : |x| ≤ c*n*w/2) :
    ∃ m : ℕ, m ≤ n ∧ |x - (m*a + ((n-m:ℕ):ℝ)*b)| ≤ C*w := by
  obtain ⟨m,hm,he⟩ := steer_grid_real hc hw h₁ h₂ hhi n hx
  exact ⟨m,hm,by rwa [Nat.cast_sub hm]⟩

end

lemma steer_level (h : LineInput.{v}) (hm : Model.{v} g L ν) (ha : 0 ≤ a)
    (hc : 0 < k) (hw : 0 < w) (hz : 1 ≤ z)
    (hK : C ≤ K) (hV : 2*tailMomentConstant k C ≤ K)
    (hg : Choice.{v} (g 0) r D w C k 1 ∧ Choice.{v} (g 0) r D w C k (-1))
    (hp : X.Aim 0 a B δ 0 0 R) (n : ℕ) :
    ∀ x : ℤ, |(x:ℝ)| ≤ k*n*w/2 →
      X.law.real (X.failure 0 (a+n*r) 0 (B+n*(z*D)) x 0) ≤
        δ + (n*K*Real.exp (-k*z) + ((K*w)^2+n*(tailMomentConstant k K*w)^2)/R^2) := by
  obtain ⟨f,hf,hf',h₁,h₁'⟩ := X.start_of_choice hm hc hw hK hg.2
  obtain ⟨q,hq,hq',h₂,h₂'⟩ := X.start_of_choice hm hc hw hK hg.1
  rw [neg_one_mul] at h₁
  rw [one_mul] at h₂
  let y := ∫ ω, (f (X.record r ω):ℝ) ∂X.law
  let t := ∫ ω, (q (X.record r ω):ℝ) ∂X.law
  have hu : t-y ≤ K*w := by
    unfold t y
    linarith only [(abs_le.mp h₁').1,(abs_le.mp h₂').2,mul_le_mul_of_nonneg_right hV hw.le]
  intro x hx
  obtain ⟨j,hj,he⟩ := steer_grid hc hw h₁ h₂ hu n hx
  have hstep := hp.split h (X.kernel h) ha r.val_nonneg hf hq hf' hq' hc hw hz hj x
  rw [zero_add] at hstep
  rw [← add_assoc, mul_assoc (n:ℝ) K]
  refine hstep.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add ?_ le_rfl)
    (sq_nonneg _)))
  simpa only [sq_abs] using! pow_le_pow_left₀ (abs_nonneg _) he 2

end Diagram

end TetrominoDeposition.Sh.UprightScales.Path
