/-
Le Chen. Affine tails in sticky time at the central slope. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Interfaces
import TetrominoDeposition.Ages.SlabScore
import TetrominoDeposition.Speed.GainRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped NNReal

namespace TetrominoDeposition.Speed.RaysCost

open Graphical Cell Ages Rays

private lemma centred {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    (u p : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    X.d * p - X.drift*T - T * X.speed u =
      X.d * (p - (X.physical T : ℝ) * velocity X.law X.N (marks ∘ X.B) (u/X.d)) := by
  have ht : (X.physical T : ℝ) = T / X.α := Real.coe_toNNReal _ (div_nonneg hT X.pos.le)
  have hα : (X.α : ℝ) = X.d * X.d := (Real.mul_self_sqrt X.pos.le).symm
  have hd : X.d * (X.physical T : ℝ) = T / X.d := by
    rw [ht, hα, ← div_div, mul_div_cancel₀ _ X.d_pos.ne']
  rw [Diagram.speed, mul_sub X.d, ← mul_assoc X.d (X.physical T : ℝ), hd]
  ring

lemma score_zero {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    (u : ℝ) {T : ℝ} (hT : 0 ≤ T) (ω : Ω) :
    X.score 0 T u 0 ω - T * X.speed u =
      X.d * affineScore X.law X.N X.B (u/X.d) 0 0 0 (X.physical T) ω := by
  simp only [Diagram.score, slab_zero_eq, affineScore, scoreFromZero, add_zero,
    mul_zero, Function.comp_apply]
  exact centred X u _ hT

private lemma physical_piece {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
    {l r u ν h : ℝ} (hp : Piece X l r u ν h) (θ : ℝ) (hθ : |θ| ≤ h / X.d) :
    velocity X.law X.N (marks ∘ X.B) (u / X.d + θ) =
      velocity X.law X.N (marks ∘ X.B) (u / X.d) + (X.α : ℝ) * ν * θ := by
  have he : |X.d * θ| ≤ h := by
    rw [abs_mul, abs_of_pos X.d_pos, mul_comm]
    exact (le_div_iff₀ X.d_pos).mp hθ
  have hi := hp.line (u + X.d * θ)
    ⟨by linarith only [hp.left, (abs_le.mp he).1],
     by linarith only [hp.right, (abs_le.mp he).2]⟩
  unfold Diagram.speed at hi
  rw [add_div, mul_div_cancel_left₀ _ X.d_pos.ne', add_sub_cancel_left] at hi
  have hv : velocity X.law X.N (marks ∘ X.B) (u / X.d + θ) / X.d =
      velocity X.law X.N (marks ∘ X.B) (u / X.d) / X.d + ν * (X.d * θ) := by
    linarith only [hi]
  have hα : (X.α : ℝ) = X.d * X.d := (Real.mul_self_sqrt X.pos.le).symm
  rw [(div_eq_iff X.d_pos.ne').mp hv, add_mul, div_mul_cancel₀ _ X.d_pos.ne', hα]
  ring

def Bounds {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω) (u ν h T C c : ℝ) : Prop :=
  (∀ m z : ℝ, 1 ≤ z → X.law.real {ω | ∃ (x y : ℤ) (q : ℝ),
    m ≤ (y:ℝ) ∧ (y:ℝ) ≤ m + D X u T ∧ X.HasScore 0 T u x y ω q ∧
    z * D X u T < q - T*X.speed u + h/2 * |(x:ℝ) - y - T*ν|} ≤ C * Real.exp (-c*z)) ∧
  (∀ z : ℝ, 1 ≤ z → X.law.real {ω | X.score 0 T u 0 ω - T*X.speed u <
    -(z*D X u T)} ≤ C * Real.exp (-c*z))

lemma tails.{v} (aff : AffineTails.{v}) {Ω : Type v} [MeasurableSpace Ω]
    {X : Diagram Ω} {l r u ν h : ℝ} (hp : Piece X l r u ν h) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ T : ℝ in atTop, 1 ≤ D X u T →
      Bounds X u ν h T C c := by
  have hd : X.d ≤ 1 := Real.sqrt_le_one.mpr X.α.property.2
  obtain ⟨C,c,T₀,hC,hc,h₀,ha⟩ := aff X.α X.pos (u/X.d) ((X.α : ℝ)*ν) (h/X.d)
    (div_pos hp.pos X.d_pos) ((div_le_one X.d_pos).mpr hp.small)
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [eventually_ge_atTop T₀] with T ht
  intro hD
  have hT := zero_le_one.trans (h₀.trans ht)
  have hl : T₀ ≤ T / (X.α : ℝ) :=
    ht.trans ((le_div_iff₀ X.pos).mpr (mul_le_of_le_one_right hT X.α.property.2))
  have hs : (X.physical T : ℝ) = T / X.α := Real.coe_toNNReal _ (div_nonneg hT X.pos.le)
  obtain ⟨hu,hlow⟩ := ha Ω X.law X.N X.B X.clocks (physical_piece hp)
    (T / (X.α : ℝ)) hl (X.physical T) hs.le
  have scale (z : ℝ) (hz : 1 ≤ z) : X.d * (z * D X u T) ≤ z * D X u T :=
    mul_le_of_le_one_left (mul_nonneg (zero_le_one.trans hz) (zero_le_one.trans hD)) hd
  constructor
  · intro m z hz
    rw [neg_mul]
    refine (measureReal_mono ?_ (measure_ne_top X.law _)).trans (hu m z hz)
    rintro ω ⟨x,y,q,hy,hy',hq,hzq⟩
    obtain ⟨k,hk,he⟩ := hq
    rw [slab_zero_eq] at hk
    refine ⟨0,x,y,k,zero_le,hy,hy',hk,?_⟩
    have he' : (X.α : ℝ) * ν * (X.physical T : ℝ) = T * ν := by
      rw [hs, mul_right_comm, mul_div_cancel₀ _ X.pos.ne']
    have hh : X.d * (h / X.d / 2) = h / 2 := by
      rw [← mul_div_assoc, mul_div_cancel₀ _ X.d_pos.ne']
    rw [← X.scaled_pay T u x y k] at he
    rw [he, centred X u _ hT] at hzq
    refine lt_of_mul_lt_mul_left ?_ X.d_pos.le
    rw [NNReal.coe_zero, sub_zero, he', mul_add X.d, ← mul_assoc X.d (h / X.d / 2), hh]
    exact (scale z hz).trans_lt hzq
  · intro z hz
    rw [neg_mul]
    refine (measureReal_mono ?_ (measure_ne_top X.law _)).trans (hlow z hz)
    intro ω hw
    change X.score 0 T u 0 ω - T*X.speed u < -(z*D X u T) at hw
    change affineScore X.law X.N X.B (u / X.d) ((X.α : ℝ)*ν) 0 0 (X.physical T) ω <
      -(z*D X u T)
    rw [score_zero X u hT] at hw
    refine lt_of_mul_lt_mul_left ?_ X.d_pos.le
    simpa only [affineScore, mul_zero, add_zero, mul_neg] using
      hw.trans_le (neg_le_neg (scale z hz))

end TetrominoDeposition.Speed.RaysCost
