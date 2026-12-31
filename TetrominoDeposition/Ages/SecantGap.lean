/-
Le Chen. Infinite separated slopes from the physical derivative estimates. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PhysicalBoundSlope
public import TetrominoDeposition.Ages.SecantStep
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {a γ M cap ξ q c C P k : ℝ}

lemma secants_of_gap (ha : a ∈ Ioc (0:ℝ) (1/4)) (hγ : 0 < γ)
    (hcap : cap ∈ Ioo (0:ℝ) a) (hc : 0 < c) (hM : 0 < M)
    (hs : X.SpeedInput a γ M) (hp : X.PhysicalBounds a γ M)
    (hg : X.SpeedGap cap ξ q c C)
    (he : ∀ b ∈ Ioc (0:ℝ) 1, ∀ j : ℕ,
      let r := secantLevel ((X.d*c*(X.d*cap)^q/cap)*b^(q-1)) j
      let L := (r/(8*(M*(X.α:ℝ)^(1+γ/2))))^γ⁻¹
      k * b^P * (2:ℝ)^(-P*j) ≤ L * (r/8 * L)) : X.Secants P k := by
  intro b hb
  let U := cap*b
  let m := (X.d*c*(X.d*cap)^q/cap)*b^(q-1)
  let D := M*(X.α:ℝ)^(1+γ/2)
  have hd : 0 < X.d := Real.sqrt_pos.mpr X.pos
  have hm : 0 < m := mul_pos (div_pos (mul_pos (mul_pos hd hc)
    (Real.rpow_pos_of_pos (mul_pos hd hcap.1) _)) hcap.1) (Real.rpow_pos_of_pos hb.1 _)
  have hD : 0 < D := mul_pos hM (Real.rpow_pos_of_pos X.pos _)
  have hU : 0 < U := mul_pos hcap.1 hb.1
  have hU' : U ≤ b/2 := by
    rw [div_eq_mul_one_div, mul_comm b]
    exact mul_le_mul_of_nonneg_right (by linarith only [ha.2,hcap.2]) hb.1.le
  have hband (x : ℝ) (hx : x ∈ Icc 0 U) : |X.d*x| ≤ a :=
    (X.physicalGap_band hcap.1 hb hx).trans hcap.2.le
  have hf : ∀ x ∈ Icc 0 U, DifferentiableAt ℝ X.physicalGap x :=
    fun x hx => (hp.2 x (hband x hx)).1.differentiableAt
  have hz : deriv X.physicalGap 0 = 0 := by
    rw [(hp.2 0 (hband 0 (left_mem_Icc.mpr hU.le))).1.deriv,
      mul_zero,speed_deriv_zero hs,mul_zero]
  have hv := physicalGap_convex hs U
  obtain ⟨u,β,hj⟩ := secant_levels hv hf hU hz hm (physicalGap_end hs hcap hg hb)
  refine ⟨u,β,fun j => ?_⟩
  obtain ⟨w,hx,hxy,hyw,hwz,ht,h₁,h₂,h₃,h₄⟩ := hj j
  refine ⟨hx,hxy,hyw.trans hwz,ht.trans hU',(he b hb j).trans ?_⟩
  exact secant_step hv hf (fun t ht s hs' => (hp.2 t (hband t ht)).2.2.2.2 s (hband s hs'))
    (hU'.trans (by linarith only [hb.2])) hD hγ (secantLevel_mem hm j).1
    hx hxy hyw hwz ht h₁ h₂ h₃ h₄

end TetrominoDeposition.Ages.Diagram
