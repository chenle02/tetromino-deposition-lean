/-
Le Chen. Uniform physical estimates and separated slopes at a fixed fraction. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.AgeTarget
public import TetrominoDeposition.Ages.SecantGap
public import TetrominoDeposition.Ages.SecantPowers

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {a γ M cap ξ q c C P k : ℝ}

lemma PhysicalBounds.mono (h : X.PhysicalBounds a γ C) (hC : C ≤ M) :
    X.PhysicalBounds a γ M := by
  have he := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg X.pos.le (1+γ/2))
  have hl (x p : ℝ) := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg (abs_nonneg x) p)
  refine ⟨h.1, fun u hu => ?_⟩
  obtain ⟨hd,h₁,h₂,h₃,h₄⟩ := h.2 u hu
  exact ⟨hd,h₁.trans (hl _ _),h₂,h₃.trans (hl _ _),fun v hv => (h₄ v hv).trans (hl _ _)⟩

lemma Secants.mono (h : X.Secants P k) (hc : c ≤ k) : X.Secants P c := by
  intro b hb
  obtain ⟨u,β,hj⟩ := h b hb
  refine ⟨u,β,fun j => ?_⟩
  obtain ⟨hx,hxy,hyz,hz,he⟩ := hj j
  have hl := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hb.1.le P)
  exact ⟨hx,hxy,hyz,hz,
    (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg two_pos.le (-P*j))).trans he⟩

/-- Both constants and the common exponent are fixed before choosing
a realization, a box parameter or a derivative level. -/
theorem physical_secants {α : unitInterval} (hα : 0 < (α:ℝ))
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hγ : 0 < γ) (hi : AgeInput.{v} α a γ)
    (hcap : cap ∈ Ioo (0:ℝ) a) (_hξ : 0 < ξ) (_hq : 1 < q) (hc : 0 < c) (_hC : 0 < C) :
    ∃ P k M : ℝ, 1 ≤ P ∧ 0 < k ∧ 0 < M ∧ AtFraction.{v} α fun X =>
      X.SpeedGap cap ξ q c C → X.PhysicalBounds a γ M ∧ X.Secants P k := by
  obtain ⟨M,_,hM,_,h⟩ := hi.2
  let d := Real.sqrt α
  have hd : 0 < d := Real.sqrt_pos.mpr hα
  have hA : 0 < d*c*(d*cap)^q/cap :=
    div_pos (mul_pos (mul_pos hd hc) (Real.rpow_pos_of_pos (mul_pos hd hcap.1) _)) hcap.1
  have hD := mul_pos hM (Real.rpow_pos_of_pos hα (1+γ/2))
  obtain ⟨P,k,hP,hk,he⟩ := secant_constant hA hD hγ q
  refine ⟨P,k,M,hP,hk,hM,?_⟩
  intro S _ Y hy hg
  have hs := (h S Y hy).2.1
  have hp := physical_bounds hs ha.1 hγ hM
  refine ⟨hp,secants_of_gap ha hγ hcap hc hM hs hp hg ?_⟩
  have hd' : Y.d = d := congrArg (fun t : unitInterval => Real.sqrt t) hy
  rw [hd',hy]
  exact he

end TetrominoDeposition.Ages.Diagram
