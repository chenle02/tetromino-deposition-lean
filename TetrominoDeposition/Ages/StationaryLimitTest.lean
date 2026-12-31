/-
Le Chen. Bounded local tests with an independent fresh clock record. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Stationary
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {B : ℝ}

lemma stationary_bounded (hl : X.FlatLimit ν) {G : Profile ℝ → ℝ}
    (hc : Continuous G) (hb : ∃ M : ℝ, ∀ P, |G P| ≤ M)
    (hj : ∃ J : Finset ℤ, ∀ P Q, EqOn P Q (J : Set ℤ) → G P = G Q)
    (ht : ∀ t : ℝ, 0 ≤ t → (∫ ω, G (repin (fun i => X.score 0 t 0 i ω)) ∂X.law) ≤ B) :
    (∫ P, G P ∂ν) ≤ B := by
  obtain ⟨T,hT,_,h⟩ := hl.2.2
  obtain ⟨hi,he⟩ := h G hc hb hj
  refine le_of_tendsto he (Eventually.of_forall fun n => ?_)
  rw [div_le_iff₀ (hT n)]
  have hB : IntegrableOn (fun _ : ℝ => B) (Icc 0 (T n)) := integrableOn_const
  refine (setIntegral_mono_on (hi n) hB measurableSet_Icc (fun t h' => ht t h'.1)).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Icc_of_le (hT n).le, sub_zero, smul_eq_mul, mul_comm]

/-- Integrate out the fresh record before applying the local limit.
No joint measurability in time is needed beyond the tested averages. -/
lemma stationary_test (hl : X.FlatLimit ν) {F : Profile ℝ × Ω → ℝ} {M : ℝ}
    (hm : ∀ P, AEMeasurable (fun ω => F (P,ω)) X.law)
    (hb : ∀ z, |F z| ≤ M)
    (hc : ∀ᵐ ω ∂X.law, Continuous (fun P => F (P,ω)))
    (hj : ∃ J : Finset ℤ, ∀ᵐ ω ∂X.law, ∀ P Q, EqOn P Q (J : Set ℤ) → F (P,ω) = F (Q,ω))
    (hi : Integrable F (ν.prod X.law))
    (ht : ∀ t : ℝ, 0 ≤ t → Integrable
      (fun z : Ω × Ω => F (repin (fun i => X.score 0 t 0 i z.1),z.2)) (X.law.prod X.law) ∧
      (∫ z, F (repin (fun i => X.score 0 t 0 i z.1),z.2) ∂X.law.prod X.law) ≤ B) :
    (∫ z, F z ∂ν.prod X.law) ≤ B := by
  have hν := hl.1
  let G := fun P => ∫ ω, F (P,ω) ∂X.law
  have hd (P : Profile ℝ) : ∀ᵐ ω ∂X.law, ‖F (P,ω)‖ ≤ M :=
    Eventually.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hb _)
  have hG : Continuous G :=
    continuous_of_dominated (F := fun P ω => F (P,ω))
      (fun P => (hm P).aestronglyMeasurable) hd (integrable_const M) hc
  have hM (P : Profile ℝ) : |G P| ≤ M := by
    simpa only [G,Real.norm_eq_abs,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (f := fun ω => F (P,ω)) (hd P)
  rw [integral_prod _ hi]
  refine stationary_bounded hl hG ⟨M,hM⟩ ?_ ?_
  · obtain ⟨J,hJ⟩ := hj
    exact ⟨J,fun P Q h => integral_congr_ae (hJ.mono fun _ h' => h' P Q h)⟩
  · intro t ht'
    obtain ⟨h₁,h₂⟩ := ht t ht'
    exact (integral_prod _ h₁).ge.trans h₂

end TetrominoDeposition.Ages.Diagram
