/-
Le Chen. The bias at two durations. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JoinDeficitAbsorb

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace JoinDeficit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma integrate {Y G U V : Ω → ℝ} {θ r X v e b S d m J : ℝ}
    (hy : Integrable Y P) (hg : Integrable G P)
    (hu : Integrable U P) (hv : Integrable V P)
    (hm : (∫ w, G w ∂P) = m) (hj : (∫ w, U w ∂P) ≤ J*S)
    (hk : (∫ w, V w ∂P) ≤ S/200)
    (hθ : 0 < θ) (h₁ : θ*(1+2*J) ≤ 1/200) (hs : 0 ≤ S)
    (he : e*(X*v) ≤ S/200) (hb : b ≤ S/200)
    (hp : ∀ᵐ w ∂P, r*(Y w-G w-d*v) ≤ m-X*v+e*(X*v)+b+θ*S+V w+2*θ*U w) :
    r*((∫ w, Y w ∂P)-m-d*v) ≤ m-X*v+S/50 := by
  have hi := integral_mono_ae
    (((hy.sub hg).sub (integrable_const (d*v))).const_mul r)
    (((integrable_const (m-X*v+e*(X*v)+b+θ*S)).add hv).add (hu.const_mul (2*θ))) hp
  rw [integral_const_mul,integral_sub' (hy.sub hg) (integrable_const _),
    integral_sub' hy hg,integral_const,probReal_univ,one_smul,
    integral_add' ((integrable_const _).add hv) (hu.const_mul _),
    integral_add' (integrable_const _) hv,integral_const,probReal_univ,one_smul,
    integral_const_mul,hm] at hi
  linarith only [hi,he,hb,hk,mul_le_mul_of_nonneg_right h₁ hs,
    mul_le_mul_of_nonneg_left hj hθ.le]

end JoinDeficit

end TetrominoDeposition.Cell
