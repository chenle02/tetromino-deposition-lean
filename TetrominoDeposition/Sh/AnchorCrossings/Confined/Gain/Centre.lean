/- Le Chen. D1–D3, IV.1. The contradiction and the centre return on the doubled law. Adapted
from Shells.GainFinal. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Many
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Amplify
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Rare

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined.Gain

open Graphical (Counts Clocks)
open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Refill (cost)
open Variables (Scales Shape)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {S : Scales} {v : ℝ → ℝ}

/-- L:tt-return. -/
theorem return_gain (mf : Measurable f) (reg : ∀ᵐ w ∂P, RegularAxis (f w))
    (cut : ∀ X, RegularAxis X → Cutting X) (law : ClockLaw (P.map f))
    (st : Steady (P.map f) (v 0)) (hS : S.Physical v) (hc : Costs P f S v)
    (hB : Penalties P f S (v 0)) (hR : RepetitionAt P f S (v 0)) (loss : Loss P f S (v 0)) :
    ∀ H : ℝ, 0 < H → ∃ p t₁ : ℝ, 0 < p ∧ S.t₀ ≤ t₁ ∧
      ∀ t : ℝ, t₁ ≤ t → ∀ (a : ℝ) (y : ℤ),
        p ≤ odds (P.map f) a t (v 0) (-(H*S.B t)) {y} {y} := by
  intro H hH
  obtain ⟨p₀,s₁,hp₀,_,hrare⟩ := rare mf reg law hS hB
  obtain ⟨η,s₂,hη,hη1,_,hun⟩ := unlikely mf reg cut hS hc hR loss hp₀
  obtain ⟨N,ζ,κ,T₁,hN,hζ,hκ,hT₁,hlike⟩ := likely mf reg cut hS hc hη hη1
  obtain ⟨m,p,T₂,hm,hp,hT₂,hret⟩ := returns mf reg cut law st hS hc hH hκ hζ
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hm0 : 0 < m := by linarith
  let T₀ := max (max T₁ T₂) (2*N*max s₁ s₂)
  have h0 : S.t₀ ≤ T₀ := hT₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨p,m*T₀,hp,h0.trans (le_mul_of_one_le_left (hS.t₀_pos.le.trans h0) hm),?_⟩
  intro t ht a y
  let T := t/m
  have hmT : m*T = t := mul_div_cancel₀ t hm0.ne'
  have hT : T₀ ≤ T := (le_div_iff₀' hm0).mpr ht
  have hTa : T₁ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTb : T₂ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have key : ∃ l, 0 < l ∧ l ≤ T ∧ ∃ b i j,
      ζ ≤ odds (P.map f) b l (v 0) (-(κ*S.B T)) {i} {j} := by
    by_contra! hno
    have h1 := hlike T hTa fun l h1 h2 b i j => hno l h1 h2 b i j
    have hs : max s₁ s₂ ≤ T/(2*N) := (le_div_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact (le_max_right _ _).trans hT)
    have h2 := hrare (T/(2*N)) ((le_max_left _ _).trans hs) N hN (0+T/4)
      (η*S.B (T/(2*N))) 0 fun j i i' => hun _ ((le_max_right _ _).trans hs) _ _ _ _ _
    have h3 := measureReal_union_le (μ := P)
      {w | Good S (v 0) (0+T/4) (T/(2*N)) (η*S.B (T/(2*N))) 0 N (f w)}
      {w | ¬ Good S (v 0) (0+T/4) (T/(2*N)) (η*S.B (T/(2*N))) 0 N (f w)}
    rw [show {w | Good S (v 0) (0+T/4) (T/(2*N)) (η*S.B (T/(2*N))) 0 N (f w)} ∪
      {w | ¬ Good S (v 0) (0+T/4) (T/(2*N)) (η*S.B (T/(2*N))) 0 N (f w)} = univ from
        eq_univ_of_forall fun w => em _,probReal_univ] at h3
    have h4 : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le two_pos (by linarith [Real.exp_one_gt_d9])
    linarith
  obtain ⟨l,h1,h2,b,i,j,h3⟩ := key
  have h4 := hret T hTb l h1 h2 b i j h3 a y
  rw [hmT] at h4
  exact h4

end TetrominoDeposition.Sh.Crossing.Confined.Gain
