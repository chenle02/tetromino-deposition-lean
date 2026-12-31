/-
Le Chen. T:sh-order, I10f. Strictly positive probability of returning at any fixed gain.
Adapted from Shells.GainFinal. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceProofRare
public import TetrominoDeposition.Sh.UprightForceProofMany
public import TetrominoDeposition.Sh.UprightForceProofRepeat

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

open Diameter (ClockLaw)
open Common (site_bounds)
open Free (bin)
open Interior
open GainFinal (window_connected)
open Repetition (joined_read)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {S : Scales} {v : ℝ → ℝ}

def AxisReturn (μ : Measure AxisZ) (S : Scales) (v : ℝ) : Prop :=
  ∀ H : ℝ, 0 < H → ∃ p t₁ : ℝ, 0 < p ∧ S.t₀ ≤ t₁ ∧
    ∀ t : ℝ, t₁ ≤ t → ∀ (a : ℝ) (y : ℤ), p ≤ odds μ a t v (-(H*S.B t)) {y} {y}

/-- L:tt-return. -/
theorem return_gain (mf : Measurable f) (reg : ∀ᵐ w ∂P, RegularAxis (f w))
    (cut : ∀ X, RegularAxis X → Cutting X) (law : ClockLaw (P.map f))
    (st : Steady (P.map f) (v 0)) (hS : S.Physical v) (hc : Forcing.Costs P f S v)
    (hB : Bins P f S (v 0)) (hR : AxisRepeated P f S (v 0)) (loss : AxisLoss P f S (v 0)) :
    AxisReturn (P.map f) S (v 0) := by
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

end TetrominoDeposition.Sh.Upright.Forcing
