/-
Le Chen. P:sh-chord. Recover a smaller fourth-moment exponent near tilt zero. Book,
Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Centring.Margin
public import TetrominoDeposition.Sh.Centring.Multiplier
public import TetrominoDeposition.Cell.ChordSavingPower

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Centring.Saving

open Graphical Cell Cell.Chord

universe w

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {a c o κ : ℝ}

/-- On one marked model, get a physical fourth moment saving in the
original coordinates. The new interval is centred at the original zero. -/
lemma physical (hmean : MarkMeanTail.{w}) (hbias : MarkBiasBound.{w})
    (hμ : 0 < chordClock μ) (hc : Inputs μ P N B)
    {z ω : ℝ} (hg : ChordSecants (chordSpeed μ P N B) z ω) :
    ∃ γ U C : ℝ, 0 < γ ∧ γ < 1/2 ∧ 0 < U ∧ 0 < C ∧
      ∀ t : Time, 1 ≤ (t:ℝ) → ∀ u : ℝ, |u| ≤ U → ∀ y : ℤ,
        let X := fun ξ => scoreFromZero N B .output u y t ξ - (t:ℝ)*velocity P N B u
        Integrable (fun x => (X x)^4) P ∧ (∫ x, (X x)^4 ∂P) ≤ (C*(t:ℝ)^(1/2-γ))^4 := by
  obtain ⟨o,a,κ,c,ho,ha,hc',hκ,hm⟩ := physical_margin hμ hc hg
  have hz := hg.1
  have hw := hg.2.1
  let U := ω*z/32
  have hU : 0 < U := by unfold U; positivity
  have hu₀ : |o|+2*U ≤ a := by unfold U; linarith only [ho]
  let g := centred (velocity P N B) o
  have hv : ConvexOn ℝ univ g := Track.convex (speed_convex hc .output) o
  obtain ⟨H,hH,K,hK,hu⟩ := multiplier hmean hbias hμ hc ha hc' hκ hm
  have hq := (range_order hH le_rfl one_pos le_rfl).moment
  have hh : (powers H K 1).Valid :=
    powers_valid (by linarith only [hH]) hK one_pos le_rfl
  let δ := (powers H K 1).δ
  let τ := (powers H K 1).τ
  let ε := (powers H K 1).ε
  have hεδ : ε = δ/8 := rfl
  have hδ : δ ≤ 1/10000 := delta_small (by linarith only [hH])
  let e := min 1 (min U (1/chordClock μ))
  have he : 0 < e := lt_min one_pos (lt_min hU (by positivity))
  have he' : e ≤ 1 := min_le_left _ _
  let D := K*e^(-τ)*(2/e)^ε
  have hτ : 1 ≤ e^(-τ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he' (neg_nonpos.mpr hh.hτ.le)
  have h2e : 2 ≤ 2/e := by rw [le_div_iff₀ he]; linarith only [he']
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hτ)
    (Real.one_le_rpow (by linarith only [h2e]) hh.hε.le)
  have hδ' : 0 < δ := hh.hδ
  refine ⟨δ-ε,U,2*(2*D)^2,by linarith only [hεδ,hδ'],by linarith only [hεδ,hδ',hδ],
    hU,by positivity,?_⟩
  intro t ht v hu' y X
  let u := v-o
  have heq : o+u = v := by unfold u; ring
  have hsep : U ≤ a-|u| := by
    have h : |v-o| ≤ |v|+|o| := by simpa using abs_sub_le v 0 o
    unfold u
    linarith only [h,hu',hu₀]
  have hw₁ : |u| < a := by linarith only [hsep,hU]
  have hi : Integrable X P :=
    (lineScore_mean hc y (initialWindow t) .output v).1.sub (integrable_const _)
  refine Cell.ChordSaving.moment hi hD hh.hε.le (by linarith only [hεδ,hδ'])
    (by linarith only [hδ]) ht hq ?_
  intro x hx
  have hp' := zero_lt_one.trans_le ht
  have hl := limit (z:=y) (zero_lt_one.trans_le (by linarith only [hq])) hu ht hw₁ hx
  unfold markError at hl
  rw [heq] at hl
  refine hl.trans ?_
  have hed : e ≤ edgeDist a u := le_min he'
    (((min_le_right _ _).trans (min_le_left _ _)).trans hsep)
  have hr : chordClock μ ≤ 1/e := by
    rw [le_div_iff₀ he,mul_comm]
    exact (le_div_iff₀ hμ).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hwid : max 1 (width g a t u x) ≤ 2/e*((t:ℝ)+x) := by
    refine max_le ?_ ((Slope.width_upper hv hw₁ hp' hx).trans ?_)
    · nlinarith only [h2e,ht,hx]
    · have h₃ : (leftRate g a + mirrorRate g a)*t ≤ 2/e*t := by
        apply mul_le_mul_of_nonneg_right _ hp'.le
        have hr' : κ ≤ 1/e := hκ.le.trans hr
        exact (add_le_add (hm.right.trans hr') (hm.left.trans hr')).trans_eq (by ring)
      have h₄ : 2*x/edgeDist a u ≤ 2/e*x := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) he hed
      linarith only [h₃,h₄]
  have henv : envelope (powers H K 0) g a u t x ≤ D*((t:ℝ)^((1:ℝ)/2-δ)*((t:ℝ)+x)^ε) := by
    have h₅ : (edgeDist a u)^(-τ) ≤ e^(-τ) :=
      Real.rpow_le_rpow_of_nonpos he hed (neg_nonpos.mpr hh.hτ.le)
    have h₆ : (max 1 (width g a t u x))^ε ≤ (2/e)^ε*((t:ℝ)+x)^ε := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hwid hh.hε.le
    have h₇ : 0 ≤ (edgeDist a u)^(-τ) := Real.rpow_nonneg (he.trans_le hed).le _
    calc
      _ = K*(t:ℝ)^((1:ℝ)/2-δ)*((edgeDist a u)^(-τ)*(max 1 (width g a t u x))^ε) := by
        change K*((t:ℝ)^((1:ℝ)/2-δ)+0*(t:ℝ)^((1:ℝ)/2+δ))*(edgeDist a u)^(-τ)*
          (max 1 (width g a t u x))^ε = _
        ring
      _ ≤ K*(t:ℝ)^((1:ℝ)/2-δ)*(e^(-τ)*((2/e)^ε*((t:ℝ)+x)^ε)) := by gcongr
      _ = _ := by unfold D; ring
  have hn : 0 ≤ envelope (powers H K 0) g a u t x := by
    have := edge_pos hw₁
    simp only [envelope,durationFactor,powers]
    positivity
  exact Real.rpow_le_rpow (div_nonneg hn hx.le)
    (div_le_div_of_nonneg_right henv hx.le) (by linarith only [hq])

end TetrominoDeposition.Sh.Link.Centring.Saving
