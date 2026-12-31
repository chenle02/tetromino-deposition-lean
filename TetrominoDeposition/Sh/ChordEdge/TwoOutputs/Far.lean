/- Le Chen. P:sh-chord B4. Square separation at distant outputs. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.FarCovariance

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} {N : Ω → Counts} {B : Ω → Marks}

private lemma difference_lower {X Y : Ω → ℝ} {b ε M : ℝ}
    (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (ex : (∫ ω, X ω ∂P) = -b) (ey : (∫ ω, Y ω ∂P) = -b)
    (hb : 0 ≤ b) (hb' : b ≤ ε/2*M) (hc : |covariance X Y P| ≤ ε^2/4*M^2) :
    (∫ ω, (X ω)^2 ∂P) ≤ (∫ ω, (Y ω-X ω)^2 ∂P) + (ε*M)^2 := by
  rw [covariance_eq_sub hx hy,ex,ey] at hc
  have hc' : (∫ ω, X ω * Y ω ∂P) - (-b)*(-b) ≤ ε^2/4*M^2 :=
    (le_abs_self _).trans hc
  have he : (∫ ω, (Y ω-X ω)^2 ∂P) =
      (∫ ω, (X ω)^2 ∂P) + (∫ ω, (Y ω)^2 ∂P) - 2 * (∫ ω, X ω * Y ω ∂P) := by
    have hi : Integrable (fun ω => X ω * Y ω) P := hx.integrable_mul hy
    rw [← integral_const_mul,← integral_add hx.integrable_sq hy.integrable_sq,
      ← integral_sub (hx.integrable_sq.fun_add hy.integrable_sq) (hi.const_mul _)]
    exact integral_congr_ae (ae_of_all P fun ω => by ring)
  rw [he]
  have hn : 0 ≤ ∫ ω, (Y ω)^2 ∂P := integral_nonneg fun _ => sq_nonneg _
  linarith only [hn,hc',pow_le_pow_left₀ hb hb' 2]

/-- Uniform in the horizon. The separation constant converts the physical
search radius to normalized time. -/
theorem far (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) {v : ℝ}
    (hs : Sizes μ P N B v)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T →
      r*v - (∫ ω, chordScore μ N B r 0 0 ω ∂P) ≤ ε * scale μ P N B v T r) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ T : ℝ, r ≤ T →
      ∀ i j : ℤ, D*r ≤ |(j:ℝ)-i| →
        let M := scale μ P N B v T r
        let F := chordScore μ N B r 0
        (∫ ω, (F 0 ω - r*v)^2 ∂P) ≤ (∫ ω, (F j ω - F i ω)^2 ∂P) + (ε*M)^2 := by
  refine ⟨max 1 (2000/chordClock μ),le_max_left _ _,fun ε hε => ?_⟩
  let δ := ε^2/4
  have hδ : 0 < δ := by positivity
  let K := max 1 (54/δ)
  filter_upwards [hb (ε/2) (by positivity),eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (max 1 (K^2/δ) * chordClock μ)] with r hb' hr hl T hT i j hij
  intro M F
  have ht : (chordTime μ r : ℝ) = r / chordClock μ :=
    Real.coe_toNNReal _ (div_nonneg (zero_le_one.trans hr) hμ.le)
  have hlt : max 1 (K^2/δ) ≤ (chordTime μ r : ℝ) := by
    rw [ht,le_div_iff₀ hμ]
    exact hl
  have hij' : 2000 * (chordTime μ r : ℝ) ≤ |(j:ℝ)-i| := by
    rw [ht,← mul_div_assoc,← div_mul_eq_mul_div]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hr)).trans hij
  have hcov := far_covariance hc hs hr hT hδ (le_max_left _ _) (le_max_right _ _)
    ((le_max_left _ _).trans hlt) ((le_max_right _ _).trans hlt) hij'
  let G := fun a ω => F a ω - r*v
  have mG (a : ℤ) : MemLp (G a) 2 P :=
    (flat_fourth hc hs hr hT a).1.mono_exponent (by norm_num)
  have hd (a : ℤ) : IdentDistrib (G a) (G 0) P P :=
    (Cell.same_score hc .output 0 (chordTime μ r) a).comp (measurable_id.sub_const (r*v))
  obtain ⟨_,_,_,_,hi,hdef⟩ := (hs T (hr.trans hT)).2 r ⟨hr,hT⟩
  let b := r*v - ∫ ω, F 0 ω ∂P
  have eg (a : ℤ) : (∫ ω, G a ω ∂P) = -b := by
    rw [(hd a).integral_eq]
    dsimp only [G,b]
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,neg_sub]
  have hm : IdentDistrib (fun ω => (G i ω)^2) (fun ω => (G 0 ω)^2) P P :=
    (hd i).comp (show Measurable (fun z : ℝ => z^2) from by fun_prop)
  refine hm.integral_eq.symm.trans_le ((difference_lower (mG i) (mG j)
    (eg i) (eg j) hdef.1 (hb' T hT) hcov).trans_eq ?_)
  congr 1
  exact integral_congr_ae (ae_of_all P fun ω => by simp only [G,sub_sub_sub_cancel_right])

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
