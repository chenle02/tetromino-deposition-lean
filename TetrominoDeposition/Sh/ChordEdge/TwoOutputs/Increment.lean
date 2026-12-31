/- Le Chen. P:sh-chord, B4. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.Barrier
public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.Base

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs
open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}

/-- The only estimates needed when the two current outputs are separated.
The flat comparison b may have larger fluctuations than the reward error. -/
structure Moves (P : Measure Ω) (b c h : Ω → ℝ) (ε τ : ℝ) : Prop where
  ci : Integrable c P
  hi : Integrable h P
  cz : (∫ ω, c ω ∂P) = 0
  hz : (∫ ω, h ω ∂P) = 0
  bi : Integrable (fun ω => (b ω)^2) P
  di : Integrable (fun ω => (c ω-b ω)^2) P
  fi : Integrable (fun ω => (b ω)^4) P
  si : Integrable (fun ω => (h ω)^2) P
  low : ε^2 - τ^2 ≤ ∫ ω, (b ω)^2 ∂P
  err : (∫ ω, (c ω-b ω)^2 ∂P) ≤ 4*τ^2
  high : (∫ ω, (b ω)^4 ∂P) ≤ 32
  off : (∫ ω, (h ω)^2 ∂P) ≤ 4*τ^2

def linStep (A z x b c h : ℝ) : ℝ :=
  barrier A z x + 2*x*c - 16*A^2*z*h +
      (b^2/2 - (c-b)^2 - b^4/A^2 - 8*A^2*h^2)

lemma expected_step {A ε τ : ℝ} (hl : 32/A^2 ≤ ε^2/8)
    (ht : (5+32*A^2)*τ^2 ≤ ε^2/8)
    {b c h : Ω → ℝ} (hm : Moves P b c h ε τ) (z x : ℝ) :
    let f := fun ω => linStep A z x (b ω) (c ω) (h ω)
    Integrable f P ∧ barrier A z x + ε^2/8 ≤ ∫ ω, f ω ∂P := by
  have i₁ : Integrable (fun ω => barrier A z x + 2*x*c ω) P :=
    (integrable_const _).add (hm.ci.const_mul _)
  have i₂ : Integrable (fun ω => barrier A z x + 2*x*c ω - 16*A^2*z*h ω) P :=
    i₁.sub (hm.hi.const_mul _)
  have i₃ : Integrable (fun ω => (b ω)^2/2 - (c ω-b ω)^2) P :=
    (hm.bi.div_const 2).sub hm.di
  have i₄ : Integrable (fun ω => (b ω)^2/2 - (c ω-b ω)^2 - (b ω)^4/A^2) P :=
    i₃.sub (hm.fi.div_const (A^2))
  have i₅ : Integrable (fun ω => (b ω)^2/2 - (c ω-b ω)^2 - (b ω)^4/A^2 - 8*A^2*(h ω)^2) P :=
    i₄.sub (hm.si.const_mul (8*A^2))
  refine ⟨i₂.add i₅,?_⟩
  dsimp only [linStep]
  rw [integral_add i₂ i₅,integral_sub i₁ (hm.hi.const_mul _),
    integral_add (integrable_const _) (hm.ci.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, hm.cz,
    integral_const_mul, hm.hz, integral_sub i₄ (hm.si.const_mul _),
    integral_sub i₃ (hm.fi.div_const _), integral_sub (hm.bi.div_const _) hm.di,
    integral_div, integral_div, integral_const_mul]
  have hq := (div_le_div_of_nonneg_right hm.high (sq_nonneg A)).trans hl
  linarith only [hq,ht,hm.low,hm.err, mul_le_mul_of_nonneg_left hm.off (sq_nonneg A),
    sq_nonneg τ, sq_nonneg ε]

/-- First take the test wide enough, then fix the number of steps.
The B3 tolerance can depend on both. -/
lemma parameters {ε : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1) (C D : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ 8*C*(2+2*D)+40 < A ∧ 32/A^2 ≤ ε^2/8 ∧
      ∃ n : ℕ, 4*A^2 ≤ n*(ε^2/8) ∧ n*(ε^2/8) ≤ 8*A^2 ∧
      ∃ τ : ℝ, 0 < τ ∧ (5+32*A^2)*τ^2 ≤ ε^2/8 ∧ n*τ ≤ 1 := by
  let A := max (max 1 (8*C*(2+2*D)+41)) (16/ε)
  have ha : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have ha₁ : 8*C*(2+2*D)+41 ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have haa : 16 ≤ A*ε := (div_le_iff₀ he).mp (le_max_right _ _)
  have hap : 0 < A := zero_lt_one.trans_le ha
  have hb : 0 < ε^2/8 := by positivity
  let n := ⌈4*A^2/(ε^2/8)⌉₊
  refine ⟨A,ha,by linarith only [ha₁],?_,n,(div_le_iff₀ hb).mp (Nat.le_ceil _),?_,?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < A^2)]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) haa 2]
  · have hn : (n:ℝ) < 4*A^2/(ε^2/8)+1 := Nat.ceil_lt_add_one (by positivity)
    have h := (lt_div_iff₀ hb).mp (show (n:ℝ)-1 < 4*A^2/(ε^2/8) by linarith)
    nlinarith [pow_le_pow_left₀ he.le he₁ 2]
  · have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, (5+32*A^2)*t^2 < ε^2/8 := by
      have hc : Continuous (fun t : ℝ => (5+32*A^2)*t^2) := continuous_const.mul (continuous_id.pow 2)
      have ht := (hc.continuousAt (x := 0)).eventually (gt_mem_nhds (by simpa using hb : (5+32*A^2)*(0:ℝ)^2 < ε^2/8))
      exact ht.filter_mono nhdsWithin_le_nhds
    have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, (n:ℝ)*t < 1 := by
      have hc : Continuous (fun t : ℝ => (n:ℝ)*t) := continuous_const.mul continuous_id
      exact ((hc.continuousAt (x := 0)).eventually (gt_mem_nhds
        (by simp : (n:ℝ)*0 < 1))).filter_mono nhdsWithin_le_nhds
    obtain ⟨t,ht,h₃,h₄⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (h₁.and h₂)).exists
    exact ⟨t,ht,h₃.le,h₄.le⟩

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
