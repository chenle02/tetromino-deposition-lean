/-
Le Chen. The outside parts. From the panel estimate over m+1 panels an outside part costs
at least -2 C L b after the adjustment, and a cheap one is short. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Ends
public import TetrominoDeposition.Shells.Lines.Panel

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ)
open Variables (Scales Shape)
open Interior (CostComparison exitError exit_error_pos)

/-- c is the cost of the part, m the number of omitted panels, σ = 4 R b the saving. -/
theorem outer_part {R C L b c G σ s d r θ : ℝ} {K : ℕ} (m : ℕ) (hb : 0 < b) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hR : 0 < R) (hCL : C*L ≤ R) (hσ : σ = 4*R*b) (hs : 0 ≤ s)
    (hKs : (K:ℝ)*s = d*r) (hc : -(C*L*Real.sqrt (m+2)*b) ≤ c)
    (hθ : (G+2*C*L*b)/(3*R*b)+1 ≤ θ*K) :
    -(2*C*L*b) ≤ c+σ*m ∧ (c+σ*m ≤ G → ((m:ℝ)+1)*s ≤ θ*d*r) := by
  subst hσ
  refine ⟨?_,fun hg => ?_⟩
  · have h := gap m hb.le hC hL hCL hc
    have h₁ : 0 ≤ 3*R*m*b := by positivity
    linarith
  · have h := few_panels m hb hC hL hR hCL hc hg
    calc ((m:ℝ)+1)*s ≤ θ*K*s := mul_le_mul_of_nonneg_right (by linarith) hs
      _ = θ*d*r := by rw [mul_assoc,hKs]; ring

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- Every part with an end in a box costs at least -E b(T). -/
theorem part_floor (hS : S.Physical v) (hF : F.Valid S v B₀) :
    ∀ᶠ T : ℝ in atTop, ∀ (ε C D u a y : ℝ) (k : ℕ) (X : AxisZ) (p : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u →
      CostComparison S (v 0) F ε C k a T y u X → p.Valid X none →
      a ≤ time p.first → time p.last ≤ a+T →
      min |(p.start:ℝ)-y| |(p.finish:ℝ)-y| ≤ D*S.W T →
        -((exitError S D C u k+3)*S.B T) ≤ p.cost (v 0) := by
  filter_upwards [panel_cost hS hF,eventually_ge_atTop S.t₀] with T hT hT₀
  intro ε C D u a y k X p hε hC hk hD hu hc hp h₁ h₂ hm
  have hB : 0 < S.B T := hS.pos T (zero_lt_one.trans_le (hS.t₀_ge.trans hT₀))
  have hK : 0 < F.C := zero_lt_one.trans_le hF.C_ge
  have h := hT ε C D u a y k X p hε hC hk hD hu hc hp h₁ h₂ hm
  have h₀ : 0 ≤ |(p.finish:ℝ)-p.start|/(2*F.C*S.B T) := by positivity
  linarith

end TetrominoDeposition.Shells.Lines
