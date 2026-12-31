/-
Le Chen. The cost of an old part between two used launches, on the event of the cost
estimates. It is the hypothesis dear of the one-line theorem. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Away
public import TetrominoDeposition.Shells.Lines.Outer
public import TetrominoDeposition.Shells.Lines.Gaps

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ)
open Variables (Scales Shape)
open Interior (CostComparison exitError exit_error_pos)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- An old part o in a slab of length T, with ends in boxes about y and y'. It spans m+1
panels. If m is small, it has a site at distance δ W_r from its end, and b(T) is at most
β b(r). Then it costs at least M b(r) after the adjustment. -/
theorem old_dear (hS : S.Physical v) (hF : F.Valid S v B₀) :
    ∀ᶠ T : ℝ in atTop, ∀ (ε C D u a y y' σ s₀ r δ β θ κ M m : ℝ) (k K : ℕ) (X : AxisZ)
      (o : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      CostComparison S (v 0) F ε C k a T y u X → CostComparison S (v 0) F ε C k a T y' u X →
      o.Valid X none → a ≤ time o.first → time o.last ≤ a+T →
      |(o.start:ℝ)-y| ≤ D*S.W T → |(o.finish:ℝ)-y'| ≤ D*S.W T →
      0 < K → 0 < S.B r → σ*K = s₀*S.B r → 0 ≤ s₀ → 0 ≤ m → 0 < β → 0 ≤ δ →
      2*((exitError S D C u k+3)*S.B T) ≤ κ*S.B r →
      (m < θ*K → S.B T ≤ β*S.B r ∧
        ∃ c, o.On none c ∧ δ*S.W r ≤ |(o.site c:ℝ)-o.finish|) →
      M+κ+s₀/K ≤ s₀*θ → M+κ+s₀/K ≤ δ/(2*F.C*β) →
        M*S.B r ≤ o.cost (v 0)+σ*(m-1) := by
  filter_upwards [gap_dear hS hF,part_floor hS hF,eventually_ge_atTop S.t₀] with T hG hP hT₀
  intro ε C D u a y y' σ s₀ r δ β θ κ M m k K X o hε hC hk hD hu cut h h' ho h₁ h₂ hs hf hK hr
    hσ hs₀ hm hβ hδ hκ far long short
  have hB : 0 < S.B T := hS.pos T (zero_lt_one.trans_le (hS.t₀_ge.trans hT₀))
  have hF₀ : 0 < F.C := zero_lt_one.trans_le hF.C_ge
  have hE : 0 < exitError S D C u k := exit_error_pos hS hD hu hC
  have hEB : 0 ≤ (exitError S D C u k+3)*S.B T := by positivity
  have hW : S.W r = S.B r*S.B r := by simp [Scales.W,Variables.width,sq]
  have hlow := hP ε C D u a y k X o hε hC hk hD hu h ho h₁ h₂ (min_le_iff.mpr (.inl hs))
  classical
  -- the distance used where the part is short
  let Δ : ℝ := if m < θ*K then δ*S.W r else 0
  refine dear_part (Δ := Δ) (Nat.cast_pos.mpr hK) hr hB hF₀ hσ hs₀ hm (by linarith)
    (fun hlt => ?_) long hβ short hδ
  obtain ⟨hβB,c,hc,hd⟩ := far hlt
  have he : Δ = δ*S.W r := ite_eq_left hlt
  refine ⟨by rw [he,hW],hβB,?_⟩
  have := hG ε C D u a y y' Δ k X o c hε hC hk hD hu cut h h' ho h₁ h₂ hc hs hf (he ▸ hd)
  linarith

end TetrominoDeposition.Shells.Lines
