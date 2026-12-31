/-
Le Chen. A part of a path of the old clocks that travels a distance Δ from the box at its
end is dear. It is split at the far point, so that each piece has one end in a box. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Panel
public import TetrominoDeposition.Shells.Diameter.SpliceCut

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ)
open Variables (Scales Shape)
open Interior (CostComparison exitError)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- A path with both ends in boxes, about y and y', and a site at distance Δ from its
end, costs at least Δ/(2 C b(T)) up to the errors of the two pieces. -/
theorem gap_dear (hS : S.Physical v) (hF : F.Valid S v B₀) :
    ∀ᶠ T : ℝ in atTop, ∀ (ε C D u a y y' Δ : ℝ) (k : ℕ) (X : AxisZ) (p : History) (c : Layer),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      CostComparison S (v 0) F ε C k a T y u X → CostComparison S (v 0) F ε C k a T y' u X →
      p.Valid X none → a ≤ time p.first → time p.last ≤ a+T → p.On none c →
      |(p.start:ℝ)-y| ≤ D*S.W T → |(p.finish:ℝ)-y'| ≤ D*S.W T →
      Δ ≤ |(p.site c:ℝ)-p.finish| →
        Δ/(2*F.C*S.B T)-2*((exitError S D C u k+3)*S.B T) ≤ p.cost (v 0) := by
  filter_upwards [panel_cost hS hF,eventually_ge_atTop S.t₀] with T hT hT₀
  intro ε C D u a y y' Δ k X p c hε hC hk hD hu cut h h' hp h₁ h₂ hc hs hf hΔ
  have hB : 0 < S.B T := hS.pos T (zero_lt_one.trans_le (hS.t₀_ge.trans hT₀))
  have hK : 0 < F.C := zero_lt_one.trans_le hF.C_ge
  have wa : p.Within p.first c := ⟨le_rfl,hc.2.1,hc.2.2⟩
  have wb : p.Within c p.last := ⟨hc.2.1,hc.2.2,le_rfl⟩
  obtain ⟨ha,ha₁,ha₂⟩ := Diameter.splice_restrict cut hp hp.1 hc.1 wa
  obtain ⟨hb,hb₁,hb₂⟩ := Diameter.splice_restrict cut hp hc.1 hp.2.1 wb
  have hcost : p.cost (v 0) =
      (p.restrict p.first c).cost (v 0)+(p.restrict c p.last).cost (v 0) := by
    have hr := Diameter.splice_reward_cut cut hp hc
    rw [History.cost,History.cost,History.cost,hr,Int.cast_add]
    simp only [History.duration,History.restrict]
    ring
  have t₁ : time p.first ≤ time c := Prod.Lex.monotone_fst _ _ hc.2.1
  have t₂ : time c ≤ time p.last := Prod.Lex.monotone_fst _ _ hc.2.2
  have g₁ := hT ε C D u a y k X _ hε hC hk hD hu h ha.1
    (by rw [ha.2.1]; exact h₁) (by rw [ha.2.2]; exact t₂.trans h₂)
    ((min_le_left _ _).trans (by rw [ha₁,← Diameter.splice_start cut hp]; exact hs))
  have g₂ := hT ε C D u a y' k X _ hε hC hk hD hu h' hb.1
    (by rw [hb.2.1]; exact h₁.trans t₁) (by rw [hb.2.2]; exact h₂)
    ((min_le_right _ _).trans (by rw [hb₂]; exact hf))
  have hq : 0 ≤ |((p.restrict p.first c).finish:ℝ)-(p.restrict p.first c).start|/
      (2*F.C*S.B T) := by positivity
  have hd : Δ/(2*F.C*S.B T) ≤ |((p.restrict c p.last).finish:ℝ)-(p.restrict c p.last).start|/
      (2*F.C*S.B T) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [hb₁,hb₂,abs_sub_comm]
    exact hΔ
  rw [hcost]
  linarith

end TetrominoDeposition.Shells.Lines
