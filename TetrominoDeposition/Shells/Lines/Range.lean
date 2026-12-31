/-
Le Chen. The range of a cheap part of the old clocks. For a part with only one end in a
box the other end is bounded first, and the box is enlarged. Only the error in the comparison
of the costs depends on the size of the box. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Gaps

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ)
open Variables (Scales Shape)
open Interior (CostComparison exitError exit_error_pos)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- A cheap part with both ends in boxes stays near its end. -/
theorem gap_range (hS : S.Physical v) (hF : F.Valid S v B₀) :
    ∀ᶠ T : ℝ in atTop, ∀ (ε C D u a y y' E : ℝ) (k : ℕ) (X : AxisZ) (p : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      CostComparison S (v 0) F ε C k a T y u X → CostComparison S (v 0) F ε C k a T y' u X →
      p.Valid X none → a ≤ time p.first → time p.last ≤ a+T →
      |(p.start:ℝ)-y| ≤ D*S.W T → |(p.finish:ℝ)-y'| ≤ D*S.W T → p.cost (v 0) ≤ E*S.B T →
        ∀ c, p.On none c → |(p.site c:ℝ)-p.finish| ≤
          2*F.C*(E+2*(exitError S D C u k+3))*S.W T := by
  filter_upwards [gap_dear hS hF,eventually_ge_atTop S.t₀] with T hT hT₀
  intro ε C D u a y y' E k X p hε hC hk hD hu cut h h' hp h₁ h₂ hs hf hE c hc
  have hB : 0 < S.B T := hS.pos T (zero_lt_one.trans_le (hS.t₀_ge.trans hT₀))
  have hK : 0 < F.C := zero_lt_one.trans_le hF.C_ge
  have hW : S.W T = S.B T*S.B T := by simp [Scales.W,Variables.width,sq]
  have g := hT ε C D u a y y' _ k X p c hε hC hk hD hu cut h h' hp h₁ h₂ hc hs hf le_rfl
  have hq : |(p.site c:ℝ)-p.finish|/(2*F.C*S.B T) ≤
      (E+2*(exitError S D C u k+3))*S.B T := by linarith
  rw [div_le_iff₀ (by positivity)] at hq
  rw [hW]
  linarith

/-- The size of the enlarged box for a cost of at most E b(T). -/
def wider (S : Scales) (F : Shape) (D C u E : ℝ) (k : ℕ) : ℝ :=
  D+2*F.C*(|E|+exitError S D C u k+3)

theorem wider_ge (hS : S.Physical v) (hF : F.Valid S v B₀) {D C u : ℝ} (E : ℝ) (k : ℕ)
    (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) : D ≤ wider S F D C u E k := by
  have h₁ : 0 < exitError S D C u k := exit_error_pos hS hD hu hC
  have hK : 0 < F.C := zero_lt_one.trans_le hF.C_ge
  have : 0 ≤ 2*F.C*(|E|+exitError S D C u k+3) := by positivity
  unfold wider
  linarith

/-- A cheap part with one end in a box about y stays near y, in the enlarged box, and near
each of its ends. -/
theorem outer_range (hS : S.Physical v) (hF : F.Valid S v B₀) :
    ∀ᶠ T : ℝ in atTop, ∀ (ε C D u a y E : ℝ) (k : ℕ) (X : AxisZ) (p : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      CostComparison S (v 0) F ε C k a T y u X →
      p.Valid X none → a ≤ time p.first → time p.last ≤ a+T →
      min |(p.start:ℝ)-y| |(p.finish:ℝ)-y| ≤ D*S.W T → p.cost (v 0) ≤ E*S.B T →
        |(p.start:ℝ)-y| ≤ wider S F D C u E k*S.W T ∧
        |(p.finish:ℝ)-y| ≤ wider S F D C u E k*S.W T ∧
        ∀ c, p.On none c → |(p.site c:ℝ)-p.finish| ≤
          2*F.C*(E+2*(exitError S (wider S F D C u E k) C u k+3))*S.W T := by
  filter_upwards [gap_range hS hF,panel_cost hS hF,eventually_ge_atTop S.t₀] with T hT hP hT₀
  intro ε C D u a y E k X p hε hC hk hD hu cut h hp h₁ h₂ hm hE
  have hB : 0 < S.B T := hS.pos T (zero_lt_one.trans_le (hS.t₀_ge.trans hT₀))
  have hK : 0 < F.C := zero_lt_one.trans_le hF.C_ge
  have hW : S.W T = S.B T*S.B T := by simp [Scales.W,Variables.width,sq]
  have g := hP ε C D u a y k X p hε hC hk hD hu h hp h₁ h₂ hm
  have hle := mul_le_mul_of_nonneg_right (le_abs_self E) hB.le
  have hq : |(p.finish:ℝ)-p.start|/(2*F.C*S.B T) ≤
      (|E|+exitError S D C u k+3)*S.B T := by linarith
  rw [div_le_iff₀ (by positivity)] at hq
  have hd : |(p.finish:ℝ)-p.start| ≤ 2*F.C*(|E|+exitError S D C u k+3)*S.W T := by
    rw [hW]; linarith
  have hDw : D*S.W T+2*F.C*(|E|+exitError S D C u k+3)*S.W T =
      wider S F D C u E k*S.W T := by unfold wider; ring
  have hD' := wider_ge hS hF E k hD hu hC
  have hWp : 0 < S.W T := by rw [hW]; positivity
  have hDW := mul_le_mul_of_nonneg_right hD' hWp.le
  have t₁ := abs_sub_le (p.start:ℝ) p.finish y
  have t₂ := abs_sub_le (p.finish:ℝ) p.start y
  rw [abs_sub_comm (p.start:ℝ) p.finish] at t₁
  have hboth : |(p.start:ℝ)-y| ≤ wider S F D C u E k*S.W T ∧
      |(p.finish:ℝ)-y| ≤ wider S F D C u E k*S.W T := by
    rcases min_le_iff.mp hm with hm | hm
    · exact ⟨hm.trans hDW,by linarith⟩
    · exact ⟨by linarith,hm.trans hDW⟩
  exact ⟨hboth.1,hboth.2,hT ε C _ u a y y E k X p hε hC hk (hD.trans_le hD') hu cut h h hp
    h₁ h₂ hboth.1 hboth.2 hE⟩

end TetrominoDeposition.Shells.Lines
