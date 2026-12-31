/-
Le Chen. The cost and the range of the pieces of a panel step are at most powers of
log(2K) when the parameter of the old estimates is. The boxes then fit into the tubes. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Finish
public import TetrominoDeposition.Shells.Lines.Fit
public import TetrominoDeposition.Shells.Lines.Logs

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Lines

open Variables (Scales Shape)
open Interior (exitError)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {d D C : ℝ} {u : ℕ → ℝ}

/-- Both constants of a step, for a parameter u that grows with K. -/
theorem step_log (hS : S.Physical v) (hF : 0 ≤ F.C) (hD : 0 ≤ D) (k : ℕ) (w : ℝ)
    (hu : ∀ K, 0 ≤ u K) (hu' : LogBound u) :
    LogBound (fun K => stepCost S F D C (u K) w k) ∧
      LogBound fun K => stepRange S F D C (u K) k := by
  have hc := LogBound.const
  have hE : LogBound fun K => exitError S D C (u K) k :=
    error_log hS k (fun _ => hD) hu hu' (hc _)
  have hA : LogBound fun K => linkCost S F D C (u K) k := (hc _).add hE
  constructor
  · have h := ((hc |w|).add (hA.add hA)).add (hc 1)
    refine h.mono fun K _ => ?_
    unfold stepCost
    linarith
  · have h₁ : LogBound fun K => linkCost S F D C (u K) k+2*(exitError S D C (u K) k+3) := by
      refine ((hA.add (hE.add hE)).add (hc 6)).mono fun K _ => ?_
      linarith
    obtain ⟨m,c,hc₀,h⟩ := h₁
    refine ⟨m,2*F.C*c,by positivity,fun K hK => ?_⟩
    have := mul_le_mul_of_nonneg_left (h K hK) (show 0 ≤ 2*F.C by positivity)
    unfold stepRange
    linarith

/-- A power of log(2K) times W_s is a small part of W_r. -/
theorem LogBound.width {f : ℕ → ℝ} (h : LogBound f) (h₀ : ∀ K, 0 ≤ f K) (hS : S.Physical v)
    (hd : 0 < d) (hd' : d ≤ 1) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ K : ℕ in atTop, 0 < K ∧ ∀ r : ℝ, S.t₀ ≤ d*r/K → f K*S.W (d*r/K) ≤ κ*S.W r := by
  have hκ' : 0 < min κ 1 := lt_min hκ one_pos
  filter_upwards [(h.add (LogBound.const 1)).small hS hd hd' hκ'] with K hK
  refine ⟨hK.1,fun r hr => ?_⟩
  have hs := hS.t₀_pos.trans_le hr
  have hBs := (hS.pos _ hs).le
  have h₁ := hK.2 r hr
  have hBr : 0 ≤ S.B r := by
    have h₂ : 0 ≤ min κ 1*S.B r := le_trans (mul_nonneg (by linarith [h₀ K]) hBs) h₁
    exact (mul_nonneg_iff_of_pos_left hκ').mp h₂
  have h₂ := mul_self_le_mul_self (mul_nonneg (by linarith [h₀ K]) hBs) h₁
  have hw (x : ℝ) : S.W x = S.B x*S.B x := by simp [Scales.W,Variables.width,sq]
  rw [hw,hw]
  have h₃ : f K ≤ (f K+1)*(f K+1) := by nlinarith [h₀ K]
  have h₄ : min κ 1*min κ 1 ≤ κ :=
    (mul_le_of_le_one_right hκ'.le (min_le_right _ _)).trans (min_le_left _ _)
  have h₅ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg hBs hBs)
  have h₆ := mul_le_mul_of_nonneg_right h₄ (mul_nonneg hBr hBr)
  linarith

end TetrominoDeposition.Shells.Lines
