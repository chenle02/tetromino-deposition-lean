/-
Le Chen. The lost saving 4 R b(s) of each panel pays for the errors, which grow as the
square root of the number of panels. So the errors need no bound in units of b(r). Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Rest
public import TetrominoDeposition.Shells.Lines.Range

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ)
open Variables (Scales Shape)
open Interior (CostComparison exitError exit_error_pos)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- The scale of j+1 panels. -/
theorem scale_sqrt (hS : S.Physical v) {s : ℝ} (hs : S.t₀ ≤ s) (j : ℕ) :
    S.B (((j:ℝ)+1)*s) ≤ Real.sqrt ((j:ℝ)+1)*S.B s ∧
      S.W (((j:ℝ)+1)*s) ≤ ((j:ℝ)+1)*S.W s := by
  have hs₀ := hS.t₀_pos.trans_le hs
  have hj : (0:ℝ) ≤ j := j.cast_nonneg
  have hle : s ≤ ((j:ℝ)+1)*s := le_mul_of_one_le_left hs₀.le (by linarith)
  have hB := hS.pos s hs₀
  have h := (hS.ratios _ _ hs hle).2.2
  rw [mul_div_cancel_right₀ _ hs₀.ne',div_le_iff₀ hB] at h
  refine ⟨h,?_⟩
  have h₁ := pow_le_pow_left₀ (hS.pos _ (hs₀.trans_le hle)).le h 2
  rw [mul_pow,Real.sq_sqrt (by linarith)] at h₁
  exact h₁

/-- An old part over j+1 panels, between two used launches. A long one costs M by the lost
saving, a short one by a site at distance δ W_r from its end. -/
theorem old_dear_paid (hS : S.Physical v) (hF : F.Valid S v B₀) :
    ∀ᶠ s : ℝ in atTop, ∀ (ε C D u a y y' r R δ β θ κ M : ℝ) (k K j : ℕ) (X : AxisZ)
      (o : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      CostComparison S (v 0) F ε C k a (((j:ℝ)+1)*s) y u X →
      CostComparison S (v 0) F ε C k a (((j:ℝ)+1)*s) y' u X →
      o.Valid X none → a ≤ time o.first → time o.last ≤ a+((j:ℝ)+1)*s →
      |(o.start:ℝ)-y| ≤ D*S.W s → |(o.finish:ℝ)-y'| ≤ D*S.W s →
      0 < S.B r → exitError S D C u k+3 ≤ R → 0 < β → 0 ≤ δ → 7*R*S.B s ≤ κ*S.B r →
      ((j:ℝ) < θ*K → S.B (((j:ℝ)+1)*s) ≤ β*S.B r ∧
        ∃ c, o.On none c ∧ δ*S.W r ≤ |(o.site c:ℝ)-o.finish|) →
      (M+κ)*S.B r ≤ 3*R*(θ*K)*S.B s → M+κ ≤ δ/(2*F.C*β) →
        M*S.B r ≤ o.cost (v 0)+4*R*S.B s*((j:ℝ)-1) := by
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp ((gap_dear hS hF).and (part_floor hS hF))
  filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop S.t₀] with s hs hs₀
  intro ε C D u a y y' r R δ β θ κ M k K j X o hε hC hk hD hu cut h h' ho h₁ h₂ hst hf hBr hR hβ
    hδ hκ far long short
  have hs₁ := hS.t₀_pos.trans_le hs₀
  have hj : (0:ℝ) ≤ j := j.cast_nonneg
  have hle : s ≤ ((j:ℝ)+1)*s := le_mul_of_one_le_left hs₁.le (by linarith)
  obtain ⟨hG,hP⟩ := hT₀ _ (hs.trans hle)
  have hb := hS.pos s hs₁
  have hB := hS.pos _ (hs₁.trans_le hle)
  have hF₀ : 0 < F.C := zero_lt_one.trans_le hF.C_ge
  have hE : 0 < exitError S D C u k := exit_error_pos hS hD hu hC
  have hWm := mul_le_mul_of_nonneg_left (hS.W_mono hs₁ hle) hD.le
  have hst' := hst.trans hWm
  have hf' := hf.trans hWm
  have hq := (scale_sqrt hS hs₀ j).1
  have hx : 2*Real.sqrt ((j:ℝ)+1) ≤ j+2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (j:ℝ)+1 by linarith),sq_nonneg (Real.sqrt ((j:ℝ)+1)-1)]
  -- twice the error is at most R (j+2) b(s)
  have he : 2*((exitError S D C u k+3)*S.B (((j:ℝ)+1)*s)) ≤ R*((j:ℝ)+2)*S.B s := by
    have hR' : 0 ≤ R := by linarith
    have g₁ := mul_le_mul hR hq hB.le hR'
    have g₂ := mul_le_mul_of_nonneg_right hx (mul_nonneg hR' hb.le)
    linarith
  have hR₀ : 0 ≤ R*S.B s := mul_nonneg (by linarith) hb.le
  have hRj : 0 ≤ R*S.B s*j := mul_nonneg hR₀ hj
  rcases lt_or_ge (j:ℝ) (θ*K) with hlt | hge
  · obtain ⟨hβB,c,hc,hd⟩ := far hlt
    have g := hG ε C D u a y y' _ k X o c hε hC hk hD hu cut h h' ho h₁ h₂ hc hst' hf' hd
    have hW : S.W r = S.B r*S.B r := by simp [Scales.W,Variables.width,sq]
    have g₁ : δ/(2*F.C*β)*S.B r ≤ δ*S.W r/(2*F.C*S.B (((j:ℝ)+1)*s)) := by
      rw [hW,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hβB (show 0 ≤ δ*S.B r*(2*F.C) by positivity)
      linarith
    have g₂ := mul_le_mul_of_nonneg_right short hBr.le
    linarith
  · have g := hP ε C D u a y k X o hε hC hk hD hu h ho h₁ h₂ (min_le_iff.mpr (.inl hst'))
    have g₁ := mul_le_mul_of_nonneg_left hge (show 0 ≤ 3*(R*S.B s) by linarith)
    have g₂ : 0 ≤ (exitError S D C u k+3)*S.B (((j:ℝ)+1)*s) := by positivity
    linarith

/-- A cheap outside part over j+1 panels, with its last end in a box, stays near this end. -/
theorem outer_near (hS : S.Physical v) (hF : F.Valid S v B₀) :
    ∀ᶠ s : ℝ in atTop, ∀ (ε C D u a y r R β κ G : ℝ) (k j : ℕ) (X : AxisZ) (p : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      CostComparison S (v 0) F ε C k a (((j:ℝ)+1)*s) y u X → p.Valid X none →
      a ≤ time p.first → time p.last ≤ a+((j:ℝ)+1)*s →
      min |(p.start:ℝ)-y| |(p.finish:ℝ)-y| ≤ D*S.W s →
      0 < S.B r → 1 ≤ R → 0 ≤ G → exitError S D C u k+3 ≤ R →
      exitError S (wider S F D C u (G*S.B r/S.B (((j:ℝ)+1)*s)) k) C u k+3 ≤ R →
      S.B (((j:ℝ)+1)*s) ≤ β*S.B r → R*S.B s ≤ κ*S.B r →
      p.cost (v 0)+4*R*S.B s*j ≤ G*S.B r →
        ∀ c, p.On none c → |(p.site c:ℝ)-p.finish| ≤
          2*F.C*(G*β+2*(κ*(G+2*κ)))*S.W r := by
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp ((outer_range hS hF).and (part_floor hS hF))
  filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop S.t₀] with s hs hs₀
  intro ε C D u a y r R β κ G k j X p hε hC hk hD hu cut h hp h₁ h₂ hm hBr hR₁ hG hR hRw hβ hκ hc
    c hc'
  have hs₁ := hS.t₀_pos.trans_le hs₀
  have hj : (0:ℝ) ≤ j := j.cast_nonneg
  have hle : s ≤ ((j:ℝ)+1)*s := le_mul_of_one_le_left hs₁.le (by linarith)
  obtain ⟨hO,hP⟩ := hT₀ _ (hs.trans hle)
  have hb := hS.pos s hs₁
  have hB := hS.pos _ (hs₁.trans_le hle)
  have hF₀ : 0 < F.C := zero_lt_one.trans_le hF.C_ge
  have hm' := hm.trans (mul_le_mul_of_nonneg_left (hS.W_mono hs₁ hle) hD.le)
  obtain ⟨hq,hqW⟩ := scale_sqrt hS hs₀ j
  have hRb : 0 ≤ R*S.B s := by positivity
  have hRj : 0 ≤ R*S.B s*j := mul_nonneg hRb hj
  -- the number of panels
  have hfl := hP ε C D u a y k X p hε hC hk hD hu h hp h₁ h₂ hm'
  have hn : 3*(R*S.B s*j) ≤ G*S.B r+2*(R*S.B s) := by
    have h₃ : -(R*1*Real.sqrt ((j:ℝ)+2)*S.B s) ≤ p.cost (v 0) := by
      have h₄ : (exitError S D C u k+3)*S.B (((j:ℝ)+1)*s) ≤
          R*(Real.sqrt ((j:ℝ)+2)*S.B s) := by
        refine mul_le_mul hR (hq.trans ?_) hB.le (by linarith)
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hb.le
      linarith
    have h₅ := gap (R := R) (C := R) (L := 1) j hb.le (by linarith) zero_le_one (by linarith) h₃
    linarith
  have hcost : p.cost (v 0) ≤ G*S.B r/S.B (((j:ℝ)+1)*s)*S.B (((j:ℝ)+1)*s) := by
    rw [div_mul_cancel₀ _ hB.ne']
    linarith
  have hr := (hO ε C D u a y _ k X p hε hC hk hD hu cut h hp h₁ h₂ hm' hcost).2.2 c hc'
  refine hr.trans ?_
  set BT := S.B (((j:ℝ)+1)*s) with hBT
  set e := exitError S (wider S F D C u (G*S.B r/BT) k) C u k+3 with he
  have hW₁ : S.W (((j:ℝ)+1)*s) = BT*BT := by simp [Scales.W,Variables.width,sq,hBT]
  have hWs : S.W s = S.B s*S.B s := by simp [Scales.W,Variables.width,sq]
  have hWr : S.W r = S.B r*S.B r := by simp [Scales.W,Variables.width,sq]
  have hbκ : S.B s ≤ κ*S.B r := (le_mul_of_one_le_left hb.le hR₁).trans hκ
  have hκ₀ : 0 ≤ κ*S.B r := hb.le.trans hbκ
  have t₁ : G*S.B r/BT*(BT*BT) ≤ G*β*(S.B r*S.B r) := by
    have : G*S.B r/BT*(BT*BT) = G*S.B r*BT := by field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_left hβ (mul_nonneg hG hBr.le)
    linarith
  have t₂ : e*(BT*BT) ≤ κ*(G+2*κ)*(S.B r*S.B r) := by
    have hW₀ : 0 ≤ BT*BT := by positivity
    rw [hW₁,hWs] at hqW
    calc e*(BT*BT) ≤ R*(((j:ℝ)+1)*(S.B s*S.B s)) := mul_le_mul hRw hqW hW₀ (by linarith)
      _ = S.B s*(R*S.B s*j+R*S.B s) := by ring
      _ ≤ κ*S.B r*(G*S.B r+2*(κ*S.B r)) := by
          refine mul_le_mul hbκ ?_ (by linarith) hκ₀
          have := mul_nonneg hG hBr.le
          linarith
      _ = _ := by ring
  rw [hW₁,hWr]
  calc 2*F.C*(G*S.B r/BT+2*e)*(BT*BT)
      = 2*F.C*(G*S.B r/BT*(BT*BT)+2*(e*(BT*BT))) := by ring
    _ ≤ 2*F.C*(G*β*(S.B r*S.B r)+2*(κ*(G+2*κ)*(S.B r*S.B r))) := by gcongr
    _ = _ := by ring

end TetrominoDeposition.Shells.Lines
