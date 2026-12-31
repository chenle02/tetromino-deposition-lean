/-
Le Chen. Costs and connections in a panel. Book, Chapter 16 (E:tt-panel-cost and the
connections).
-/
module

public import TetrominoDeposition.Shells.Interior.ExitAllowance
public import TetrominoDeposition.Shells.Interior.ExitReady
public import TetrominoDeposition.Shells.Variables.PathCost
public import TetrominoDeposition.Shells.Variables.Instant
public import TetrominoDeposition.Shells.Selected.RallyScales
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ)
open Variables (Scales Shape)
open Interior (CostComparison exitError exit_error_pos exit_allowance)

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ : ℝ}

/-- For every shorter duration the shape is at least linear, up to one unit b(t). -/
theorem shape_linear (hS : S.Physical v) (hF : F.Valid S v B₀) :
    ∀ᶠ t : ℝ in atTop, ∀ h z : ℝ, 0 ≤ h → h ≤ t →
      (|z|/S.B t-S.B t)/F.C ≤ F.Φ h z := by
  filter_upwards [hF.linear,eventually_gt_atTop 0] with t ht ht₀ h z hh hht
  have hB := hS.pos t ht₀
  have hC : 0 < F.C := zero_lt_one.trans_le hF.C_ge
  have hW : S.W t = S.B t*S.B t := by simp [Scales.W,Variables.width,sq]
  rcases le_total (S.W t) |z| with hz | hz
  · refine le_trans ?_ ((ht z hz).trans (hF.decreasing h t z hh hht))
    apply div_le_div_of_nonneg_right _ hC.le
    have : S.B t*(|z|/S.W t) = |z|/S.B t := by rw [hW]; field_simp
    rw [this]
    linarith only [hB]
  · refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ hC.le) (hF.nonneg h z hh)
    rw [sub_nonpos,div_le_iff₀ hB,← hW]
    exact hz

/-- E:tt-panel-cost from the lower half of the cost comparison, when its error for the
duration of the path is at most L b(t). -/
theorem panel_lower (hS : S.Physical v) (hF : F.Valid S v B₀) :
    ∀ᶠ t : ℝ in atTop, ∀ (ε e L h z w : ℝ), 0 ≤ ε → ε ≤ 1/2 → 0 ≤ h → h ≤ t →
      e ≤ L*S.B t → (1-ε)*F.Φ h z-e ≤ w →
        |z|/(2*F.C*S.B t)-(L+1)*S.B t ≤ w := by
  filter_upwards [shape_linear hS hF,eventually_gt_atTop 0] with t ht ht₀ ε e L h z w h₀ h₁ hh hht he hw
  have hB := hS.pos t ht₀
  have hC := hF.C_ge
  have hC₀ : 0 < F.C := zero_lt_one.trans_le hC
  have hl := ht h z hh hht
  have hn := hF.nonneg h z hh
  have h₂ : F.Φ h z/2 ≤ (1-ε)*F.Φ h z := by nlinarith only [hn,h₁]
  have h₃ : |z|/(2*F.C*S.B t) = |z|/S.B t/F.C/2 := by field_simp
  have h₄ : S.B t/F.C ≤ S.B t := div_le_self hB.le hC
  rw [sub_div] at hl
  rw [h₃]
  linarith only [hl,h₂,h₄,he,hw,hB]

/-- E:tt-panel-cost for every segment in the slab with one end within D W_T of the
centre, on the event of P:tt-cost there. -/
theorem panel_cost (hS : S.Physical v) (hF : F.Valid S v B₀) :
    ∀ᶠ T : ℝ in atTop, ∀ (ε C D u a y : ℝ) (k : ℕ) (X : AxisZ) (p : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u →
      CostComparison S (v 0) F ε C k a T y u X → p.Valid X none →
      a ≤ time p.first → time p.last ≤ a+T →
      min |(p.start:ℝ)-y| |(p.finish:ℝ)-y| ≤ D*S.W T →
        |(p.finish:ℝ)-p.start|/(2*F.C*S.B T)-(exitError S D C u k+3)*S.B T ≤ p.cost (v 0) := by
  have hg := Selected.Rally.grows hS
  filter_upwards [panel_lower hS hF,eventually_ge_atTop S.t₀,hg]
    with T hT hT₀ hB ε C D u a y k X p hε hC hk hD hu hc hp ha hb hm
  have hB₀ : 0 < S.B T := zero_lt_one.trans_le hB
  have hE : 0 < exitError S D C u k := exit_error_pos hS hD hu hC
  have hle : time p.first ≤ time p.last := Prod.Lex.monotone_fst _ _ hp.2.2.1
  rcases hle.eq_or_lt with he | he
  · obtain ⟨h₁,h₂⟩ := Variables.instant hp he (v 0)
    have hF₁ := hF.C_ge
    have hd : (1:ℝ) ≤ F.C*S.B T := one_le_mul_of_one_le_of_one_le hF₁ hB
    have hq : |(p.finish:ℝ)-p.start|/(2*F.C*S.B T) ≤ 1 := by
      rw [div_le_one (by linarith only [hd])]
      linarith only [h₁,hd]
    have h₃ := (abs_le.mp h₂).1
    have h₄ := mul_pos hE hB₀
    linarith only [hq,h₃,h₄,hB]
  · have hl := (hc p.first p.last hp.1 hp.2.1 ha hb he p.start p.finish).1 p
      ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
    have hd : time p.last-time p.first ≤ T := by linarith only [ha,hb]
    have ha' := exit_allowance (h := time p.last-time p.first) hS hD hu hC hk hT₀ hd hm
    have h := hT ε _ (exitError S D C u k) (time p.last-time p.first)
      ((p.finish:ℝ)-p.start) (p.cost (v 0)) hε.1.le (by linarith only [hε.2])
      (sub_nonneg.2 hle) hd ha' hl
    linarith only [h,hB₀]

/-- Cheap connections in a panel, for ends within D W_s of the centre. -/
theorem connect (hS : S.Physical v) (hF : F.Valid S v B₀) {D C u ε : ℝ} {k : ℕ}
    (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k) (hε : ε ∈ Ioo (0:ℝ) (1/4)) :
    ∀ᶠ s : ℝ in atTop, ∀ (a y : ℝ) (X : AxisZ),
      CostComparison S (v 0) F ε C k a s y u X →
      ∀ c e : Layer, IsLayer none c → IsLayer none e → a ≤ time c → time e ≤ a+s →
        s/8 ≤ time e-time c → ∀ i j : ℤ, |(i:ℝ)-y| ≤ D*S.W s → |(j:ℝ)-y| ≤ D*S.W s →
          ∃ p, Endpoints X none c e i j p ∧
            p.cost (v 0) ≤ (2*F.C*(1+16*D)^F.m+exitError S D C u k)*S.B s := by
  have hh := Interior.exit_div (n := 8) (by norm_num)
  filter_upwards [eventually_ge_atTop S.t₀,
    Interior.exit_cone hS hD hF.q_pos (n := 8) (by norm_num),
    hh.eventually hF.polynomial,hh.eventually (eventually_ge_atTop S.t₀),
    hh.eventually (eventually_ge_atTop (C*(u+Real.log (2+8)+Real.log (2+D))^k))]
    with s hs hq hp hs' hl a y X hc c e hc' he' ha hb hd i j hi hj
  push_cast at hq hp hs' hl
  have hs₀ : 0 < s := zero_lt_one.trans_le (hS.t₀_ge.trans hs)
  have h₈ : 0 < s/8 := by positivity
  have hB := hS.pos s hs₀
  have hB' := hS.pos _ h₈
  have hW : 0 < S.W s := pow_pos hB 2
  have hW' : 0 < S.W (s/8) := pow_pos hB' 2
  have hC₀ := zero_lt_one.trans_le hC
  have hlt : time c < time e := by linarith only [hd,h₈]
  have hz : |(j:ℝ)-i| ≤ 2*D*S.W s := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hi
    obtain ⟨h₃,h₄⟩ := abs_le.mp hj
    exact abs_le.mpr (by constructor <;> linarith only [h₁,h₂,h₃,h₄])
  have hle : s/8 ≤ s := by linarith only [hs₀]
  have hBB : S.B (s/8) ≤ S.B s := hS.mono h₈ hs₀ hle
  have hr : S.W s ≤ 8*S.W (s/8) := by
    have h := (hS.ratios _ _ hs' hle).2.2
    rw [show s/(s/8) = 8 by field_simp,div_le_iff₀ hB'] at h
    have h' := pow_le_pow_left₀ hB.le h 2
    rw [mul_pow,Real.sq_sqrt (by norm_num)] at h'
    exact h'
  have hA : C*(Interior.allowance S s y u (time e-time c) i j)^k ≤ time e-time c := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ k) hC₀.le) (hl.trans hd)
    all_goals unfold Interior.allowance Scales.errW
    all_goals rw [max_eq_right hs]
    · have h₁ : 0 ≤ min |(i:ℝ)-y| |(j:ℝ)-y|/S.W s :=
        div_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) hW.le
      have h₂ : 0 ≤ s/max 1 (time e-time c) := by positivity
      have h₃ := Real.log_nonneg (show 1 ≤ 2+s/max 1 (time e-time c) by linarith only [h₂])
      have h₄ := Real.log_nonneg
        (show 1 ≤ 2+min |(i:ℝ)-y| |(j:ℝ)-y|/S.W s by linarith only [h₁])
      linarith only [h₃,h₄,hu]
    · have h₁ : s/max 1 (time e-time c) ≤ 8 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hd,le_max_right 1 (time e-time c)]
      have h₂ : min |(i:ℝ)-y| |(j:ℝ)-y|/S.W s ≤ D :=
        (div_le_iff₀ hW).2 ((min_le_left _ _).trans hi)
      have h₃ : 0 ≤ s/max 1 (time e-time c) := by positivity
      have h₄ : 0 ≤ min |(i:ℝ)-y| |(j:ℝ)-y|/S.W s :=
        div_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) hW.le
      have h₅ := Real.log_le_log (by linarith only [h₃])
        (show 2+s/max 1 (time e-time c) ≤ 2+8 by linarith only [h₁])
      have h₆ := Real.log_le_log (by linarith only [h₄])
        (show 2+min |(i:ℝ)-y| |(j:ℝ)-y|/S.W s ≤ 2+D by linarith only [h₂])
      linarith only [h₅,h₆]
  obtain ⟨p,hp',hv⟩ := (hc c e hc' he' ha hb hlt i j).2
    (hz.trans (hq.trans (mul_le_mul_of_nonneg_left hd hF.q_pos.le))) hA
  refine ⟨p,hp',hv.trans ?_⟩
  have h₁ := exit_allowance (h := time e-time c) hS hD hu hC hk hs
    (by linarith only [ha,hb]) ((min_le_left _ _).trans hi : min |(i:ℝ)-y| |(j:ℝ)-y| ≤ D*S.W s)
  have hΦ : F.Φ (time e-time c) ((j:ℝ)-i) ≤ F.C*S.B s*(1+16*D)^F.m := by
    refine (hF.decreasing _ _ _ h₈.le hd).trans ((hp _ (hz.trans hq)).trans ?_)
    have hFC := zero_le_one.trans hF.C_ge
    refine mul_le_mul (mul_le_mul_of_nonneg_left hBB hFC)
      (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) (by positivity)
    have : |(j:ℝ)-i|/S.W (s/8) ≤ 16*D := by
      rw [div_le_iff₀ hW']
      nlinarith only [hz,mul_le_mul_of_nonneg_left hr hD.le]
    linarith only [this]
  have hn := hF.nonneg (time e-time c) ((j:ℝ)-i) (sub_pos.2 hlt).le
  have h₂ : (1+ε)*F.Φ (time e-time c) ((j:ℝ)-i) ≤ 2*F.Φ (time e-time c) ((j:ℝ)-i) :=
    mul_le_mul_of_nonneg_right (by linarith only [hε.2]) hn
  linarith only [h₁,h₂,hΦ]

/-- A cheap segment with both ends near the centre stays near it. -/
theorem cheap_range (hS : S.Physical v) (hF : F.Valid S v B₀) :
    ∀ᶠ T : ℝ in atTop, ∀ (ε C D u a y E : ℝ) (k : ℕ) (X : AxisZ) (p : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      CostComparison S (v 0) F ε C k a T y u X → p.Valid X none →
      a ≤ time p.first → time p.last ≤ a+T →
      |(p.start:ℝ)-y| ≤ D*S.W T → |(p.finish:ℝ)-y| ≤ D*S.W T → p.cost (v 0) ≤ E*S.B T →
        ∀ c, p.On none c → |(p.site c:ℝ)-p.start| ≤
          2*F.C*(E+2*(exitError S D C u k+3))*S.W T := by
  filter_upwards [panel_cost hS hF,eventually_ge_atTop S.t₀]
    with T hT hT₀ ε C D u a y E k X p hε hC hk hD hu hX hc hp ha hb hs hf he c hc'
  have hB := hS.pos T (zero_lt_one.trans_le (hS.t₀_ge.trans hT₀))
  have hF₀ := zero_lt_one.trans_le hF.C_ge
  have hW : S.W T = S.B T*S.B T := by simp [Scales.W,Variables.width,sq]
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄,h₅⟩ := Variables.cut_endpoints hX hp
    (⟨hp.1,le_rfl,hp.2.2.1⟩ : p.On none p.first) hc' hc'.2.1
  obtain ⟨⟨g₁,g₂,g₃⟩,g₄,g₅⟩ := Variables.cut_endpoints hX hp hc'
    (⟨hp.2.1,hp.2.2.1,le_rfl⟩ : p.On none p.last) hc'.2.2
  have hsplit := Variables.cost_split hX hp hc' (v 0)
  have ht₁ : time p.first ≤ time c := Prod.Lex.monotone_fst _ _ hc'.2.1
  have ht₂ : time c ≤ time p.last := Prod.Lex.monotone_fst _ _ hc'.2.2
  have hst : p.site p.first = p.start := (Variables.at_first hp)
  rw [hst] at h₄
  have a₁ := hT ε C D u a y k X _ hε hC hk hD hu hc h₁ (by rw [h₂]; exact ha)
    (by rw [h₃]; exact ht₂.trans hb) (by rw [h₄]; exact (min_le_left _ _).trans hs)
  have a₂ := hT ε C D u a y k X _ hε hC hk hD hu hc g₁ (by rw [g₂]; exact ha.trans ht₁)
    (by rw [g₃]; exact hb) (by rw [g₅]; exact (min_le_right _ _).trans hf)
  rw [h₄,h₅] at a₁
  have hn : 0 ≤ |((p.restrict c p.last).finish:ℝ)-(p.restrict c p.last).start|/(2*F.C*S.B T) := by
    positivity
  have hm : |(p.site c:ℝ)-p.start|/(2*F.C*S.B T) ≤
      (E+2*(exitError S D C u k+3))*S.B T := by linarith only [a₁,a₂,hn,hsplit,he]
  rw [div_le_iff₀ (by positivity)] at hm
  rw [hW]
  linarith only [hm]

end TetrominoDeposition.Shells.Lines
