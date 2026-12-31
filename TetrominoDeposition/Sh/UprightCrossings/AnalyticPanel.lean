/-
Le Chen. T:sh-order, I13e–g. D1, lower and upper estimates on a slab, adapted from
Lines.Panel. Book, Chapter 20. Adapts Sh.AnchorCrossings.AnalyticPanel.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.AnalyticBase
public import TetrominoDeposition.Sh.UprightCrossings.Pay
public import TetrominoDeposition.Shells.Interior.ExitScale
public import TetrominoDeposition.Shells.Variables.Instant
public import TetrominoDeposition.Shells.Selected.RallyScales

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter

namespace TetrominoDeposition.Sh.Upright.Crossing.Analytic

open Shells
open Cell (AxisZ)
open Variables (Scales)
open Interior (exitError exit_allowance)

variable {S : Scales} {g : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {q C : ℝ} {k : ℕ}
  (A : Analytic S g Φ q C k) {D Dbox u : ℝ}

/-- Use the lower bound at the full duration and decrease in time. -/
theorem shape_linear : ∀ᶠ t : ℝ in atTop, ∀ h z : ℝ, 0 < h → h ≤ t →
    (|z|/S.B t-S.B t)/A.F ≤ Φ h z := by
  filter_upwards [A.bounds,eventually_gt_atTop 0] with t ht ht₀ h z hh hht
  have hB := A.phys.pos t ht₀
  have hC : 0 < A.F := zero_lt_one.trans_le A.hF
  have hW : S.W t = S.B t*S.B t := by simp [Scales.W,Variables.width,sq]
  rcases le_total (S.W t) |z| with hz | hz
  · refine le_trans ?_ (((ht z).1 hz).trans (A.decreasing h t z hh hht))
    apply div_le_div_of_nonneg_right _ hC.le
    have : S.B t*(|z|/S.W t) = |z|/S.B t := by rw [hW]; field_simp
    rw [this]
    linarith only [hB]
  · refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ hC.le) (A.nonneg h z hh)
    rw [sub_nonpos,div_le_iff₀ hB,← hW]
    exact hz

/-- The instantaneous case uses the number of decisions directly. -/
theorem panel_cost : ∀ᶠ T : ℝ in atTop, A.Lower T := by
  filter_upwards [A.shape_linear,eventually_ge_atTop S.t₀,Selected.Rally.grows A.phys]
    with T hT hT₀ hB
  intro D u a y X p hD hu hc hp ha hb hm
  have hB₀ : 0 < S.B T := zero_lt_one.trans_le hB
  have hF : 0 < A.F := zero_lt_one.trans_le A.hF
  have hE : 0 < exitError S D C u k := Interior.exit_error_pos A.phys hD hu A.hC
  have hle : time p.first ≤ time p.last := Prod.Lex.monotone_fst _ _ hp.2.2.1
  rcases hle.eq_or_lt with he | he
  · have h₁ := (Variables.instant hp he (g 0)).1
    have h₂ : Upright.pay p ≤ 2 := by
      refine (pay_le_length hp).trans ?_
      exact_mod_cast Variables.instant_length hp he
    have hd : (1:ℝ) ≤ A.F*S.B T := one_le_mul_of_one_le_of_one_le A.hF hB
    have hq : |(p.finish:ℝ)-p.start|/(2*A.F*S.B T) ≤ 1 := by
      rw [div_le_one (by linarith only [hd])]
      linarith only [h₁,hd]
    rw [cost,History.duration,he,sub_self,mul_zero]
    linarith only [hq,h₂,mul_pos hE hB₀,hB]
  · have hl := (hc p.first p.last hp.1 hp.2.1 ha hb he p.start p.finish).1 p
      ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
    have hd : time p.last-time p.first ≤ T := by linarith only [ha,hb]
    have ha' := exit_allowance (h := time p.last-time p.first) A.phys hD hu A.hC A.hk hT₀ hd hm
    have ht := hT _ ((p.finish:ℝ)-p.start) (sub_pos.mpr he) hd
    have hn := A.nonneg _ ((p.finish:ℝ)-p.start) (sub_pos.mpr he)
    have h₃ : |(p.finish:ℝ)-p.start|/(2*A.F*S.B T) =
        |(p.finish:ℝ)-p.start|/S.B T/A.F/2 := by field_simp
    have h₄ : S.B T/A.F ≤ S.B T := div_le_self hB₀.le A.hF
    rw [sub_div] at ht
    rw [h₃]
    linarith only [ht,hn,h₄,ha',hl,hB₀]

/-- A connector of duration at least one eighth of the panel fits in
the smaller cone once the panel is sufficiently long. -/
theorem connect (hD : 0 < D) (hu : 1 ≤ u) :
    ∀ᶠ s : ℝ in atTop, A.Upper D u s := by
  have hS := A.phys
  have hC := A.hC
  have hk := A.hk
  have hh := Interior.exit_div (n := 8) (by norm_num)
  filter_upwards [eventually_ge_atTop S.t₀,
    Interior.exit_cone hS hD A.hq.1 (n := 8) (by norm_num),
    hh.eventually A.bounds,hh.eventually (eventually_ge_atTop S.t₀),
    hh.eventually (eventually_ge_atTop (C*(u+Real.log (2+8)+Real.log (2+D))^k))]
    with s hs hq hp hs' hl
  intro a y X hc c e hc' he' ha hb hd i j hi hj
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
    ((hz.trans hq).trans (mul_le_mul A.hq.2 hd h₈.le (A.hq.1.trans_le A.hq.2).le)) hA
  refine ⟨p,hp',hv.trans ?_⟩
  have h₁ := exit_allowance (h := time e-time c) hS hD hu hC hk hs
    (by linarith only [ha,hb]) ((min_le_left _ _).trans hi : min |(i:ℝ)-y| |(j:ℝ)-y| ≤ D*S.W s)
  have hΦ : Φ (time e-time c) ((j:ℝ)-i) ≤ A.F*S.B s*(1+16*D)^A.m := by
    refine (A.decreasing _ _ _ h₈ hd).trans (((hp _).2 (hz.trans hq)).trans ?_)
    have hFC := zero_le_one.trans A.hF
    refine mul_le_mul (mul_le_mul_of_nonneg_left hBB hFC)
      (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) (by positivity)
    have : |(j:ℝ)-i|/S.W (s/8) ≤ 16*D := by
      rw [div_le_iff₀ hW']
      nlinarith only [hz,mul_le_mul_of_nonneg_left hr hD.le]
    linarith only [this]
  have hn := A.nonneg (time e-time c) ((j:ℝ)-i) (sub_pos.2 hlt)
  have h₂ : (1+1/8)*Φ (time e-time c) ((j:ℝ)-i) ≤ 2*Φ (time e-time c) ((j:ℝ)-i) :=
    mul_le_mul_of_nonneg_right (by norm_num) hn
  unfold price
  linarith only [h₁,h₂,hΦ]

/-- Cutting keeps the duration and splits the number of decisions. -/
theorem split_cost {X : AxisZ} {p : History} {a : Layer} (hX : Cutting X)
    (hp : p.Valid X none) (ha : p.On none a) (v : ℝ) :
    cost v p = cost v (p.restrict p.first a) + cost v (p.restrict a p.last) := by
  simp only [cost,splice_pay_cut hX hp ha,History.duration,History.restrict]
  ring

/-- A cheap segment with both ends near the centre stays near it. -/
theorem cheap_range {T a y E : ℝ} {X : AxisZ} {p : History}
    (hT : A.Lower T) (hT₀ : S.t₀ ≤ T) (hD : 0 < D) (hu : 1 ≤ u) (hX : Cutting X)
    (hc : Parts.Comparison S (g 0) Φ q C k a T y u X) (hp : p.Valid X none)
    (ha : a ≤ time p.first) (hb : time p.last ≤ a+T)
    (hs : |(p.start:ℝ)-y| ≤ D*S.W T) (hf : |(p.finish:ℝ)-y| ≤ D*S.W T)
    (he : cost (g 0) p ≤ E*S.B T) :
    ∀ c, p.On none c → |(p.site c:ℝ)-p.start| ≤
      2*A.F*(E+2*(exitError S D C u k+3))*S.W T := by
  intro c hc'
  have hB := A.phys.pos T (zero_lt_one.trans_le (A.phys.t₀_ge.trans hT₀))
  have hF₀ := zero_lt_one.trans_le A.hF
  have hW : S.W T = S.B T*S.B T := by simp [Scales.W,Variables.width,sq]
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄,h₅⟩ := Variables.cut_endpoints hX hp
    (⟨hp.1,le_rfl,hp.2.2.1⟩ : p.On none p.first) hc' hc'.2.1
  obtain ⟨⟨g₁,g₂,g₃⟩,g₄,g₅⟩ := Variables.cut_endpoints hX hp hc'
    (⟨hp.2.1,hp.2.2.1,le_rfl⟩ : p.On none p.last) hc'.2.2
  have hsplit := split_cost hX hp hc' (g 0)
  have ht₁ : time p.first ≤ time c := Prod.Lex.monotone_fst _ _ hc'.2.1
  have ht₂ : time c ≤ time p.last := Prod.Lex.monotone_fst _ _ hc'.2.2
  have hst : p.site p.first = p.start := (Variables.at_first hp)
  rw [hst] at h₄
  have a₁ := hT D u a y X _ hD hu hc h₁ (by rw [h₂]; exact ha)
    (by rw [h₃]; exact ht₂.trans hb) (by rw [h₄]; exact (min_le_left _ _).trans hs)
  have a₂ := hT D u a y X _ hD hu hc g₁ (by rw [g₂]; exact ha.trans ht₁)
    (by rw [g₃]; exact hb) (by rw [g₅]; exact (min_le_right _ _).trans hf)
  rw [h₄,h₅] at a₁
  have hn : 0 ≤ |((p.restrict c p.last).finish:ℝ)-(p.restrict c p.last).start|/(2*A.F*S.B T) := by
    positivity
  have hm : |(p.site c:ℝ)-p.start|/(2*A.F*S.B T) ≤
      (E+2*(exitError S D C u k+3))*S.B T := by linarith only [a₁,a₂,hn,hsplit,he]
  rw [div_le_iff₀ (by positivity)] at hm
  rw [hW]
  linarith only [hm]

theorem ready (hD : 2 ≤ D) (hDb : 1 ≤ Dbox) (hu : 1 ≤ u) :
    ∀ᶠ s : ℝ in atTop, A.Ready D Dbox u s := by
  have hR : 0 < radius D Dbox := by unfold radius; linarith
  obtain ⟨T,hT⟩ := eventually_atTop.mp A.panel_cost
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop S.t₀,Selected.Rally.grows A.phys,
    A.connect hR hu] with s hs hs₀ hB hc
  exact ⟨hD,hDb,hu,hs₀,one_le_pow₀ hB,fun t ht => hT t (hs.trans ht),hc⟩

end TetrominoDeposition.Sh.Upright.Crossing.Analytic
