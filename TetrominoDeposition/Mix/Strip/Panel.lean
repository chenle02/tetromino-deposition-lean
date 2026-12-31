/-
Le Chen. L:mix-a71: the cost of a segment in one slab, and its range,
from the cost comparison in that slab. The thresholds are common to all fractions. The proofs
follow `Shells.Lines` (Panel, Gaps, Range, Outer and Rest). Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Strip.Units
public import TetrominoDeposition.Shells.Lines.Rest

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Strip

open Cell (AxisZ)
open Shells Shells.Lines

variable {κ : Const}

/-- For every shorter duration the shape is at least linear, up to one unit B(t). -/
theorem shape_linear :
    Ev κ fun U t => ∀ h z : ℝ, 0 ≤ h → h ≤ U.α*t →
      (|z|/U.S.B t-U.S.B t)/κ.C ≤ U.Φ h z := by
  filter_upwards [big_ge κ.t₀] with ⟨U,t⟩ ht₀
  dsimp only at ht₀ ⊢
  intro h z hh hht
  have ht := U.shape_low ht₀
  have hB := U.B_pos t
  have hC : 0 < κ.C := κ.C_pos
  have hW : U.S.W t = U.S.B t*U.S.B t := U.W_eq _
  rcases le_total (U.S.W t) |z| with hz | hz
  · refine le_trans ?_ ((ht z hz).trans (U.decreasing h _ z hh hht))
    apply div_le_div_of_nonneg_right _ hC.le
    have : U.S.B t*(|z|/U.S.W t) = |z|/U.S.B t := by rw [hW]; field_simp
    rw [this]
    linarith only [hB]
  · refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ hC.le) (U.nonneg h z hh)
    rw [sub_nonpos,div_le_iff₀ hB,← hW]
    exact hz

/-- E:tt-panel-cost from the lower half of the cost comparison, when its error for the
duration of the path is at most L B(t). -/
theorem panel_lower :
    Ev κ fun U t => ∀ (ε e L h z w : ℝ), 0 ≤ ε → ε ≤ 1/2 → 0 ≤ h → h ≤ U.α*t →
      e ≤ L*U.S.B t → (1-ε)*U.Φ h z-e ≤ w →
        |z|/(2*κ.C*U.S.B t)-(L+1)*U.S.B t ≤ w := by
  filter_upwards [shape_linear,big_ge κ.t₀] with ⟨U,t⟩ ht ht₀
  dsimp only at ht ht₀ ⊢
  intro ε e L h z w h₀ h₁ hh hht he hw
  have hB := U.B_pos t
  have hC := κ.C_ge
  have hC₀ : 0 < κ.C := zero_lt_one.trans_le hC
  have hl := ht h z hh hht
  have hn := U.nonneg h z hh
  have h₂ : U.Φ h z/2 ≤ (1-ε)*U.Φ h z := by nlinarith only [hn,h₁]
  have h₃ : |z|/(2*κ.C*U.S.B t) = |z|/U.S.B t/κ.C/2 := by field_simp
  have h₄ : U.S.B t/κ.C ≤ U.S.B t := div_le_self hB.le hC
  rw [sub_div] at hl
  rw [h₃]
  linarith only [hl,h₂,h₄,he,hw,hB]

/-- E:tt-panel-cost for every segment in the slab with one end within D W_T of the
centre, on the event of P:tt-cost there. -/
theorem panel_cost :
    Ev κ fun U T => ∀ (ε C D u a y : ℝ) (k : ℕ) (X : AxisZ) (p : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u →
      U.Comparison ε C k a T y u X → p.Valid X none →
      a ≤ time p.first → time p.last ≤ a+T →
      min |(p.start:ℝ)-y| |(p.finish:ℝ)-y| ≤ D*U.S.W T →
        |(p.finish:ℝ)-p.start|/(2*κ.C*U.S.B T)-(exitError κ D C u k+3)*U.S.B T ≤ U.cost p := by
  have hg := big_grows (κ := κ) 1
  filter_upwards [panel_lower,big_ge κ.t₀,hg] with ⟨U,T⟩ hT hT₀ hB
  dsimp only at hT hT₀ hB ⊢
  intro ε C D u a y k X p hε hC hk hD hu hc hp ha hb hm
  have hB₀ : 0 < U.S.B T := zero_lt_one.trans_le hB
  have hE : 0 < exitError κ D C u k := exit_error_pos _ hD hu hC
  have hle : time p.first ≤ time p.last := Prod.Lex.monotone_fst _ _ hp.2.2.1
  rcases hle.eq_or_lt with he | he
  · obtain ⟨h₁,h₂⟩ := U.instant hp he
    have hF₁ := κ.C_ge
    have hd : (1:ℝ) ≤ κ.C*U.S.B T := one_le_mul_of_one_le_of_one_le hF₁ hB
    have hq : |(p.finish:ℝ)-p.start|/(2*κ.C*U.S.B T) ≤ 1 := by
      rw [div_le_one (by linarith only [hd])]
      linarith only [h₁,hd]
    have h₃ := (abs_le.mp h₂).1
    have h₄ := mul_pos hE hB₀
    linarith only [hq,h₃,h₄,hB]
  · have hl := (hc p.first p.last hp.1 hp.2.1 ha hb he p.start p.finish).1 p
      ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
    have hd : U.α*(time p.last-time p.first) ≤ U.α*T :=
      mul_le_mul_of_nonneg_left (by linarith only [ha,hb]) U.α_pos.le
    have ha' := exit_allowance U (h := U.α*(time p.last-time p.first)) hD hu hC hk hT₀ hd hm
    have h := hT ε _ (exitError κ D C u k) (U.α*(time p.last-time p.first))
      ((p.finish:ℝ)-p.start) (U.cost p) hε.1.le (by linarith only [hε.2])
      (mul_nonneg U.α_pos.le (sub_nonneg.2 hle)) hd ha' hl
    linarith only [h,hB₀]

/-- Cheap connections in a panel, for ends within D W_s of the centre. -/
theorem scaled_connect {D C u ε : ℝ} {k : ℕ}
    (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) (hk : 1 ≤ k) (hε : ε ∈ Ioo (0:ℝ) (1/4)) :
    Ev κ fun U s => ∀ (a y : ℝ) (X : AxisZ),
      U.Comparison ε C k a s y u X →
      ∀ c e : Layer, IsLayer none c → IsLayer none e → a ≤ time c → time e ≤ a+s →
        s/8 ≤ time e-time c → ∀ i j : ℤ, |(i:ℝ)-y| ≤ D*U.S.W s → |(j:ℝ)-y| ≤ D*U.S.W s →
          ∃ p, Endpoints X none c e i j p ∧
            U.cost p ≤ (2*κ.C*(1+16*D)^κ.m+exitError κ D C u k)*U.S.B s := by
  have hh := big_div (κ := κ) (n := 8) (by norm_num)
  filter_upwards [big_ge κ.t₀,
    big_cone (2*D) (n := 8) (by norm_num),hh.eventually (big_ge κ.t₀),
    hh.eventually (big_ge (C*(u+Real.log (2+8)+Real.log (2+D))^k))] with ⟨U,s⟩ hs hq hs' hl
  dsimp only at hs hq hs' hl ⊢
  intro a y X hc c e hc' he' ha hb hd i j hi hj
  have hp := U.shape_high hs'
  have hs₀ : 0 < s := U.pos_of_ge hs
  have hα := U.α_pos
  have h₈ : 0 < s/8 := by positivity
  have hB := U.B_pos s
  have hB' := U.B_pos (s/8)
  have hW : 0 < U.S.W s := pow_pos hB 2
  have hW' : 0 < U.S.W (s/8) := pow_pos hB' 2
  have hC₀ := zero_lt_one.trans_le hC
  have hlt : time c < time e := by linarith only [hd,h₈]
  have hz : |(j:ℝ)-i| ≤ 2*D*U.S.W s := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hi
    obtain ⟨h₃,h₄⟩ := abs_le.mp hj
    exact abs_le.mpr (by constructor <;> linarith only [h₁,h₂,h₃,h₄])
  have hle : s/8 ≤ s := by linarith only [hs₀]
  have hBB : U.S.B (s/8) ≤ U.S.B s := U.B_mono hle
  have hr : U.S.W s ≤ 8*U.S.W (s/8) := by
    have h := (U.B_ratios hs' hle).2
    rw [show s/(s/8) = 8 by field_simp,div_le_iff₀ hB'] at h
    have h' := pow_le_pow_left₀ hB.le h 2
    rw [mul_pow,Real.sq_sqrt (by norm_num)] at h'
    exact h'
  have hd' : U.α*(s/8) ≤ U.α*(time e-time c) := mul_le_mul_of_nonneg_left hd hα.le
  have hA : C*(U.allowance s y u (U.α*(time e-time c)) i j)^k ≤ U.α*(time e-time c) := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ k) hC₀.le) (hl.trans hd')
    all_goals unfold Units.allowance
    · have h₁ : 0 ≤ min |(i:ℝ)-y| |(j:ℝ)-y|/U.S.W s :=
        div_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) hW.le
      have h₂ : 0 ≤ U.α*s/max 1 (U.α*(time e-time c)) := by positivity
      have h₃ := Real.log_nonneg
        (show 1 ≤ 2+U.α*s/max 1 (U.α*(time e-time c)) by linarith only [h₂])
      have h₄ := Real.log_nonneg
        (show 1 ≤ 2+min |(i:ℝ)-y| |(j:ℝ)-y|/U.S.W s by linarith only [h₁])
      linarith only [h₃,h₄,hu]
    · have h₁ : U.α*s/max 1 (U.α*(time e-time c)) ≤ 8 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hd',le_max_right 1 (U.α*(time e-time c))]
      have h₂ : min |(i:ℝ)-y| |(j:ℝ)-y|/U.S.W s ≤ D :=
        (div_le_iff₀ hW).2 ((min_le_left _ _).trans hi)
      have h₃ : 0 ≤ U.α*s/max 1 (U.α*(time e-time c)) := by positivity
      have h₄ : 0 ≤ min |(i:ℝ)-y| |(j:ℝ)-y|/U.S.W s :=
        div_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) hW.le
      have h₅ := Real.log_le_log (by linarith only [h₃])
        (show 2+U.α*s/max 1 (U.α*(time e-time c)) ≤ 2+8 by linarith only [h₁])
      have h₆ := Real.log_le_log (by linarith only [h₄])
        (show 2+min |(i:ℝ)-y| |(j:ℝ)-y|/U.S.W s ≤ 2+D by linarith only [h₂])
      linarith only [h₅,h₆]
  obtain ⟨p,hp',hv⟩ := (hc c e hc' he' ha hb hlt i j).2
    (hz.trans (hq.trans (mul_le_mul_of_nonneg_left hd' U.q_pos.le))) hA
  refine ⟨p,hp',hv.trans ?_⟩
  have h₁ := exit_allowance U (h := U.α*(time e-time c)) hD hu hC hk hs
    (mul_le_mul_of_nonneg_left (by linarith only [ha,hb]) hα.le)
    ((min_le_left _ _).trans hi : min |(i:ℝ)-y| |(j:ℝ)-y| ≤ D*U.S.W s)
  have hΦ : U.Φ (U.α*(time e-time c)) ((j:ℝ)-i) ≤ κ.C*U.S.B s*(1+16*D)^κ.m := by
    refine (U.decreasing _ _ _ (mul_pos hα h₈).le hd').trans ((hp _ (hz.trans hq)).trans ?_)
    have hFC := zero_le_one.trans κ.C_ge
    refine mul_le_mul (mul_le_mul_of_nonneg_left hBB hFC)
      (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) (by positivity)
    have : |(j:ℝ)-i|/U.S.W (s/8) ≤ 16*D := by
      rw [div_le_iff₀ hW']
      nlinarith only [hz,mul_le_mul_of_nonneg_left hr hD.le]
    linarith only [this]
  have hn := U.nonneg (U.α*(time e-time c)) ((j:ℝ)-i) (mul_pos hα (sub_pos.2 hlt)).le
  have h₂ : (1+ε)*U.Φ (U.α*(time e-time c)) ((j:ℝ)-i) ≤ 2*U.Φ (U.α*(time e-time c)) ((j:ℝ)-i) :=
    mul_le_mul_of_nonneg_right (by linarith only [hε.2]) hn
  linarith only [h₁,h₂,hΦ]

/-- A cheap segment with both ends near the centre stays near it. -/
theorem cheap_range :
    Ev κ fun U T => ∀ (ε C D u a y E : ℝ) (k : ℕ) (X : AxisZ) (p : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      U.Comparison ε C k a T y u X → p.Valid X none →
      a ≤ time p.first → time p.last ≤ a+T →
      |(p.start:ℝ)-y| ≤ D*U.S.W T → |(p.finish:ℝ)-y| ≤ D*U.S.W T → U.cost p ≤ E*U.S.B T →
        ∀ c, p.On none c → |(p.site c:ℝ)-p.start| ≤
          2*κ.C*(E+2*(exitError κ D C u k+3))*U.S.W T := by
  filter_upwards [panel_cost,big_ge κ.t₀] with ⟨U,T⟩ hT hT₀
  dsimp only at hT hT₀ ⊢
  intro ε C D u a y E k X p hε hC hk hD hu hX hc hp ha hb hs hf he c hc'
  have hB := U.B_pos T
  have hF₀ := κ.C_pos
  have hW : U.S.W T = U.S.B T*U.S.B T := U.W_eq _
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄,h₅⟩ := Variables.cut_endpoints hX hp
    (⟨hp.1,le_rfl,hp.2.2.1⟩ : p.On none p.first) hc' hc'.2.1
  obtain ⟨⟨g₁,g₂,g₃⟩,g₄,g₅⟩ := Variables.cut_endpoints hX hp hc'
    (⟨hp.2.1,hp.2.2.1,le_rfl⟩ : p.On none p.last) hc'.2.2
  have hsplit := U.cost_split hX hp hc'
  have ht₁ : time p.first ≤ time c := Prod.Lex.monotone_fst _ _ hc'.2.1
  have ht₂ : time c ≤ time p.last := Prod.Lex.monotone_fst _ _ hc'.2.2
  have hst : p.site p.first = p.start := (Variables.at_first hp)
  rw [hst] at h₄
  have a₁ := hT ε C D u a y k X _ hε hC hk hD hu hc h₁ (by rw [h₂]; exact ha)
    (by rw [h₃]; exact ht₂.trans hb) (by rw [h₄]; exact (min_le_left _ _).trans hs)
  have a₂ := hT ε C D u a y k X _ hε hC hk hD hu hc g₁ (by rw [g₂]; exact ha.trans ht₁)
    (by rw [g₃]; exact hb) (by rw [g₅]; exact (min_le_right _ _).trans hf)
  rw [h₄,h₅] at a₁
  have hn : 0 ≤ |((p.restrict c p.last).finish:ℝ)-(p.restrict c p.last).start|/(2*κ.C*U.S.B T) := by
    positivity
  have hm : |(p.site c:ℝ)-p.start|/(2*κ.C*U.S.B T) ≤
      (E+2*(exitError κ D C u k+3))*U.S.B T := by linarith only [a₁,a₂,hn,hsplit,he]
  rw [div_le_iff₀ (by positivity)] at hm
  rw [hW]
  linarith only [hm]

/-- A path with both ends in boxes, about y and y', and a site at distance Δ from its
end, costs at least Δ/(2 C B(T)) up to the errors of the two pieces. -/
theorem gap_dear :
    Ev κ fun U T => ∀ (ε C D u a y y' Δ : ℝ) (k : ℕ) (X : AxisZ) (p : History) (c : Layer),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      U.Comparison ε C k a T y u X → U.Comparison ε C k a T y' u X →
      p.Valid X none → a ≤ time p.first → time p.last ≤ a+T → p.On none c →
      |(p.start:ℝ)-y| ≤ D*U.S.W T → |(p.finish:ℝ)-y'| ≤ D*U.S.W T →
      Δ ≤ |(p.site c:ℝ)-p.finish| →
        Δ/(2*κ.C*U.S.B T)-2*((exitError κ D C u k+3)*U.S.B T) ≤ U.cost p := by
  filter_upwards [panel_cost,big_ge κ.t₀] with ⟨U,T⟩ hT hT₀
  dsimp only at hT hT₀ ⊢
  intro ε C D u a y y' Δ k X p c hε hC hk hD hu cut h h' hp h₁ h₂ hc hs hf hΔ
  have hB : 0 < U.S.B T := U.B_pos T
  have hK : 0 < κ.C := κ.C_pos
  have wa : p.Within p.first c := ⟨le_rfl,hc.2.1,hc.2.2⟩
  have wb : p.Within c p.last := ⟨hc.2.1,hc.2.2,le_rfl⟩
  obtain ⟨ha,ha₁,ha₂⟩ := Diameter.splice_restrict cut hp hp.1 hc.1 wa
  obtain ⟨hb,hb₁,hb₂⟩ := Diameter.splice_restrict cut hp hc.1 hp.2.1 wb
  have hcost := U.cost_split cut hp hc
  have t₁ : time p.first ≤ time c := Prod.Lex.monotone_fst _ _ hc.2.1
  have t₂ : time c ≤ time p.last := Prod.Lex.monotone_fst _ _ hc.2.2
  have g₁ := hT ε C D u a y k X _ hε hC hk hD hu h ha.1
    (by rw [ha.2.1]; exact h₁) (by rw [ha.2.2]; exact t₂.trans h₂)
    ((min_le_left _ _).trans (by rw [ha₁,← Diameter.splice_start cut hp]; exact hs))
  have g₂ := hT ε C D u a y' k X _ hε hC hk hD hu h' hb.1
    (by rw [hb.2.1]; exact h₁.trans t₁) (by rw [hb.2.2]; exact h₂)
    ((min_le_right _ _).trans (by rw [hb₂]; exact hf))
  have hq : 0 ≤ |((p.restrict p.first c).finish:ℝ)-(p.restrict p.first c).start|/
      (2*κ.C*U.S.B T) := by positivity
  have hd : Δ/(2*κ.C*U.S.B T) ≤ |((p.restrict c p.last).finish:ℝ)-(p.restrict c p.last).start|/
      (2*κ.C*U.S.B T) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [hb₁,hb₂,abs_sub_comm]
    exact hΔ
  rw [hcost]
  linarith

/-- A cheap part with both ends in boxes stays near its end. -/
theorem gap_range :
    Ev κ fun U T => ∀ (ε C D u a y y' E : ℝ) (k : ℕ) (X : AxisZ) (p : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      U.Comparison ε C k a T y u X → U.Comparison ε C k a T y' u X →
      p.Valid X none → a ≤ time p.first → time p.last ≤ a+T →
      |(p.start:ℝ)-y| ≤ D*U.S.W T → |(p.finish:ℝ)-y'| ≤ D*U.S.W T → U.cost p ≤ E*U.S.B T →
        ∀ c, p.On none c → |(p.site c:ℝ)-p.finish| ≤
          2*κ.C*(E+2*(exitError κ D C u k+3))*U.S.W T := by
  filter_upwards [gap_dear,big_ge κ.t₀] with ⟨U,T⟩ hT hT₀
  dsimp only at hT hT₀ ⊢
  intro ε C D u a y y' E k X p hε hC hk hD hu cut h h' hp h₁ h₂ hs hf hE c hc
  have hB : 0 < U.S.B T := U.B_pos T
  have hK : 0 < κ.C := κ.C_pos
  have hW : U.S.W T = U.S.B T*U.S.B T := U.W_eq _
  have g := hT ε C D u a y y' _ k X p c hε hC hk hD hu cut h h' hp h₁ h₂ hc hs hf le_rfl
  have hq : |(p.site c:ℝ)-p.finish|/(2*κ.C*U.S.B T) ≤
      (E+2*(exitError κ D C u k+3))*U.S.B T := by linarith
  rw [div_le_iff₀ (by positivity)] at hq
  rw [hW]
  linarith

/-- The size of the enlarged box for a cost of at most E B(T). -/
def wider (κ : Const) (D C u E : ℝ) (k : ℕ) : ℝ :=
  D+2*κ.C*(|E|+exitError κ D C u k+3)

theorem wider_ge {D C u : ℝ} (E : ℝ) (k : ℕ)
    (hD : 0 < D) (hu : 1 ≤ u) (hC : 1 ≤ C) : D ≤ wider κ D C u E k := by
  have h₁ : 0 < exitError κ D C u k := exit_error_pos _ hD hu hC
  have hK : 0 < κ.C := κ.C_pos
  have : 0 ≤ 2*κ.C*(|E|+exitError κ D C u k+3) := by positivity
  unfold wider
  linarith

/-- A cheap part with one end in a box about y stays near y, in the enlarged box, and near
each of its ends. -/
theorem scaled_outer_range :
    Ev κ fun U T => ∀ (ε C D u a y E : ℝ) (k : ℕ) (X : AxisZ) (p : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      U.Comparison ε C k a T y u X →
      p.Valid X none → a ≤ time p.first → time p.last ≤ a+T →
      min |(p.start:ℝ)-y| |(p.finish:ℝ)-y| ≤ D*U.S.W T → U.cost p ≤ E*U.S.B T →
        |(p.start:ℝ)-y| ≤ wider κ D C u E k*U.S.W T ∧
        |(p.finish:ℝ)-y| ≤ wider κ D C u E k*U.S.W T ∧
        ∀ c, p.On none c → |(p.site c:ℝ)-p.finish| ≤
          2*κ.C*(E+2*(exitError κ (wider κ D C u E k) C u k+3))*U.S.W T := by
  filter_upwards [gap_range,panel_cost,big_ge κ.t₀] with ⟨U,T⟩ hT hP hT₀
  dsimp only at hT hP hT₀ ⊢
  intro ε C D u a y E k X p hε hC hk hD hu cut h hp h₁ h₂ hm hE
  have hB : 0 < U.S.B T := U.B_pos T
  have hK : 0 < κ.C := κ.C_pos
  have hW : U.S.W T = U.S.B T*U.S.B T := U.W_eq _
  have g := hP ε C D u a y k X p hε hC hk hD hu h hp h₁ h₂ hm
  have hle := mul_le_mul_of_nonneg_right (le_abs_self E) hB.le
  have hq : |(p.finish:ℝ)-p.start|/(2*κ.C*U.S.B T) ≤
      (|E|+exitError κ D C u k+3)*U.S.B T := by linarith
  rw [div_le_iff₀ (by positivity)] at hq
  have hd : |(p.finish:ℝ)-p.start| ≤ 2*κ.C*(|E|+exitError κ D C u k+3)*U.S.W T := by
    rw [hW]; linarith
  have hDw : D*U.S.W T+2*κ.C*(|E|+exitError κ D C u k+3)*U.S.W T =
      wider κ D C u E k*U.S.W T := by unfold wider; ring
  have hD' := wider_ge (κ := κ) E k hD hu hC
  have hWp : 0 < U.S.W T := by rw [hW]; positivity
  have hDW := mul_le_mul_of_nonneg_right hD' hWp.le
  have t₁ := abs_sub_le (p.start:ℝ) p.finish y
  have t₂ := abs_sub_le (p.finish:ℝ) p.start y
  rw [abs_sub_comm (p.start:ℝ) p.finish] at t₁
  have hboth : |(p.start:ℝ)-y| ≤ wider κ D C u E k*U.S.W T ∧
      |(p.finish:ℝ)-y| ≤ wider κ D C u E k*U.S.W T := by
    rcases min_le_iff.mp hm with hm | hm
    · exact ⟨hm.trans hDW,by linarith⟩
    · exact ⟨by linarith,hm.trans hDW⟩
  exact ⟨hboth.1,hboth.2,hT ε C _ u a y y E k X p hε hC hk (hD.trans_le hD') hu cut h h hp
    h₁ h₂ hboth.1 hboth.2 hE⟩

/-- Every part with an end in a box costs at least -E B(T). -/
theorem scaled_part_floor :
    Ev κ fun U T => ∀ (ε C D u a y : ℝ) (k : ℕ) (X : AxisZ) (p : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u →
      U.Comparison ε C k a T y u X → p.Valid X none →
      a ≤ time p.first → time p.last ≤ a+T →
      min |(p.start:ℝ)-y| |(p.finish:ℝ)-y| ≤ D*U.S.W T →
        -((exitError κ D C u k+3)*U.S.B T) ≤ U.cost p := by
  filter_upwards [panel_cost,big_ge κ.t₀] with ⟨U,T⟩ hT hT₀
  dsimp only at hT hT₀ ⊢
  intro ε C D u a y k X p hε hC hk hD hu hc hp h₁ h₂ hm
  have hB : 0 < U.S.B T := U.B_pos T
  have hK : 0 < κ.C := κ.C_pos
  have h := hT ε C D u a y k X p hε hC hk hD hu hc hp h₁ h₂ hm
  have h₀ : 0 ≤ |(p.finish:ℝ)-p.start|/(2*κ.C*U.S.B T) := by positivity
  linarith

/-- An old part o in a slab of length T, with ends in boxes about y and y'. It spans m+1
panels. If m is small, it has a site at distance δ W_r from its end, and B(T) is at most
β B(r). Then it costs at least M B(r) after the adjustment. -/
theorem scaled_old_dear :
    Ev κ fun U T => ∀ (ε C D u a y y' σ s₀ r δ β θ lam M m : ℝ) (k K : ℕ) (X : AxisZ)
      (o : History),
      ε ∈ Ioo (0:ℝ) (1/4) → 1 ≤ C → 1 ≤ k → 0 < D → 1 ≤ u → Cutting X →
      U.Comparison ε C k a T y u X → U.Comparison ε C k a T y' u X →
      o.Valid X none → a ≤ time o.first → time o.last ≤ a+T →
      |(o.start:ℝ)-y| ≤ D*U.S.W T → |(o.finish:ℝ)-y'| ≤ D*U.S.W T →
      0 < K → 0 < U.S.B r → σ*K = s₀*U.S.B r → 0 ≤ s₀ → 0 ≤ m → 0 < β → 0 ≤ δ →
      2*((exitError κ D C u k+3)*U.S.B T) ≤ lam*U.S.B r →
      (m < θ*K → U.S.B T ≤ β*U.S.B r ∧
        ∃ c, o.On none c ∧ δ*U.S.W r ≤ |(o.site c:ℝ)-o.finish|) →
      M+lam+s₀/K ≤ s₀*θ → M+lam+s₀/K ≤ δ/(2*κ.C*β) →
        M*U.S.B r ≤ U.cost o+σ*(m-1) := by
  filter_upwards [gap_dear,scaled_part_floor,big_ge κ.t₀] with ⟨U,T⟩ hG hP hT₀
  dsimp only at hG hP hT₀ ⊢
  intro ε C D u a y y' σ s₀ r δ β θ lam M m k K X o hε hC hk hD hu cut h h' ho h₁ h₂ hs hf hK hr
    hσ hs₀ hm hβ hδ hκ far long short
  have hB : 0 < U.S.B T := U.B_pos T
  have hF₀ : 0 < κ.C := κ.C_pos
  have hE : 0 < exitError κ D C u k := exit_error_pos _ hD hu hC
  have hEB : 0 ≤ (exitError κ D C u k+3)*U.S.B T := by positivity
  have hW : U.S.W r = U.S.B r*U.S.B r := U.W_eq _
  have hlow := hP ε C D u a y k X o hε hC hk hD hu h ho h₁ h₂ (min_le_iff.mpr (.inl hs))
  classical
  -- the distance used where the part is short
  let Δ : ℝ := if m < θ*K then δ*U.S.W r else 0
  refine dear_part (Δ := Δ) (Nat.cast_pos.mpr hK) hr hB hF₀ hσ hs₀ hm (by linarith)
    (fun hlt => ?_) long hβ short hδ
  obtain ⟨hβB,c,hc,hd⟩ := far hlt
  have he : Δ = δ*U.S.W r := ite_eq_left hlt
  refine ⟨by rw [he,hW],hβB,?_⟩
  have := hG ε C D u a y y' Δ k X o c hε hC hk hD hu cut h h' ho h₁ h₂ hc hs hf (he ▸ hd)
  linarith

end TetrominoDeposition.Mix.Strip
