/-
Le Chen. L:mix-repeat, the short pieces. On the event of the redraw bound (L:mix-redraw) every
piece of a path of the film that starts at a tested site is short and has a small sticky
noise. So the cost of a short piece is at most a constant times its sticky length, for all
fractions. The speed of the film, which is not bounded in the fraction, does not occur. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.FilmPower
public import TetrominoDeposition.Mix.SlabGood
public import TetrominoDeposition.Mix.Bridge
public import TetrominoDeposition.Shells.Repeat.Good
import TetrominoDeposition.Mix.TouchWins
import TetrominoDeposition.Ages.ScoreSupplyMGF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Mix.Repeated

open Graphical (Time Route regular ring)
open Ages (Diagram)
open Shells Shells.PassageAgreement
open Shells.Variables (cut_endpoints)
open Shells.CuttingPlanarity (cutting site_initial)
open Bridge (clock clock_eq)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {ω : S} {u : Cell.RecordZ}
  {p : History} {c₀ c : Layer} {A T A₀ B₀ : Time} {R : ℝ} {Y : Finset ℤ}

lemma drift_nonneg : 0 ≤ X.drift :=
  mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (by linarith [X.α.2.2]) X.pos.le)

/-- A route of the marked clocks is a route of the sticky clocks and noise. -/
lemma noise_of_route (hn : regular (X.N ω)) {i : Bool} {l : List ℤ} {x y z : ℤ}
    (hAT : A ≤ T) (hi : i = false → A < T)
    (h : Route (X.N ω) (Cell.marks (X.B ω)) (clock X A) x
      (Mix.window i (clock X A) (clock X T)) l y z) :
    ∃ cs, NoiseRoute X.d (eClocks X ω) (sNoise X ω) A i T x cs y
      (X.d * z - X.drift * ((T:ℝ) - A)) := by
  obtain ⟨cs, hc⟩ := Bridge.to_noise (d := X.d) (κ := Bridge.slip X) hn h i _ rfl
    ((clock X).monotone hAT) fun k => (clock X).strictMono (hi k)
  have hE i := (((Cell.decomposition _ hn (X.B ω)).2 true).1 i).2.2.1
  have hW := Bridge.plain_cadlag hn (X.B ω) X.d (Bridge.slip X)
  have := (Bridge.route_iff (clock X) hE hW).2 hc
  rw [mul_sub, Bridge.slip_clock, Bridge.slip_clock, ← mul_sub] at this
  rw [Bridge.eClocks_eq, Bridge.sNoise_eq]
  exact ⟨cs, this⟩

/-- A piece that ends just before a time. -/
lemma calm_pre (hn : regular (X.N ω)) (ht : RedrawTest R A₀ B₀ Y (eClocks X ω) (sNoise X ω))
    (hp : p.Across (axis (X.N ω) (X.B ω) u) none c₀ (pre (clock X A)))
    (h₀ : c₀ = pre (clock X T) ∨ c₀ = post (clock X T)) (hA : A₀ ≤ A) (hT : T ≤ B₀)
    (hx : p.start ∈ Y) : |(p.finish:ℝ) - p.start| ≤ 30 * R ∧
      |X.d * p.reward - X.drift * ((T:ℝ) - A)| ≤ 50 * R := by
  have hr := route_pre hn hp
  have hle : c₀ ≤ pre (clock X A) := by have := hp.1.2.2.1; rwa [hp.2.1, hp.2.2] at this
  have hd := Real.sqrt_nonneg (X.α : ℝ)
  rcases h₀ with rfl | rfl
  · have hAT : A ≤ T := (clock X).le_iff_le.1 (pre_le_pre.1 hle)
    rw [window_pre] at hr
    obtain ⟨cs, k⟩ := noise_of_route X hn (i := true) hAT (by simp) hr
    exact ht.calmer hd (Ages.ScoreSupply.scale_le_one X) hx ⟨hA.trans hAT, hT⟩ ⟨hA, hAT⟩ k
  · have hAT : A < T := (clock X).lt_iff_lt.1 (post_le_pre.1 hle)
    rw [window_post] at hr
    obtain ⟨cs, k⟩ := noise_of_route X hn (i := false) hAT.le (fun _ => hAT) hr
    exact ht.calmer hd (Ages.ScoreSupply.scale_le_one X) hx ⟨hA.trans hAT.le, hT⟩ ⟨hA, hAT.le⟩ k

/-- Below a time there is a stretch without launches at a given site. -/
lemma quiet_below {n : Graphical.Counts} (hn : regular n) (y : ℤ) {s₀ s : Time} (h : s₀ < s) :
    ∃ s₁, s₀ ≤ s₁ ∧ s₁ < s ∧ ∀ v, s₁ < v → v < s → ¬ ring n y v := by
  have hf : {v | v = s₀ ∨ (s₀ ≤ v ∧ v < s ∧ ring n y v)}.Finite :=
    ((finite_singleton s₀).union ((hn y).2.2.2.1 s)).subset fun v hv =>
      hv.imp id fun k => ⟨k.2.1.le, k.2.2⟩
  obtain ⟨s₁, h₁, h₂⟩ := hf.exists_maximal ⟨s₀, .inl rfl⟩
  have k₁ : s₀ ≤ s₁ := h₁.elim (fun k => k.ge) fun k => k.1
  have k₂ : s₁ < s := h₁.elim (fun k => k ▸ h) fun k => k.2.1
  exact ⟨s₁, k₁, k₂, fun v hv hv' hr =>
    hv.not_ge (h₂ (.inr ⟨k₁.trans hv.le, hv', hr⟩) hv.le)⟩

/-- **A calm piece**, with either layer at each end. -/
lemma calm_piece (hn : regular (X.N ω)) (ht : RedrawTest R A₀ B₀ Y (eClocks X ω) (sNoise X ω))
    (hp : p.Across (axis (X.N ω) (X.B ω) u) none c₀ c)
    (h₀ : c₀ = pre (clock X T) ∨ c₀ = post (clock X T))
    (h₁ : c = pre (clock X A) ∨ c = post (clock X A)) (hA : c ≤ pre (clock X A₀))
    (hT : T ≤ B₀) (hx : p.start ∈ Y) : |(p.finish:ℝ) - p.start| ≤ 30 * R ∧
      X.drift * ((T:ℝ) - A) - 50 * R ≤ X.d * p.reward := by
  rcases h₁ with rfl | rfl
  · obtain ⟨k₁, k₂⟩ := calm_pre X hn ht hp h₀ ((clock X).le_iff_le.1 (pre_le_pre.1 hA)) hT hx
    exact ⟨k₁, by linarith [(abs_le.1 k₂).1]⟩
  obtain ⟨s₁, g₁, g₂, g₃⟩ := quiet_below hn p.finish (post_le_pre.1 hA)
  obtain ⟨A₁, rfl⟩ := (clock X).surjective s₁
  have hq : (path (post (clock X A)) (clock X A₁) p.finish []).Across
      (axis (X.N ω) (X.B ω) u) none (post (clock X A)) (pre (clock X A₁)) := by
    refine ⟨(empty_iff hn).2 ⟨post_layer _, post_le_pre.2 g₂, fun v hv hc => ?_⟩, rfl, rfl⟩
    rw [window_post] at hv
    exact g₃ v hv.1 hv.2 (Cell.cover_iff.1 hc)
  set q := path (post (clock X A)) (clock X A₁) p.finish []
  have hj := (cutting (axis (X.N ω) (X.B ω) u)).2.2 p q none hp.1 hq.1 hp.2.2 rfl
  have e₁ : (p.join q).word = p.word := (word_join p q).trans (List.append_nil _)
  have e₂ : (p.join q).reward = p.reward := (reward_join p q).trans (add_zero _)
  have e₃ : (p.join q).finish = p.finish := by
    exact (Shells.CuttingPlanarity.join_right hp.1 hq.1 hp.2.2 rfl hq.1.2.2.1).trans rfl
  obtain ⟨k₁, k₂⟩ := calm_pre X hn ht (p := p.join q) (c₀ := c₀) ⟨hj.1.1, hp.2.1, rfl⟩ h₀
    ((clock X).le_iff_le.1 g₁) hT hx
  rw [e₃] at k₁
  rw [e₂] at k₂
  have h₂ : (A₁:ℝ) ≤ A := NNReal.coe_le_coe.2 ((clock X).lt_iff_lt.1 g₂).le
  have h₃ := mul_le_mul_of_nonneg_left (by linarith : (T:ℝ) - A ≤ T - A₁) (drift_nonneg X)
  exact ⟨k₁, by linarith [(abs_le.1 k₂).1]⟩

/-- The cost of a calm piece, by its sticky length. -/
lemma calm_cost {a c : Layer} (ha : a = pre (clock X T) ∨ a = post (clock X T))
    (hc : c = pre (clock X A) ∨ c = post (clock X A)) {L : ℝ} (hL : (T:ℝ) - A ≤ L)
    (h : X.drift * ((T:ℝ) - A) - 50 * R ≤ X.d * (p.restrict a c).reward) :
    (p.restrict a c).cost (launchSpeed X) ≤ (L * X.speed 0 + 50 * R) / X.d := by
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  rw [← clock_eq] at ha hc
  rw [le_div_iff₀' hd, cost_cut (X := X) A.coe_nonneg T.coe_nonneg (time_of ha) (time_of hc),
    pathCost]
  have := mul_le_mul_of_nonneg_right hL (speed_zero_nonneg X)
  linarith

/-- The layers of a path of the film are cuts at sticky ages. -/
lemma layer_clock {F B : Time} (hc : IsLayer none c) (h₁ : pre F ≤ c) (h₂ : c ≤ pre B) :
    ∃ T : Time, (c = pre (clock X T) ∨ c = post (clock X T)) ∧ B ≤ clock X T ∧ clock X T ≤ F := by
  have t₁ : -(F:ℝ) ≤ time c := Shells.Repeat.time_mono h₁
  have t₂ : time c ≤ -(B:ℝ) := Shells.Repeat.time_mono h₂
  obtain ⟨T, hT⟩ := (clock X).surjective ⟨-time c, by linarith [NNReal.coe_nonneg B]⟩
  have hT' : ((clock X T : Time) : ℝ) = -time c := by rw [hT]; rfl
  refine ⟨T, layer_at hc (by rw [hT', neg_neg]), ?_, ?_⟩
  · exact NNReal.coe_le_coe.1 (by rw [hT']; linarith)
  · exact NNReal.coe_le_coe.1 (by rw [hT']; linarith)

/-- **`Brief` from the redraw bound.** The tested sites Y contain all sites within 30 L of I. -/
theorem brief_of_test (hn : regular (X.N ω)) {L : ℝ} (hL : 0 ≤ L) {I : Set ℤ}
    (hB : (B₀:ℝ) - A₀ = L) (ht : RedrawTest L A₀ B₀ Y (eClocks X ω) (sNoise X ω))
    (hY : ∀ x ∈ I, ∀ y : ℤ, |(y:ℝ) - x| ≤ 30 * L → y ∈ Y) :
    Brief (axis (X.N ω) (X.B ω) u) (launchSpeed X) (-(X.physical B₀ : ℝ)) (L / X.α)
      (L * (X.speed 0 + 50) / X.d) I := by
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have h0 := (speed_zero_nonneg X)
  have hm : 0 ≤ L * (X.speed 0 + 50) / X.d := by positivity
  refine ⟨hm, fun t x y p ht0 htL hp hx => ⟨hm, fun a c oa oc hac => ?_⟩⟩
  have hbot : p.last ≤ pre (clock X A₀) := by
    rw [hp.1.2.2]
    refine Shells.Repeat.before_mono ?_
    rw [clock_eq, Bridge.clock_coe, Bridge.clock_coe, ← neg_div, neg_div]
    have : (L:ℝ) / X.α = B₀ / X.α - A₀ / X.α := by rw [← sub_div, hB]
    linarith
  have htop : p.first = pre (clock X B₀) := by rw [hp.1.2.1, clock_eq]
  obtain ⟨T, hT, T₁, T₂⟩ := layer_clock X oa.1 (htop ▸ oa.2.1) (oa.2.2.trans hbot)
  obtain ⟨A, hA, A₁, A₂⟩ := layer_clock X oc.1 (htop ▸ oc.2.1) (oc.2.2.trans hbot)
  have hT' := (clock X).le_iff_le.1 T₂
  have hA' := (clock X).le_iff_le.1 A₁
  have hcut := cutting (axis (X.N ω) (X.B ω) u)
  have o₁ : p.On none p.first := ⟨hp.1.1.1, le_rfl, hp.1.1.2.2.1⟩
  have k₁ := cut_endpoints hcut hp.1.1 o₁ oa oa.2.1
  have k₂ := cut_endpoints hcut hp.1.1 oa oc hac
  have e₁ : p.site p.first = x := (site_initial hp.1.1).trans hp.2.1
  rw [e₁] at k₁
  have s₁ := (calm_piece X hn ht k₁.1 (.inl htop) hT (oa.2.2.trans hbot) le_rfl
    (by rw [k₁.2.1]; exact hY x hx x (by simpa using hL))).1
  rw [k₁.2.1, k₁.2.2] at s₁
  have s₂ := (calm_piece X hn ht k₂.1 hT hA (oc.2.2.trans hbot) hT'
    (by rw [k₂.2.1]; exact hY x hx _ s₁)).2
  refine (calm_cost X hT hA (L := L) ?_ s₂).trans (le_of_eq (by ring))
  have g₁ : (T:ℝ) ≤ B₀ := hT'
  have g₂ : (A₀:ℝ) ≤ A := hA'
  linarith

end TetrominoDeposition.Mix.Repeated
