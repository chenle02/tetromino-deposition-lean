/-
Le Chen. Proof of L:mix-a58: two disjoint paths in a band. The number m
of panels and all other numbers are chosen before the space. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.InsideTarget
public import TetrominoDeposition.Mix.Interior.Setting
public import TetrominoDeposition.Mix.Interior.Pairs
import TetrominoDeposition.Mix.Interior.Bands
import TetrominoDeposition.Mix.Interior.Slide
import TetrominoDeposition.Mix.Interior.Motion
import TetrominoDeposition.Shells.Interior.CloseShift
import TetrominoDeposition.Shells.Diameter.Association
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Interior

open Ages (Diagram)
open Cell (AxisZ)
open Shells
open Shells.Interior
open Shells.Diameter (panel slab grid)

universe v

/-- E:mix-10 as a floor for the panels of the film. -/
theorem film_floor (hd : UniformDisplacement.{v}) {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ G : ℝ, 0 < G ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (D : FilmData X) (t A : ℝ), 1 ≤ t →
        IsScale X t A → ∀ a : ℝ, D.data.law.real {w | ¬ PanelFloor (D.data.read w) a (t / X.α)
          D.data.v (K * A ^ 2) (G * (A / X.d))} ≤ δ := by
  obtain ⟨G, hG, h⟩ := window_under hd hK hδ
  refine ⟨G, hG, fun S _ X D t A ht hA a => le_trans ?_ (h S X D t A ht hA a 0)⟩
  have := X.prob
  have hq := D.quiet (a + t / X.α)
  rw [D.law, D.read] at hq ⊢
  rw [D.speed]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hq] with w hw hbad
  change ¬ PanelFloor _ _ _ _ _ _ at hbad
  unfold PanelFloor at hbad
  push Not at hbad
  obtain ⟨p, hp, hs, hc⟩ := hbad
  have hlast := hp.2.2
  refine ⟨_, (shut_panel hw hp).1, by rw [Int.cast_zero]; exact hs, ?_⟩
  have e : (shut p (a + t / X.α)).cost (filmSpeed X) = p.cost (filmSpeed X) := by
    rw [History.cost, History.cost, History.duration, History.duration]
    change filmSpeed X * (time (after (a + t / X.α)) - time p.first) - p.reward = _
    rw [hlast]
    rfl
  rw [e]
  exact hc

/-- E:mix-44 as a control of the bins of the film. -/
theorem film_control (hc : UniformCostPieces.{v}) {K : ℝ} (hK : 0 ≤ K) :
    ∃ N t₁ : ℝ, 0 < N ∧ 1 ≤ t₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (D : FilmData X) (l A' R : ℝ) (m : ℕ),
        t₁ ≤ l → IsScale X l A' → 1 ≤ m → R ≤ K * (m * A' ^ 2) →
          D.data.law.real {w | ¬ TwinControl (D.data.read w) (-(m * (l / X.α))) (l / X.α) D.data.v
            R (A' ^ 2) (A' / X.d) N m} ≤ twinRate K m := by
  obtain ⟨C, t₁, hC, ht₁, hc⟩ := hc
  have hD : 1 ≤ 3 * (K + 1) := by linarith
  have hlog : 0 ≤ Real.log (3 * (K + 1)) := Real.log_nonneg hD
  refine ⟨2 * (C * (1 + Real.log (3 * (K + 1)))) + 1 / 4, t₁, by positivity, ht₁, ?_⟩
  intro S _ X D l A' R m hl hA' hm hR
  have := X.prob
  have hA0 : 0 < A' := by linarith [hA'.1]
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨F, hF, hcov⟩ := start_bins hA0 hK hm hR
  have h := hc S X l A' (3 * (K + 1)) 0 m m F hl hA' hD le_rfl hm' hm hF
  have hrate : Real.exp (-(m:ℝ)) ≤ twinRate K m := by
    unfold twinRate
    refine le_mul_of_one_le_left (Real.exp_pos _).le ?_
    linarith [mul_nonneg hK (Nat.cast_nonneg (α := ℝ) m)]
  let P := paysPieces X 0 l A' (C * (1 + Real.log (3 * (K + 1)))) m m F
  have hsnd : (X.law.prod X.law).real (univ ×ˢ Pᶜ) = X.law.real Pᶜ := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul, measureReal_def]
  have hsup := D.data.support
  rw [D.law, D.read] at hsup ⊢
  rw [D.speed]
  refine le_trans ?_ (hsnd.trans_le (h.trans hrate))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hg : ∀ᵐ w ∂X.law.prod X.law, Graphical.good (X.N w.2) :=
    (Measure.quasiMeasurePreserving_snd (μ := X.law)).ae
      ((Cell.search_event X.clocks.1).mono fun _ h => h.1)
  filter_upwards [hsup, hg] with w hw hn hbad
  exact ⟨mem_univ _, fun hP =>
    hbad (pays_control (D.data.cut _ hw.1) hn (by linarith) hA0 hcov hP)⟩

/-- The number of panels. -/
lemma panel_number {K G b δ : ℝ} (hK : 0 ≤ K) (hG : 0 < G) (hb : 0 < b) (hδ : 0 < δ) :
    ∃ m : ℕ, 1 ≤ m ∧ 8 * (K + G) ≤ √m * b ∧ twinRate K m ≤ δ := by
  have h1 : ∀ᶠ m : ℕ in atTop, (8 * (K + G) / b) ^ 2 ≤ (m:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨m, h1, h2, h3⟩ := (h1.and ((eventually_ge_atTop 1).and
    ((twin_rate_small K).eventually (gt_mem_nhds hδ)))).exists
  refine ⟨m, h2, ?_, h3.le⟩
  exact (div_le_iff₀ hb).1 ((Real.le_sqrt (by positivity) (Nat.cast_nonneg m)).2 h1)

/-- The numbers fit. -/
lemma pair_fit {m : ℕ} {t d A A' K G b h : ℝ} (hm : 1 ≤ m) (ht : 0 < t) (hd : 0 < d)
    (hA : 0 < A) (hA' : 0 < A') (hK : 0 ≤ K) (hG : 0 < G) (hb : 0 < b) (hh : 0 < h)
    (h1 : A ^ 2 ≤ m * A' ^ 2) (h2 : A ≤ m * A') (h3 : 8 * (K + G) ≤ √m * b) :
    PairFit m t (A' ^ 2) (A' / d) K (A ^ 2) (K * (A / d)) (G * (A / d)) (b * (A' / d))
      (min 1 h / m * A ^ 2) ∧ min 1 h / m * A ^ 2 ≤ h * A' ^ 2 := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.2 hm
  have hmin : 0 < min 1 h := lt_min one_pos hh
  have key : min 1 h / m * A ^ 2 ≤ min 1 h * A' ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm', mul_assoc, mul_comm (A' ^ 2)]
    exact mul_le_mul_of_nonneg_left h1 hmin.le
  have hsq : A ≤ √m * A' := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hm'.le]
    exact h1
  refine ⟨⟨hm, ht, by positivity, by positivity, h1, ?_, ?_, by positivity, ?_⟩, ?_⟩
  · rw [mul_assoc, ← mul_div_assoc (m:ℝ)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hd.le) hK
  · have h4 : 8 * (K + G) * A ≤ m * b * A' := by
      calc 8 * (K + G) * A ≤ (√m * b) * (√m * A') :=
            mul_le_mul h3 hsq hA.le (by positivity)
        _ = (√m * √m) * b * A' := by ring
        _ = _ := by rw [Real.mul_self_sqrt hm'.le]
    rw [← add_mul, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  · exact key.trans (mul_le_of_le_one_left (by positivity) (min_le_left _ _))
  · exact key.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))

/-- **L:mix-a58.** -/
theorem closeLimitSupply : CloseLimitSupply.{v} := by
  intro hs hr hd hc hg K δ hK hδ
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hδ4 : 0 < δ / 4 := by positivity
  obtain ⟨_, -, hp⟩ := part_scale hs hr
  obtain ⟨N, t₂, hN, ht₂, hc⟩ := film_control hc hK0
  obtain ⟨G, hG, hf⟩ := film_floor hd (zero_lt_one.trans_le hK) hδ4
  obtain ⟨p, hp0, hcount⟩ := pair_count.{v} (show 0 < 4 * (K + N) by positivity)
  obtain ⟨h, b, t₃, hh, hb, ht₃, hg⟩ := hg (twinRadius (4 * (K + N))) p
    (by unfold twinRadius; linarith) hp0
  obtain ⟨m, hm, hm1, hm2⟩ := panel_number hK0 hG hb hδ4
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  obtain ⟨t₄, ht₄, hp⟩ := hp m hm'
  have hmin : 0 < min 1 h := lt_min one_pos hh
  refine ⟨min 1 h / m, max t₄ (max (m * t₂) (m * t₃)), by positivity,
    ht₄.trans (le_max_left _ _), fun S _ X t A ht hA a y => ?_⟩
  obtain ⟨g1, g2⟩ := max_le_iff.1 ht
  obtain ⟨g2, g3⟩ := max_le_iff.1 g2
  have ht1 : 1 ≤ t := ht₄.trans g1
  obtain ⟨A', hA', h1, h2, -⟩ := hp S X t A g1 hA
  obtain ⟨D⟩ := film_data X
  have := X.prob
  have hα := X.pos
  have hd0 : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hA0 : 0 < A := by linarith [hA.1]
  have hA0' : 0 < A' := by linarith [hA'.1]
  have hl2 : t₂ ≤ t / m := (le_div_iff₀' hm0).2 g2
  have hl3 : t₃ ≤ t / m := (le_div_iff₀' hm0).2 g3
  have hl : 0 < t / m := by linarith
  have hT : 0 < t / X.α := div_pos (by linarith) hα
  have eT : (m:ℝ) * (t / m / X.α) = t / X.α := by field_simp
  obtain ⟨fit, hnear⟩ := pair_fit hm (div_pos hl hα) hd0 hA0 hA0' hK0 hG hb hh h1 h2 hm1
  have hW : 0 ≤ K * A ^ 2 := by positivity
  have hw : 0 ≤ min 1 h / m * A ^ 2 := by positivity
  have base : ∀ E, ReadsPair (fun z => ∃ p q, Spaced D.data.v (-(t / X.α))
      (-(t / X.α) + t / X.α) (K * A ^ 2) (K * (A / X.d)) (min 1 h / m * A ^ 2) z.1 z.2 p q) E →
        (D.data.μ.prod D.data.μ).real E ≤ δ := by
    intro E hE
    have f1 := hf S X D t A ht1 hA (-(t / X.α))
    have f2 := hc S X D (t / m) A' (K * A ^ 2) m hl2 hA' hm (mul_le_mul_of_nonneg_left h1 hK0)
    have f3 := pair_records D.data (a := -(t / X.α)) (m := m) (h := h * A' ^ 2)
      (b := b * (A' / X.d)) (W := A' ^ 2) hK0 (div_pos hl hα)
      (hcount _ D.data _ _ (div_pos hl hα))
      (fun s y => by rw [D.law_eq]; exact hg S X (t / m) A' hl3 hA' s y)
    rw [← eT] at f1 hE f3
    refine (pair_failure D.data hK0 hN fit hnear D.quiet f1 f2 f3 hE).trans ?_
    linarith
  obtain ⟨E₀, hE₀, he₀⟩ := close_at_zero (δ := δ) hT hW hw D.spacing D.space base y
  obtain ⟨E, hE, -⟩ := close_at_zero (a := a) (δ := 1) (μ := D.data.μ) (v := D.data.v)
    (d := K * (A / X.d)) hT hW hw D.spacing D.space (fun _ _ => measureReal_le_one) y
  rw [D.speed] at hE₀ hE
  refine ⟨E, hE, le_trans (le_of_eq ?_) he₀⟩
  have hsup := D.data.support
  rw [← D.law_eq, D.data.transport hE.1, D.data.transport hE₀.1, D.law, D.read]
  rw [D.law, D.read] at hsup
  have h4 := event_shift D (t := t / X.α) (fun s Z => ClosePair (filmSpeed X) s (t / X.α) y
    (K * A ^ 2) (K * (A / X.d)) (min 1 h / m * A ^ 2) Z) (fun _ _ _ _ hF => pair_iff hF) a
    ⟨E₀, hE₀⟩
  refine (measureReal_congr ?_).trans (h4.trans (measureReal_congr ?_))
  · filter_upwards [hsup] with w hw using hE.2 _ hw.1
  · filter_upwards [hsup] with w hw using (hE₀.2 _ hw.1).symm

end TetrominoDeposition.Mix.Interior
