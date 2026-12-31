/-
Le Chen. T:goe-flat, step 7: paths are cut and joined at a real time, and the
rewards from one site fall linearly in the displacement, at every other site at once. So an
optimal path crosses an intermediate time in a compact set. Book, L:goe-compact, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.CandidateTarget
public import TetrominoDeposition.Goe.CompactScale
import TetrominoDeposition.Goe.CandidateStrip
import TetrominoDeposition.Goe.CompactPath
import TetrominoDeposition.Goe.CompactSlab
import TetrominoDeposition.Shells.Variables.PathCost
import TetrominoDeposition.Shells.Variables.PathMatch
import TetrominoDeposition.Shells.Intervals.Extend

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe

open Cell (AxisZ)
open Shells
open Shells.Variables

/-! ### Cutting and joining -/

variable {X : AxisZ}

/-- A path is cut at an intermediate time. -/
lemma rewards_cut (hc : Cutting X) {s r t q : ℝ} {i j : ℤ} (h1 : s ≤ r) (h2 : r ≤ t)
    (hq : q ∈ cutRewards X s t i j) :
    ∃ w : ℤ, ∃ q₁ ∈ cutRewards X s r i w, ∃ q₂ ∈ cutRewards X r t w j, q = q₁ + q₂ := by
  obtain ⟨p, ⟨⟨hv, hf, hl⟩, hs, he⟩, rfl⟩ := hq
  have m : p.On none (before (-r)) :=
    ⟨.inl rfl, by rw [hf]; exact Intervals.before_le (by rw [time_before]; linarith),
      by rw [hl]; exact Intervals.before_le (by rw [time_before]; linarith)⟩
  have e1 := cut_endpoints hc hv (on_first hv) m m.2.1
  have e2 := cut_endpoints hc hv m (on_last hv) m.2.2
  rw [at_first hv, hs] at e1
  rw [show p.site p.last = i from he] at e2
  have k := cost_split hc hv m 0
  simp only [History.cost, zero_mul, zero_sub] at k
  refine ⟨p.site (before (-r)), _, ⟨p.restrict (before (-r)) p.last, ?_, rfl⟩, _,
    ⟨p.restrict p.first (before (-r)), ?_, rfl⟩, ?_⟩
  · exact ⟨⟨e2.1.1, e2.1.2.1, e2.1.2.2.trans hl⟩, e2.2⟩
  · exact ⟨⟨e1.1.1, e1.1.2.1.trans hf, e1.1.2.2⟩, e1.2⟩
  · change (p.reward : ℝ) = _
    linarith

/-- Two paths are joined at an intermediate time. -/
lemma rewards_join (hc : Cutting X) {s r t q₁ q₂ : ℝ} {i w j : ℤ}
    (h1 : q₁ ∈ cutRewards X s r i w) (h2 : q₂ ∈ cutRewards X r t w j) :
    q₁ + q₂ ∈ cutRewards X s t i j := by
  obtain ⟨p, hp, rfl⟩ := h1
  obtain ⟨p', hp', rfl⟩ := h2
  refine ⟨p'.join p, join_endpoints hc hp' hp, ?_⟩
  have k := cost_join (p := p') (q := p) 0 (by rw [hp'.1.2.2, hp.1.2.1])
  simp only [History.cost, zero_mul, zero_sub] at k
  change ((p'.join p).reward : ℝ) = p.reward + p'.reward
  linarith

/-! ### The upper bound at all sites -/

/-- The upper bound of the cost comparison, with a dual that grows linearly. -/
lemma reward_far {S : Scales} {F : Shape} {c C y u L T s t R b q : ℝ} {k : ℕ} {i j : ℤ}
    (H : Interior.CostComparison S c F (1 / 8) C k (-t) T y u X) (hT : t - s = T) (h0 : 0 < T)
    (hC : 0 ≤ C) (hF : 1 ≤ F.C) (h1 : S.t₀ ≤ T) (hR : 0 < R) (hb : 0 < b)
    (hB0 : 0 < S.B T) (hB : S.B T ≤ b * R)
    (hA0 : 0 ≤ Interior.allowance S T y u T j i) (hA : Interior.allowance S T y u T j i ≤ L)
    (lin : ∀ x, S.W T ≤ |x| → S.B T * (|x| / S.W T) / F.C ≤ F.Φ T x) (nn : ∀ x, 0 ≤ F.Φ T x)
    (hq : q ∈ cutRewards X s t i j) :
    q - c * T ≤ b * (1 + C * L ^ k) * R - 7 / 8 / (F.C * b) * (|(i : ℝ) - j| / R) := by
  obtain ⟨p, hp, rfl⟩ := hq
  have lo := (H (before (-t)) (before (-s)) (.inl rfl) (.inl rfl)
    (by rw [time_before]) (by rw [time_before]; linarith)
    (by rw [time_before, time_before]; linarith) j i).1 p hp
  rw [time_before, time_before, show -s - -t = T by linarith, cost_of_ends hp, hT] at lo
  have eB : S.errB T = S.B T := by rw [Scales.errB, max_eq_right h1]
  rw [eB] at lo
  have pw : Interior.allowance S T y u T j i ^ k ≤ L ^ k := pow_le_pow_left₀ hA0 hA k
  have p0 : 0 ≤ L ^ k := (pow_nonneg hA0 k).trans pw
  have F0 : 0 < F.C := one_pos.trans_le hF
  have eW : S.W T = S.B T ^ 2 := rfl
  have dual : (|(i : ℝ) - j| / S.B T - S.B T) / F.C ≤ F.Φ T (i - j) := by
    rcases le_total (S.W T) |(i : ℝ) - j| with h | h
    · refine le_trans ?_ (lin _ h)
      refine div_le_div_of_nonneg_right ?_ F0.le
      have : S.B T * (|(i : ℝ) - j| / S.W T) = |(i : ℝ) - j| / S.B T := by
        rw [eW]; field_simp
      linarith
    · refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ F0.le) (nn _)
      rw [sub_nonpos, div_le_iff₀ hB0, ← pow_two, ← eW]
      exact h
  have e1 : |(i : ℝ) - j| / (b * R) ≤ |(i : ℝ) - j| / S.B T :=
    div_le_div_of_nonneg_left (abs_nonneg _) hB0 hB
  have e2 : (|(i : ℝ) - j| / (b * R) - b * R) / F.C ≤ F.Φ T (i - j) :=
    (div_le_div_of_nonneg_right (by linarith) F0.le).trans dual
  have e3 : C * S.B T * Interior.allowance S T y u T j i ^ k ≤ C * (b * R) * L ^ k := by
    gcongr
  have e4 : b * R / F.C ≤ b * R := div_le_self (by positivity) hF
  have e5 : (|(i : ℝ) - j| / (b * R) - b * R) / F.C =
      1 / (F.C * b) * (|(i : ℝ) - j| / R) - b * R / F.C := by field_simp
  have e6 : 7 / 8 / (F.C * b) * (|(i : ℝ) - j| / R) =
      7 / 8 * (1 / (F.C * b) * (|(i : ℝ) - j| / R)) := by ring
  have e7 : 0 < b * R := by positivity
  rw [e5] at e2
  rw [e6]
  change (p.reward : ℝ) - _ ≤ _
  linarith

/-! ### The event -/

variable {T : Type} [MeasurableSpace T] {μ : Measure T}
  [IsProbabilityMeasure μ] {α : unitInterval} {N : T → ℤ → ℝ≥0 → ℕ} {A : T → ℤ × ℕ → Bool}
  {v : ℝ → ℝ} {n : ℕ → ℝ}

/-- On one event the rewards between one site and all other sites fall linearly in the
displacement. The probability of the complement does not depend on the site or the scale. -/
theorem rewards_confined (hα : 0 < (α : ℝ)) (hv : Mix.PhysicalSpeed.{0} α v)
    (hm : MarkedClocks α μ N A) (hl : Tendsto n atTop atTop) {s t : ℝ} (hst : s < t) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ u : ℝ, 1 ≤ u → ∃ D : ℝ, ∀ z : ℕ → ℤ, ∃ G : ℕ → Set (T × T),
      (∀ᶠ m in atTop, (μ.prod μ) (G m)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-u))) ∧
      ∀ᶠ m in atTop, ∀ w ∈ G m, ∀ i j : ℤ, i = z m ∨ j = z m →
        ∀ q ∈ cutRewards (wholeAxis N A w) (n m * s) (n m * t) i j,
          (q - v 0 * n m * (t - s)) / n m ^ (1 / 3 : ℝ) ≤
            D - b * |(i : ℝ) / n m ^ (2 / 3 : ℝ) - j / n m ^ (2 / 3 : ℝ)| := by
  obtain ⟨S, ph, ⟨B₀, -, hcosts⟩, -, hcube⟩ := slabInputs α hα v hv T μ N A hm
  obtain ⟨b₁, b₂, t₁, hb₁, hb₂, hscale⟩ := scale_root ph.pos hcube
  obtain ⟨F, C₀, k, hF, hC₀, -, hcost⟩ := hcosts (1 / 8) ⟨by norm_num, by norm_num⟩
  have hh : 0 < t - s := sub_pos.2 hst
  set h := t - s with hhd
  have rh := root_pos hh
  have FC : 0 < F.C := one_pos.trans_le hF.C_ge
  have b0 : 0 < b₂ := one_pos.trans_le hb₂
  have nh : Tendsto (fun m => n m * h) atTop atTop := hl.atTop_mul_const hh
  refine ⟨7 / 8 / (F.C * b₂) / root h, C₀, by positivity, by linarith, fun u hu =>
    ⟨b₂ * (1 + C₀ * ((6 + 2 / b₁ ^ 2) * u) ^ k) * root h, fun z =>
    ⟨fun m => {w | Interior.CostComparison S (v 0) F (1 / 8) C₀ k (-(n m * t)) (n m * h)
      ((z m : ℤ) : ℝ) u (wholeAxis N A w)}, ?_, ?_⟩⟩⟩
  · filter_upwards [nh.eventually_ge_atTop S.t₀] with m h1
    have := hcost (n m * h) h1 (-(n m * t)) (z m) u hu
    rwa [Measure.real, ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
      at this
  · filter_upwards [hl.eventually_gt_atTop 0, nh.eventually_ge_atTop S.t₀,
      nh.eventually_ge_atTop t₁, nh.eventually_ge_atTop 1, nh.eventually hF.linear]
      with m n0 g1 g2 g3 g4 w hw i j hij q hq
    have ρ0 : 0 < root (n m) := root_pos n0
    have T0 : 0 < n m * h := mul_pos n0 hh
    obtain ⟨B1, B2⟩ := hscale _ g2
    have near {l : ℤ} (hl : l = z m) : |(l : ℝ) - z m| ≤ 2 * root (n m * h) ^ 2 := by
      rw [hl, sub_self, abs_zero]; positivity
    obtain ⟨A0, A1⟩ := allowance_le (i := i) (j := j) hu g3 g1 hb₁ B1 (hij.imp near near)
    have key := reward_far (s := n m * s) (t := n m * t) hw (by rw [hhd]; ring) T0 (by linarith)
      hF.C_ge g1 (root_pos T0) b0 (ph.pos _ T0) B2 A0 A1 g4 (fun x => hF.nonneg _ x T0.le) hq
    rw [root_mul n0.le hh.le] at key
    rw [root_sq n0.le, ← sub_div, abs_div, abs_of_pos (pow_pos ρ0 2)]
    change _ / root (n m) ≤ _
    rw [div_le_iff₀ ρ0]
    have e : (b₂ * (1 + C₀ * ((6 + 2 / b₁ ^ 2) * u) ^ k) * root h -
        7 / 8 / (F.C * b₂) / root h * (|(i : ℝ) - j| / root (n m) ^ 2)) * root (n m) =
        b₂ * (1 + C₀ * ((6 + 2 / b₁ ^ 2) * u) ^ k) * (root (n m) * root h) -
          7 / 8 / (F.C * b₂) * (|(i : ℝ) - j| / (root (n m) * root h)) := by
      generalize 7 / 8 / (F.C * b₂) = a
      field_simp
    rw [e]
    linarith

end TetrominoDeposition.Goe
