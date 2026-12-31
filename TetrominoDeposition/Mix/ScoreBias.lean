/-
Le Chen. The bias of the mean, with the midpoints counted by the
reachable interval. Book, Chapter 14, Step 3 of the proof of L:power-score.
-/
module

public import TetrominoDeposition.Mix.ScoreSticky
public import TetrominoDeposition.Cell.DeficitClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell Ages

section Physical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {u U θ : ℝ}

lemma radius_reach {n : Counts} (hn : good n) (b : Bits) (t : Time) (y : ℤ) :
    inputRadius (initialWindow t) y (n, marks b) ≤
      outward false n b 0 t y + outward true n b 0 t y := by
  let e := reachesOut (initialWindow t) y (n, marks b)
  have bound : ∀ k, e k → k ≤ outward false n b 0 t y + outward true n b 0 t y := by
    rintro _ (rfl | ⟨x, q, hk, h⟩)
    · exact Nat.zero_le _
    obtain ⟨a, ⟨cs, hr⟩, _⟩ := (probe_iff hn).mp h
    have := (reach_interval (b := b) hn (show (0 : Time) ≤ t from bot_le)).mp
      (canReach.of_route hr)
    rcases abs_cases (x - y) with q | q <;> omega
  have hs (k) : e k ↔ k ≤ extent e := by
    refine extent_spec (e := e) (.inl rfl) ?_ ?_
    · rintro i (h | ⟨x, q, hk, h⟩)
      · omega
      · exact .inr ⟨x, q, by omega, h⟩
    · exact ⟨_, fun h => (Nat.lt_succ_self _).not_ge (bound _ h)⟩
  exact bound _ ((hs _).mpr le_rfl)

/-- The distance to the farthest midpoint has mean at most 2αt. -/
lemma join_reach (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (z : ℤ) (t : Time) :
    (∫ ω, (joinRadius N (marks ∘ B) z t ω : ℝ) ∂P) ≤ 2 * (α * t) := by
  have hh := (split_records (cell_inputs h) t).2.comp
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      ((inputRadius_meas (initialWindow t) z).comp measurable_fst))
  have hi := (radius_mean (cell_inputs h) (initialWindow t) z).1
  have ho := (cellReach.2 α hα Ω P N B h).1 0 t bot_le z
  refine hh.integral_eq.trans_le ?_
  refine (integral_mono_ae hi ((ho false).2.1.add (ho true).2.1) ?_).trans_eq ?_
  · filter_upwards [search_event h.1] with ω hw
    simp only [Pi.add_apply]
    exact_mod_cast radius_reach hw.1 (B ω) t z
  · simp only [Pi.add_apply]
    rw [integral_add (ho false).2.1 (ho true).2.1, (ho false).2.2, (ho true).2.2]
    simp only [NNReal.coe_zero]
    ring

lemma doubling_moment (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ))
    (hu : √(α : ℝ) * |u| ≤ U) (hU : 0 ≤ U) (hθ : 0 ≤ θ)
    (hb : |θ| * (stickyGain U / √(α : ℝ)) ≤ 1 / 2) (t : Time) :
    let m := cellMean P N (marks ∘ B) u 0
    Real.exp (θ * (m (t + t) - 2 * m t)) ≤
      (2 * (2 * (α * t)) + 1) * Real.exp ((1 + stickyGain U ^ 2) * θ ^ 2 * t) := by
  intro m
  let c := Real.exp ((1 + stickyGain U ^ 2) * θ ^ 2 * t)
  have hi (j : ℤ) : Integrable (fun ω =>
      Real.exp (θ * incomingField N (marks ∘ B) u t ω j)) P :=
    score_exp_int (cell_inputs h) .output u j t θ
  have hf (j : ℤ) : Integrable (fun ω =>
      Real.exp (θ * (incomingField N (marks ∘ B) u t ω j - m t))) P ∧
      (∫ ω, Real.exp (θ * (incomingField N (marks ∘ B) u t ω j - m t)) ∂P) ≤ c := by
    have hz := score_moment h hα hu hU hb j t.coe_nonneg
    have hm : readMean P N B u (fun f => f j) t = m t := by
      refine (site_mean h u measurable_id j t).trans ?_
      simp only [readMean, scoreProfile, Real.toNNReal_coe, id]
      rfl
    rw [hm] at hz
    have hz' : (∫ ω, Real.exp (θ * incomingField N (marks ∘ B) u t ω j) ∂P) ≤
        Real.exp (θ * m t + (1 + stickyGain U ^ 2) * θ ^ 2 * t) := by
      simpa only [readMean, expRead, scoreProfile, Real.toNNReal_coe, incomingField] using hz
    simp only [mul_sub, Real.exp_sub]
    refine ⟨(hi j).div_const _, ?_⟩
    rw [integral_div, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    exact hz'.trans_eq (by rw [add_comm])
  have hj : (∫ ω, Real.exp (θ * (joinedGain N (marks ∘ B) u 0 t ω - m t)) ∂P) ≤
      (2 * (2 * (α * t)) + 1) * c := by
    refine random_box_exp (F := incomingField N (marks ∘ B) u t)
      (X := joinedGain N (marks ∘ B) u 0 t) (m := m t) (z := 0) hθ (Real.exp_pos _).le
      (fun j => (hf j).1) (fun j => (hf j).2) (joinRadius_meas h _ _)
      (joinRadius_mean h 0 t).1 (join_reach h hα 0 t) (joinRadius_indep h 0 u t)
      (join_exp_integrable h hθ u 0 t _) ?_
    filter_upwards [search_event h.1] with ω hw
    obtain ⟨x, hx, hb⟩ := score_midpoint hw.1 hw.2 ((marks ∘ B) ω) t u 0
    exact ⟨x, hx, sub_le_iff_le_add.mpr hb⟩
  obtain ⟨h₁, h₂⟩ := gain_mean h u 0 t
  have hb := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Eventually.of_forall fun _ => mem_univ _)
    ((h₁.sub (integrable_const (m t))).const_mul θ) (join_exp_integrable h hθ u 0 t _)
  simp only [Pi.sub_apply, integral_const_mul, integral_sub h₁ (integrable_const _), h₂,
    integral_const, probReal_univ, one_smul] at hb
  rw [show m (t + t) - 2 * m t = m (t + t) - m t - m t by ring]
  exact hb.trans hj

end Physical

variable {S : Type*} [MeasurableSpace S] {u U : ℝ}

lemma sticky_doubling (X : Diagram S) (hU : 0 ≤ U) (hu : |u| ≤ U) (s : Time) :
    X.mean ↑(s + s) u - 2 * X.mean s u ≤ 24 * (1 + stickyGain U) * biasScale s := by
  have ha := X.pos
  have hd := X.d_pos
  have hq : X.d ^ 2 = (X.α : ℝ) := Real.sq_sqrt ha.le
  have hD := zero_lt_one.trans_le (gain_pos hU)
  refine doubling_bound (by positivity) s fun θ h₀ hθ => ?_
  have hp : X.physical ↑(s + s) = X.physical s + X.physical s := by
    rw [Diagram.physical, Diagram.physical, NNReal.coe_add, add_div,
      Real.toNNReal_add (by positivity) (by positivity)]
  have hh := doubling_moment (θ := θ * X.d) X.clocks ha (scaled_slope X hu) hU
    (mul_nonneg h₀ hd.le) (by
      change |θ * X.d| * (stickyGain U / X.d) ≤ 1 / 2
      rw [abs_mul, abs_of_pos hd, abs_of_nonneg h₀]
      have := (le_div_iff₀ (by positivity : 0 < 2 * (1 + stickyGain U))).mp hθ
      calc θ * X.d * (stickyGain U / X.d) = θ * stickyGain U := by field_simp
        _ ≤ _ := by linarith) (X.physical s)
  have hc : (X.physical s : ℝ) = s / X.α :=
    Real.coe_toNNReal _ (div_nonneg s.coe_nonneg ha.le)
  have e₁ : θ * (X.mean ↑(s + s) u - 2 * X.mean s u) = θ * X.d *
      (cellMean X.law X.N (marks ∘ X.B) (u / X.d) 0 (X.physical s + X.physical s) -
        2 * cellMean X.law X.N (marks ∘ X.B) (u / X.d) 0 (X.physical s)) := by
    rw [ScoreSupply.mean_eq, ScoreSupply.mean_eq, ← hp, NNReal.coe_add]
    simp only [cellMean, ScoreSupply.avg, ScoreSupply.raw]
    ring
  rw [e₁]
  refine hh.trans ?_
  rw [hc]
  have e₂ : (X.α : ℝ) * (s / X.α) = s := mul_div_cancel₀ _ ha.ne'
  have e₃ : (1 + stickyGain U ^ 2) * (θ * X.d) ^ 2 * (s / X.α) =
      (1 + stickyGain U ^ 2) * θ ^ 2 * s := by
    rw [mul_pow, hq]; field_simp
  rw [e₂, e₃]
  have h₁ : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h₂ := mul_le_mul_of_nonneg_right h₁ s.coe_nonneg
  have h₃ := mul_nonneg hD.le (mul_nonneg (sq_nonneg θ) s.coe_nonneg)
  have h₄ : (0 : ℝ) ≤ s := s.coe_nonneg
  refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  linarith

lemma sticky_bias (X : Diagram S) (hU : 0 ≤ U) (hu : |u| ≤ U) {s : ℝ} (hs : 1 ≤ s) :
    s * X.speed u - X.mean s u ≤
      192 * (1 + stickyGain U) * √(s * Real.log (2 + s)) := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hD := zero_lt_one.trans_le (gain_pos hU)
  have hl := (ScoreSupply.speed X u).2.comp
    (NNReal.tendsto_coe_atTop.mpr (tendsto_id (α := Time)))
  have h := deficit_of_doubling (m := fun s : Time => X.mean s u)
    (C := 24 * (1 + stickyGain U)) (by positivity) (sticky_doubling X hU hu)
    (by rw [NNReal.coe_zero, ScoreSupply.mean_eq, ScoreSupply.avg_zero]; simp) hl ⟨s, hs0⟩
  change s * X.speed u - X.mean s u ≤ _ * √((1 + s) * Real.log (2 + s)) at h
  have hg : 0 ≤ Real.log (2 + s) := Real.log_nonneg (by linarith)
  have hb : √((1 + s) * Real.log (2 + s)) ≤ 2 * √(s * Real.log (2 + s)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  refine h.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring))

/-- **Unit F1, first statement.** -/
theorem uniformScore.{v} : UniformScore.{v} := by
  intro U hU
  have hD := zero_lt_one.trans_le (gain_pos hU)
  refine ⟨192 * (1 + stickyGain U), by positivity, ?_⟩
  intro S _ X D
  refine ⟨fun u s y _ => sticky_bond X u s y, fun u hu => ⟨?_, ?_, ?_, ?_, ?_⟩, sticky_speed X⟩
  · exact fun r s hr hrs => sticky_mean X hu hr hrs
  · exact fun s θ hs hθ y => sticky_moment X hU hu hs hθ y
  · exact (ScoreSupply.speed X u).2
  · exact (ScoreSupply.speed X u).1
  · exact fun s hs => sticky_bias X hU hu hs

end TetrominoDeposition.Mix
