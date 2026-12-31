/-
Le Chen. L:mix-rate, first assertions: the chances of a gain in sticky time
satisfy the hypotheses of the abstract rate, at every fraction. In physical time the event of the
gain b over m units is a gain √α b over the duration m/α.
-/
module

public import TetrominoDeposition.Mix.ReturnTarget
public import TetrominoDeposition.Ages.SpeedInputSpread
public import TetrominoDeposition.Ages.SlabCut
public import TetrominoDeposition.Cell.PowerRateGains
public import TetrominoDeposition.Cell.PowerRateLimit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.FastPathRate

open Graphical Cell
open Cell.Rate (Gains costOf rateOf score_cat)
open Ages (Diagram)
open Ages.SpeedInputProof (score_eq d_pos')

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The speed of the flat start in physical time. -/
def flatSpeed : ℝ := velocity X.law X.N (marks ∘ X.B) 0

lemma d_sq : X.d ^ 2 = (X.α : ℝ) := Real.sq_sqrt X.pos.le

/-- The physical duration of m units. -/
lemma time_pos {m : ℕ} (hm : 1 ≤ m) : 0 < (X.physical m : ℝ) := by
  have h1 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (X.physical m : ℝ) = m / (X.α : ℝ) := Real.coe_toNNReal _ (div_nonneg h1.le X.pos.le)
  rw [h2]
  exact div_pos h1 X.pos

lemma time_eq (m : ℕ) : (X.physical m : ℝ) = m / (X.α : ℝ) :=
  Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg m) X.pos.le)

lemma time_add (m m' : ℕ) : X.physical ((m + m' : ℕ) : ℝ) = X.physical m + X.physical m' := by
  push_cast
  exact X.physical_add (Nat.cast_nonneg m) (Nat.cast_nonneg m')

/-- The gain event in physical time. -/
lemma gain_eq (b : ℝ) (m : ℕ) :
    gainChance X b m = X.law.real {ω | (flatSpeed X + X.d * b) * (X.physical m : ℝ) ≤
      scoreFromZero X.N (marks ∘ X.B) .output 0 0 (X.physical m) ω} := by
  have hd : 0 < X.d := d_pos' X
  have ha : (0 : ℝ) < X.α := X.pos
  unfold gainChance
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  rw [score_eq X, zero_div, Diagram.speed, zero_div, time_eq]
  have e : (velocity X.law X.N (marks ∘ X.B) 0 / X.d - X.drift + b) * (m : ℝ) + X.drift * m =
      X.d * ((flatSpeed X + X.d * b) * (m / (X.α : ℝ))) := by
    rw [← d_sq X, flatSpeed]
    field_simp
    ring
  rw [le_sub_iff_add_le, e]
  exact mul_le_mul_iff_right₀ hd

/-- **The chances of a gain satisfy the hypotheses of the abstract rate.** -/
theorem gains : Gains (gainChance X) where
  le_one b m := measureReal_le_one
  anti b b' m hb := measureReal_mono (fun ω (hω : (X.speed 0 + b') * (m : ℝ) ≤ _) =>
    show (X.speed 0 + b) * (m : ℝ) ≤ _ from
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)) hω)
    (measure_ne_top _ _)
  pos := by
    intro b m hm
    have h := X.clocks
    let T := X.physical m
    have hT : 0 < T := by exact_mod_cast time_pos X hm
    rw [gain_eq]
    let K : ℕ := ⌈(flatSpeed X + X.d * b) * (T : ℝ)⌉₊
    have hlaw := h.1.2.2.2.2 0 0 T bot_le
    have hp : 0 < X.law.real {ω | X.N ω 0 T - X.N ω 0 0 = K} := by
      have e : X.law {ω | X.N ω 0 T - X.N ω 0 0 = K} = poissonMeasure (T - 0) {K} := by
        rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
          (measurableSet_singleton K)]
        rfl
      rw [measureReal_def, e]
      exact poissonMeasure_real_singleton_pos K (by simpa using hT)
    refine hp.trans_le (real_event_le ?_)
    filter_upwards [search_event h.1, h.1.2.1] with ω hω hreg hmem
    have a := anchor_score hω.1 hω.2 (marks (X.B ω)) .output 0 T 0
    have hN : X.N ω 0 T = K := by
      have h0 := (hreg 0).1
      have hK' : X.N ω 0 T - X.N ω 0 0 = K := hmem
      omega
    have hKr : (K : ℝ) ≤ (X.N ω 0 T : ℝ) := by exact_mod_cast hN.ge
    exact (Nat.le_ceil _).trans (hKr.trans a)
  cat := by
    intro b b' m m' hm hm'
    simp only [gain_eq]
    have hc := score_cat (cell_inputs X.clocks) 0 (X.physical m) (X.physical m')
      ((flatSpeed X + X.d * b) * X.physical m) ((flatSpeed X + X.d * b') * X.physical m')
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have hmr' : (0 : ℝ) < m' := by exact_mod_cast hm'
    have ha : (0 : ℝ) < X.α := X.pos
    have e : (flatSpeed X + X.d * b) * X.physical m + (flatSpeed X + X.d * b') * X.physical m' =
        (flatSpeed X + X.d * ((b * m + b' * m') / (m + m'))) *
          X.physical ((m + m' : ℕ) : ℝ) := by
      rw [time_eq, time_eq, time_eq]
      push_cast
      field_simp
      ring
    rw [e, ← time_add] at hc
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hc
  ord := by
    intro e he
    have h := X.clocks
    have hd : 0 < X.d := d_pos' X
    have ha : (0 : ℝ) < X.α := X.pos
    obtain ⟨C, c, hC, hc, hb⟩ := lower_deviation (cell_inputs h) .output 0 (X.d * e)
      (mul_pos hd he)
    have ht : Tendsto (fun m : ℕ => C * Real.exp (-c * (m / (X.α : ℝ)))) atTop (𝓝 (C * 0)) := by
      refine Tendsto.const_mul C ?_
      have t := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos hc ha))
      refine t.congr fun m => ?_
      simp only [Function.comp_apply]
      congr 1
      ring
    filter_upwards [ht.eventually_lt_const (by simp : C * 0 < 1 / 2), eventually_ge_atTop 1]
      with m hm h1
    rw [gain_eq]
    let T := X.physical m
    have hT : 0 < (T : ℝ) := time_pos X h1
    have hT1 : 1 ≤ T := by
      rw [← NNReal.coe_le_coe, NNReal.coe_one, time_eq, le_div_iff₀ ha, one_mul]
      exact X.α.property.2.trans (by exact_mod_cast h1)
    have hb' := hb 0 T hT1
    rw [show (T : ℝ) = m / (X.α : ℝ) from time_eq X m] at hb'
    have cover : (1 : ℝ) ≤ X.law.real {ω | (flatSpeed X + X.d * -e) * T ≤
        scoreFromZero X.N (marks ∘ X.B) .output 0 0 T ω} +
        X.law.real {ω | scoreFromZero X.N (marks ∘ X.B) .output 0 0 T ω / (m / (X.α : ℝ)) <
          lineSpeed X.law X.N (marks ∘ X.B) .output 0 - X.d * e} := by
      refine le_trans ?_ (measureReal_union_le _ _)
      rw [← probReal_univ (μ := X.law)]
      refine measureReal_mono (fun ω _ => ?_) (measure_ne_top _ _)
      rw [← time_eq]
      by_cases hω : scoreFromZero X.N (marks ∘ X.B) .output 0 0 T ω / (T : ℝ) <
          lineSpeed X.law X.N (marks ∘ X.B) .output 0 - X.d * e
      · exact Or.inr hω
      · refine Or.inl ?_
        rw [not_lt, le_div_iff₀ hT] at hω
        change (lineSpeed X.law X.N (marks ∘ X.B) .output 0 + X.d * -e) * T ≤ _
        linarith
    linarith

/-- The rate of the statement is the abstract rate. -/
lemma rate_eq (b : ℝ) : stickyRate X b = rateOf (gainChance X) b := by
  have e : (fun m : ℕ => costOf (gainChance X) b m) '' {m | 1 ≤ m} =
      range fun m : ℕ => gainCost X b (m + 1) := by
    ext x
    constructor
    · rintro ⟨m, hm, rfl⟩
      refine ⟨m - 1, ?_⟩
      have : m - 1 + 1 = m := Nat.sub_add_cancel hm
      simp only [this, gainCost, costOf, neg_div]
    · rintro ⟨m, rfl⟩
      exact ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), by simp only [gainCost, costOf, neg_div]⟩
  rw [rateOf, e]
  rfl

/-- **The first assertions of L:mix-rate.** -/
theorem rate_basics :
    (∀ b : ℝ, 0 < b → (∀ m : ℕ, 1 ≤ m → 0 < gainChance X b m) ∧
      Tendsto (gainCost X b) atTop (𝓝 (stickyRate X b))) ∧
    stickyRate X 0 = 0 ∧ MonotoneOn (stickyRate X) (Ici 0) ∧
    ConvexOn ℝ (Ici 0) (stickyRate X) := by
  have G := gains X
  have e : stickyRate X = rateOf (gainChance X) := funext (rate_eq X)
  rw [e]
  refine ⟨fun b _ => ⟨G.pos b, ?_⟩, G.rate_zero, G.rate_mono.monotoneOn _,
    G.rate_convex.subset (subset_univ _) (convex_Ici 0)⟩
  refine (G.limit b).2.congr fun m => ?_
  simp only [gainCost, costOf, neg_div]

end TetrominoDeposition.Mix.FastPathRate
