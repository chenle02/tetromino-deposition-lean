/-
Le Chen. The gain probabilities of the flat height satisfy the hypotheses of the abstract
rate: two stretches concatenate (follow the later stretch to its starting site, then use the
independence of the earlier one), every gain has positive probability, and a small loss is
likely over long times. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerRateLimit
public import TetrominoDeposition.Cell.PowerRateTarget
public import TetrominoDeposition.Cell.ComparisonLaw
public import TetrominoDeposition.Cell.LaterWindow
public import TetrominoDeposition.Cell.RealDeviation
public import TetrominoDeposition.Cell.AnchorScore
public import TetrominoDeposition.Cell.RealMeanBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell.Rate

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- An event of a variable read at a site picked by an independent variable:
if the event has the same probability at every site, the pick does not
matter. -/
lemma pick_prob {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {L : Ω → E × ℤ}
    {Y : Ω → F} (mL : AEMeasurable L P) (mY : AEMeasurable Y P) (hi : IndepFun L Y P)
    {A : Set E} (hA : MeasurableSet A) {G : ℤ → Set F} (hG : ∀ i, MeasurableSet (G i))
    {c : ℝ≥0∞} (hc : ∀ i, P (Y ⁻¹' G i) = c) :
    P {ω | (L ω).1 ∈ A ∧ Y ω ∈ G (L ω).2} = P {ω | (L ω).1 ∈ A} * c := by
  have e1 : {ω | (L ω).1 ∈ A ∧ Y ω ∈ G (L ω).2} =
      ⋃ i : ℤ, L ⁻¹' (A ×ˢ {i}) ∩ Y ⁻¹' G i := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_prod,
      mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(L ω).2, ⟨h1, rfl⟩, h2⟩
    · rintro ⟨i, ⟨h1, rfl⟩, h2⟩
      exact ⟨h1, h2⟩
  have e2 : {ω | (L ω).1 ∈ A} = ⋃ i : ℤ, L ⁻¹' (A ×ˢ {i}) := by
    ext ω
    simp
  have mS : ∀ i : ℤ, MeasurableSet (A ×ˢ ({i} : Set ℤ)) := fun i =>
    hA.prod (measurableSet_singleton i)
  have dj : ∀ i j : ℤ, i ≠ j → Disjoint (L ⁻¹' (A ×ˢ {i})) (L ⁻¹' (A ×ˢ {j})) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω h1 h2 => hij (h1.2.symm.trans h2.2)
  rw [e1, e2,
    measure_iUnion₀ (fun i j hij =>
      ((dj i j hij).mono inter_subset_left inter_subset_left).aedisjoint)
      (fun i => (mL.nullMeasurable (mS i)).inter (mY.nullMeasurable (hG i))),
    measure_iUnion₀ (fun i j hij => (dj i j hij).aedisjoint)
      (fun i => mL.nullMeasurable (mS i)), ← ENNReal.tsum_mul_right]
  refine tsum_congr fun i => ?_
  rw [hi.measure_inter_preimage_eq_mul _ _ (mS i) (hG i), hc]

variable {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]

/-- Two stretches concatenate: the score over s + t is at least the score of
the later stretch plus the score of the earlier one into its starting site. -/
lemma score_cat (h : Inputs μ P N B) (u : ℝ) (s t : Time) (c₁ c₂ : ℝ) :
    P {ω | c₁ ≤ scoreFromZero N B .output u 0 s ω} *
        P {ω | c₂ ≤ scoreFromZero N B .output u 0 t ω} ≤
      P {ω | c₁ + c₂ ≤ scoreFromZero N B .output u 0 (s + t) ω} := by
  let X := sampleScores N B
  let f := observe .output u t 0
  have mf : Measurable f := observe_meas .output u t 0
  obtain ⟨hi, hd⟩ := field_split h s
  let L : Ω → ℝ × ℤ := f ∘ laterScores s ∘ X
  let Y : Ω → ScoreField := beforeScores s ∘ X
  let G : ℤ → Set ScoreField := fun i => {x | c₁ ≤ (x i (initialWindow s) .output u).1}
  have hG : ∀ i, MeasurableSet (G i) := fun i =>
    measurableSet_le measurable_const (observe_meas .output u s i).fst
  have eY : ∀ (i : ℤ) (ω : Ω), Y ω i (initialWindow s) .output u =
      X ω i (initialWindow s) .output u := by
    intro i ω
    simp [Y, beforeScores, historyField, earlierScores, initialWindow]
  have hc : ∀ i, P (Y ⁻¹' G i) = P {ω | c₁ ≤ scoreFromZero N B .output u 0 s ω} := by
    intro i
    have e : Y ⁻¹' G i = {ω | c₁ ≤ scoreFromZero N B .output u i s ω} := by
      ext ω
      simp only [G, mem_preimage, mem_ofPred_eq, eY]
      rfl
    rw [e]
    exact (same_score h .output u s i).measure_mem_eq measurableSet_Ici
  have hL : P {ω | (L ω).1 ∈ Ici c₂} = P {ω | c₂ ≤ scoreFromZero N B .output u 0 t ω} :=
    (hd.comp mf.fst).measure_mem_eq measurableSet_Ici
  have key := pick_prob (mf.comp_aemeasurable hd.aemeasurable_fst)
    ((before_meas s).comp_aemeasurable hd.aemeasurable_snd) (hi.symm.comp mf measurable_id)
    (measurableSet_Ici (a := c₂)) hG hc
  rw [mul_comm, ← hL, ← key]
  refine measure_mono_ae ?_
  filter_upwards [search_event h.1] with ω hω hmem
  have j := join_gain hω.1 hω.2 (B ω) 0 s t 0 .output u
  simp only [later_zero, zero_add] at j
  have h2 : c₁ ≤ (X ω (L ω).2 (initialWindow s) .output u).1 := by
    have h3 : c₁ ≤ (Y ω (L ω).2 (initialWindow s) .output u).1 := hmem.2
    rw [eY] at h3
    exact h3
  exact (add_le_add h2 hmem.1).trans ((add_comm _ _).le.trans j)

section clocks

variable {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits}

/-- The gain event in terms of the score from zero. -/
lemma gain_eq (h : MarkedClocks α P N B) (b : ℝ) (m : ℕ) :
    gainProb P N B b m = P.real {ω | (velocity P N (marks ∘ B) 0 + b) * m ≤
      scoreFromZero N (marks ∘ B) .output 0 0 (m : Time) ω} := by
  refine measureReal_congr ?_
  filter_upwards [search_event h.1] with ω hω
  have e : flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) (m : Time) 0 =
      scoreFromZero N (marks ∘ B) .output 0 0 (m : Time) ω := by
    have a := affine_height hω.1 (marks (B ω)) (m : Time) 0 0
    simp only [Int.cast_zero, mul_zero, sub_zero] at a
    exact a
  rw [e]

/-- The gain probabilities of the flat height, for every real gain, satisfy
the hypotheses of the abstract rate. -/
theorem gains (h : MarkedClocks α P N B) : Gains (fun b m => gainProb P N B b m) where
  le_one b m := measureReal_le_one
  anti b b' m hb := measureReal_mono (fun ω (hω : (velocity P N (marks ∘ B) 0 + b') * (m : ℝ) ≤
      flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) (m : Time) 0) =>
    show (velocity P N (marks ∘ B) 0 + b) * (m : ℝ) ≤ _ from
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)) hω)
    (measure_ne_top _ _)
  pos := by
    intro b m hm
    rw [gain_eq h]
    obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈(velocity P N (marks ∘ B) 0 + b) * m⌉₊ := ⟨_, rfl⟩
    have hlaw := h.1.2.2.2.2 0 0 (m : Time) bot_le
    have hp : 0 < P.real {ω | N ω 0 (m : Time) - N ω 0 0 = K} := by
      have e : P {ω | N ω 0 (m : Time) - N ω 0 0 = K} = poissonMeasure ((m : Time) - 0) {K} := by
        rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
          (measurableSet_singleton K)]
        rfl
      rw [measureReal_def, e]
      exact poissonMeasure_real_singleton_pos K (by simpa using (show 0 < m by omega))
    refine hp.trans_le (real_event_le ?_)
    filter_upwards [search_event h.1, h.1.2.1] with ω hω hreg hmem
    have a := anchor_score hω.1 hω.2 (marks (B ω)) .output 0 (m : Time) 0
    have hN : N ω 0 (m : Time) = K := by
      have h0 := (hreg 0).1
      have hK' : N ω 0 (m : Time) - N ω 0 0 = K := hmem
      omega
    have hKr : (K : ℝ) ≤ (N ω 0 (m : Time) : ℝ) := by exact_mod_cast hN.ge
    exact (hK ▸ Nat.le_ceil _).trans (hKr.trans a)
  cat := by
    intro b b' m m' hm hm'
    simp only [gain_eq h]
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have hmr' : (0 : ℝ) < m' := by exact_mod_cast hm'
    have hc := score_cat (cell_inputs h) 0 (m : Time) (m' : Time)
      ((velocity P N (marks ∘ B) 0 + b) * m) ((velocity P N (marks ∘ B) 0 + b') * m')
    have e : (velocity P N (marks ∘ B) 0 + b) * m + (velocity P N (marks ∘ B) 0 + b') * m' =
        (velocity P N (marks ∘ B) 0 + (b * m + b' * m') / (m + m')) * ((m + m' : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    have ht : (m : Time) + m' = ((m + m' : ℕ) : Time) := by push_cast; rfl
    rw [e, ht] at hc
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hc
  ord := by
    intro e he
    obtain ⟨C, c, hC, hc, hd⟩ := lower_deviation (cell_inputs h) .output 0 e he
    have ht : Tendsto (fun m : ℕ => C * Real.exp (-c * (m : ℝ))) atTop (𝓝 (C * 0)) := by
      refine Tendsto.const_mul C ?_
      have t := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
      refine t.congr fun m => ?_
      simp [neg_mul]
    filter_upwards [ht.eventually_lt_const (by simp : C * 0 < 1 / 2), eventually_ge_atTop 1]
      with m hm h1
    rw [gain_eq h]
    have hmr : (0 : ℝ) < m := by exact_mod_cast h1
    have hb := hd 0 (m : Time) (by exact_mod_cast h1)
    simp only [NNReal.coe_natCast] at hb
    have cover : (1 : ℝ) ≤ P.real {ω | (velocity P N (marks ∘ B) 0 + -e) * m ≤
        scoreFromZero N (marks ∘ B) .output 0 0 (m : Time) ω} +
        P.real {ω | scoreFromZero N (marks ∘ B) .output 0 0 (m : Time) ω / (m : ℝ) <
          lineSpeed P N (marks ∘ B) .output 0 - e} := by
      refine le_trans ?_ (measureReal_union_le _ _)
      rw [← probReal_univ (μ := P)]
      refine measureReal_mono (fun ω _ => ?_) (measure_ne_top _ _)
      by_cases hω : scoreFromZero N (marks ∘ B) .output 0 0 (m : Time) ω / (m : ℝ) <
          lineSpeed P N (marks ∘ B) .output 0 - e
      · exact Or.inr hω
      · refine Or.inl ?_
        rw [not_lt, le_div_iff₀ hmr] at hω
        change (lineSpeed P N (marks ∘ B) .output 0 + -e) * m ≤ _
        linarith
    linarith

end clocks

end TetrominoDeposition.Cell.Rate
