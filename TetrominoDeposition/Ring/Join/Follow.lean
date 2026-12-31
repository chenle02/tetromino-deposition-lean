/-
Le Chen. Joins, stage J1: the one-step bound of following a target. Book, Chapter 16
(E:tt-follow): an increment with mean at most -c/2 and a bounded exponential moment of its
absolute value, added to a nonnegative distance D, has exponential moment at most (1 - cλ/4)
e^{λD} + K.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecificLimits.Basic
public import TetrominoDeposition.Ring.Join.Coins
public import TetrominoDeposition.Cell.OneCellLaw
public import TetrominoDeposition.Cell.RestartInputs
public import TetrominoDeposition.Cell.PrefixMarks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace TetrominoDeposition.Ring.Join

open Graphical

/-- Taylor's inequality for the exponential, valid on the whole line. -/
lemma exp_le_taylor (y : ℝ) : exp y ≤ 1 + y + 2 * y ^ 2 * exp |y| := by
  have h1 : 1 ≤ exp |y| := one_le_exp (abs_nonneg y)
  have hy : exp y ≤ exp |y| := exp_le_exp.mpr (le_abs_self y)
  rcases le_or_gt |y| 1 with h | h
  · have k := (abs_le.mp (abs_exp_sub_one_sub_id_le h)).2
    nlinarith [sq_nonneg y]
  · have hs : |y| < y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
    nlinarith [neg_abs_le y, sq_nonneg y]

/-- The square is dominated by the exponential at rate κ/2. -/
lemma sq_le_exp (κ : ℝ) (hκ : 0 < κ) (x : ℝ) : x ^ 2 ≤ 8 / κ ^ 2 * exp (κ * |x| / 2) := by
  have k := quadratic_le_exp_of_nonneg (x := κ * |x| / 2) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_abs x, abs_nonneg x, mul_pos hκ hκ]

/-- The pointwise form: for 0 < λ ≤ κ/2, the exponential at λ is at most the
linear part plus a multiple of the exponential moment at κ. -/
lemma exp_le_linear (κ : ℝ) (hκ : 0 < κ) {l : ℝ} (hl : 0 < l) (hlk : l ≤ κ / 2) (x : ℝ) :
    exp (l * x) ≤ 1 + l * x + 16 * l ^ 2 / κ ^ 2 * exp (κ * |x|) := by
  have t := exp_le_taylor (l * x)
  have e1 : exp |l * x| ≤ exp (κ * |x| / 2) := by
    rw [abs_mul, abs_of_pos hl]
    exact exp_le_exp.mpr (by nlinarith [abs_nonneg x])
  have e2 : exp (κ * |x| / 2) * exp (κ * |x| / 2) = exp (κ * |x|) := by
    rw [← exp_add]; ring_nf
  have s := sq_le_exp κ hκ x
  have p : (l * x) ^ 2 * exp |l * x| ≤ l ^ 2 * (8 / κ ^ 2 * exp (κ * |x|)) := by
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
    calc x ^ 2 * exp |l * x| ≤ (8 / κ ^ 2 * exp (κ * |x| / 2)) * exp (κ * |x| / 2) :=
          mul_le_mul s e1 (exp_pos _).le (by positivity)
      _ = 8 / κ ^ 2 * exp (κ * |x|) := by rw [mul_assoc, e2]
  have : 2 * (l * x) ^ 2 * exp |l * x| ≤ 16 * l ^ 2 / κ ^ 2 * exp (κ * |x|) := by
    have := mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ) ≤ 2)
    calc 2 * (l * x) ^ 2 * exp |l * x| = 2 * ((l * x) ^ 2 * exp |l * x|) := by ring
      _ ≤ 2 * (l ^ 2 * (8 / κ ^ 2 * exp (κ * |x|))) := this
      _ = 16 * l ^ 2 / κ ^ 2 * exp (κ * |x|) := by ring
  linarith

/-- E:tt-follow, one step, in the units of the scale. The distance D is
nonnegative; the signed increment X has mean at most -c/2 and exponential moment
of |X| at rate κ at most K. For small λ the new absolute distance has exponential
moment at most (1 - cλ/4) e^{λD} + K. -/
lemma follow_step {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {X : S → ℝ} {c κ K l D : ℝ} (hκ : 0 < κ) (hX : AEMeasurable X μ)
    (hE : Integrable (fun s => exp (κ * |X s|)) μ) (hK : ∫ s, exp (κ * |X s|) ∂μ ≤ K)
    (hm : ∫ s, X s ∂μ ≤ -c / 2) (hl : 0 < l) (hlk : l ≤ κ / 2)
    (hlc : l ≤ c * κ ^ 2 / (64 * K)) (hD : 0 ≤ D) :
    Integrable (fun s => exp (l * |D + X s|)) μ ∧
      ∫ s, exp (l * |D + X s|) ∂μ ≤ (1 - c * l / 4) * exp (l * D) + K := by
  have hK1 : 1 ≤ K := by
    have := integral_mono (integrable_const (1:ℝ)) hE fun s => one_le_exp (by positivity)
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at this
    linarith
  have hXm := hX.aestronglyMeasurable
  have hXi : Integrable X μ := by
    refine Integrable.mono' (hE.div_const κ) hXm (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, le_div_iff₀ hκ]
    linarith [add_one_le_exp (κ * |X s|), mul_comm κ |X s|]
  have hlx : ∀ x : ℝ, l * x ≤ κ * |x| ∧ -(l * x) ≤ κ * |x| := fun x => by
    constructor <;> nlinarith [le_abs_self x, neg_abs_le x, abs_nonneg x]
  have hA : Integrable (fun s => exp (l * X s)) μ :=
    Integrable.mono' hE ((continuous_exp.comp (continuous_const.mul continuous_id)
      ).comp_aestronglyMeasurable hXm) (ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_exp.mpr (hlx (X s)).1)
  have hB : Integrable (fun s => exp (-(l * X s))) μ :=
    Integrable.mono' hE ((continuous_exp.comp (continuous_const.mul continuous_id).neg
      ).comp_aestronglyMeasurable hXm) (ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_exp.mpr (hlx (X s)).2)
  have hpt : ∀ s, exp (l * |D + X s|) ≤ exp (l * D) * exp (l * X s) + exp (-(l * X s)) := by
    intro s
    have a := (exp_pos (l * D)).le
    have b := exp_pos (l * X s)
    have b' := exp_pos (-(l * X s))
    rcases abs_cases (D + X s) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · rw [mul_add, exp_add]; linarith [mul_pos (exp_pos (l * D)) b]
    · have : exp (l * -(D + X s)) ≤ exp (-(l * X s)) :=
        exp_le_exp.mpr (by nlinarith)
      nlinarith [mul_pos (exp_pos (l * D)) b]
  have hR : Integrable (fun s => exp (l * D) * exp (l * X s) + exp (-(l * X s))) μ :=
    (hA.const_mul _).add hB
  have hf : Integrable (fun s => exp (l * |D + X s|)) μ :=
    Integrable.mono' hR ((by fun_prop : Continuous fun x : ℝ => exp (l * |D + x|)
      ).comp_aestronglyMeasurable hXm) (ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hpt s)
  refine ⟨hf, ?_⟩
  have hL : Integrable (fun s => 1 + l * X s + 16 * l ^ 2 / κ ^ 2 * exp (κ * |X s|)) μ :=
    ((integrable_const 1).add (hXi.const_mul l)).add (hE.const_mul _)
  have iA : ∫ s, exp (l * X s) ∂μ ≤ 1 - c * l / 4 := by
    have h1 := integral_mono hA hL fun s => exp_le_linear κ hκ hl hlk (X s)
    have i0 : Integrable (fun s => l * X s) μ := hXi.const_mul l
    have i1 : Integrable (fun s => 1 + l * X s) μ := (integrable_const 1).add i0
    have i2 : Integrable (fun s => 16 * l ^ 2 / κ ^ 2 * exp (κ * |X s|)) μ := hE.const_mul _
    rw [integral_add i1 i2, integral_add (integrable_const 1) i0, integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    have hk : 64 * K * l ≤ c * κ ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at hlc; linarith
    have q : 16 * l ^ 2 / κ ^ 2 * K ≤ c * l / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have r : 16 * l ^ 2 / κ ^ 2 * ∫ s, exp (κ * |X s|) ∂μ ≤ 16 * l ^ 2 / κ ^ 2 * K :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    nlinarith
  have iB : ∫ s, exp (-(l * X s)) ∂μ ≤ K :=
    (integral_mono hB hE fun s => exp_le_exp.mpr (hlx (X s)).2).trans hK
  calc ∫ s, exp (l * |D + X s|) ∂μ
      ≤ ∫ s, (exp (l * D) * exp (l * X s) + exp (-(l * X s))) ∂μ := integral_mono hf hR hpt
    _ = exp (l * D) * ∫ s, exp (l * X s) ∂μ + ∫ s, exp (-(l * X s)) ∂μ := by
        rw [integral_add (hA.const_mul _) hB, integral_const_mul]
    _ ≤ (1 - c * l / 4) * exp (l * D) + K := by
        nlinarith [mul_le_mul_of_nonneg_left iA (exp_pos (l * D)).le]

/-- E:tt-follow, one step, conditionally. The past Y and the interval data Z are
independent; the new distance is |D(Y) + Φ(Y,Z)|, and for every past value the increment
Φ(y,·) satisfies the hypotheses of `follow_step` under the law of Z. Stated with lower
integrals, so no integrability of the past is needed. -/
lemma follow_cond {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → A} {Z : Ω → B}
    (hY : Measurable Y) (hZ : Measurable Z) (hI : IndepFun Y Z P)
    {D : A → ℝ} (hDm : Measurable D) (hD : ∀ y, 0 ≤ D y)
    {Φ : A × B → ℝ} (hΦ : Measurable Φ) {c κ K l : ℝ} (hκ : 0 < κ)
    (hE : ∀ y, Integrable (fun z => exp (κ * |Φ (y, z)|)) (P.map Z))
    (hK : ∀ y, ∫ z, exp (κ * |Φ (y, z)|) ∂(P.map Z) ≤ K)
    (hm : ∀ y, ∫ z, Φ (y, z) ∂(P.map Z) ≤ -c / 2)
    (hl : 0 < l) (hlk : l ≤ κ / 2) (hlc : l ≤ c * κ ^ 2 / (64 * K)) :
    ∫⁻ ω, ENNReal.ofReal (exp (l * |D (Y ω) + Φ (Y ω, Z ω)|)) ∂P ≤
      ENNReal.ofReal (1 - c * l / 4) * ∫⁻ ω, ENNReal.ofReal (exp (l * D (Y ω))) ∂P +
        ENNReal.ofReal K := by
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hmap : P.map (fun ω => (Y ω, Z ω)) = (P.map Y).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).mp hI
  set g : A × B → ℝ≥0∞ := fun p => ENNReal.ofReal (exp (l * |D p.1 + Φ p|)) with hgdef
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (measurable_exp.comp
    (measurable_const.mul (continuous_abs.measurable.comp ((hDm.comp measurable_fst).add hΦ))))
  have hh : Measurable fun y => ENNReal.ofReal (exp (l * D y)) :=
    ENNReal.measurable_ofReal.comp (measurable_exp.comp (measurable_const.mul hDm))
  have inner : ∀ y, ∫⁻ z, g (y, z) ∂(P.map Z) ≤
      ENNReal.ofReal (1 - c * l / 4) * ENNReal.ofReal (exp (l * D y)) + ENNReal.ofReal K := by
    intro y
    obtain ⟨hi, hb⟩ := follow_step (μ := P.map Z) (X := fun z => Φ (y, z)) hκ
      (hΦ.comp measurable_prodMk_left).aemeasurable (hE y) (hK y) (hm y) hl hlk hlc (hD y)
    rw [hgdef]
    dsimp only
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)]
    calc ENNReal.ofReal (∫ z, exp (l * |D y + Φ (y, z)|) ∂(P.map Z))
        ≤ ENNReal.ofReal ((1 - c * l / 4) * exp (l * D y) + K) := ENNReal.ofReal_le_ofReal hb
      _ ≤ ENNReal.ofReal ((1 - c * l / 4) * exp (l * D y)) + ENNReal.ofReal K :=
          ENNReal.ofReal_add_le
      _ = _ := by rw [ENNReal.ofReal_mul' (exp_pos _).le]
  calc ∫⁻ ω, ENNReal.ofReal (exp (l * |D (Y ω) + Φ (Y ω, Z ω)|)) ∂P
      = ∫⁻ p, g p ∂(P.map (fun ω => (Y ω, Z ω))) := (lintegral_map hg (hY.prodMk hZ)).symm
    _ = ∫⁻ y, ∫⁻ z, g (y, z) ∂(P.map Z) ∂(P.map Y) := by
        rw [hmap, lintegral_prod _ hg.aemeasurable]
    _ ≤ ∫⁻ y, (ENNReal.ofReal (1 - c * l / 4) * ENNReal.ofReal (exp (l * D y)) +
          ENNReal.ofReal K) ∂(P.map Y) := lintegral_mono inner
    _ = ENNReal.ofReal (1 - c * l / 4) * ∫⁻ y, ENNReal.ofReal (exp (l * D y)) ∂(P.map Y) +
          ENNReal.ofReal K := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hh, lintegral_const,
          measure_univ, mul_one]
    _ = _ := by rw [lintegral_map hh hY]

/-- Iterating the one-step inequality: m intervals give ρ^m times the start plus
the geometric sum of the constant. -/
lemma iterate_bound {a : ℕ → ℝ≥0∞} {ρ K : ℝ≥0∞} (h : ∀ k, a (k + 1) ≤ ρ * a k + K) (m : ℕ) :
    a m ≤ ρ ^ m * a 0 + K * (1 - ρ)⁻¹ := by
  have key : ∀ m, a m ≤ ρ ^ m * a 0 + K * ∑ i ∈ Finset.range m, ρ ^ i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc a (m + 1) ≤ ρ * a m + K := h m
        _ ≤ ρ * (ρ ^ m * a 0 + K * ∑ i ∈ Finset.range m, ρ ^ i) + K := by gcongr
        _ = ρ ^ (m + 1) * a 0 + K * ∑ i ∈ Finset.range (m + 1), ρ ^ i := by
            rw [Finset.sum_range_succ']
            simp_rw [pow_succ' ρ, ← Finset.mul_sum]
            ring
  calc a m ≤ ρ ^ m * a 0 + K * ∑ i ∈ Finset.range m, ρ ^ i := key m
    _ ≤ ρ ^ m * a 0 + K * (1 - ρ)⁻¹ := by
        gcongr
        rw [← ENNReal.tsum_geometric]
        exact sum_le_tsum _

/-- Two finite measures on (α × γ) × (β × δ) that agree on products of four sets
are equal (the four-factor form of `Measure.ext_prod₃`). -/
lemma ext_prod₄ {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ ν : Measure ((α × γ) × (β × δ))}
    [IsFiniteMeasure μ]
    (h : ∀ {s : Set α} {t : Set β} {u : Set γ} {w : Set δ}, MeasurableSet s →
      MeasurableSet t → MeasurableSet u → MeasurableSet w →
      μ ((s ×ˢ u) ×ˢ (t ×ˢ w)) = ν ((s ×ˢ u) ×ˢ (t ×ˢ w))) : μ = ν := by
  ext S hS
  have h_univ : μ univ = ν univ := by
    simp_rw [← univ_prod_univ]
    exact h .univ .univ .univ .univ
  have : IsFiniteMeasure ν := ⟨by simp [← h_univ]⟩
  let C₁ := image2 (· ×ˢ ·) { s : Set α | MeasurableSet s } { u : Set γ | MeasurableSet u }
  let C₂ := image2 (· ×ˢ ·) { t : Set β | MeasurableSet t } { w : Set δ | MeasurableSet w }
  let C := image2 (· ×ˢ ·) C₁ C₂
  refine MeasurableSpace.induction_on_inter (s := C) ?_ ?_ (by simp) ?_ ?_ ?_ S hS
  · exact (generateFrom_eq_prod (C := C₁) (D := C₂) generateFrom_prod generateFrom_prod
      (isCountablySpanning_measurableSet.prod isCountablySpanning_measurableSet)
      (isCountablySpanning_measurableSet.prod isCountablySpanning_measurableSet)).symm
  · exact isPiSystem_prod.prod isPiSystem_prod
  · rintro - ⟨-, ⟨s, hs, u, hu, rfl⟩, -, ⟨t, ht, w, hw, rfl⟩, rfl⟩
    exact h hs ht hu hw
  · intro t ht h
    simp_rw [measure_compl ht (measure_ne_top _ _), h, h_univ]
  · intro f h_disj hf h_eq
    simp_rw [measure_iUnion h_disj hf, h_eq]

/-- Regrouping independent pieces: if (A,B) ⊥ (C,D), A ⊥ B and C ⊥ D, then
(A,C) ⊥ (B,D). Used with A, B the two sides of a cut and C, D disjoint coins. -/
lemma indep_regroup {Ω α β γ δ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {A : Ω → α} {B : Ω → β} {C : Ω → γ} {D : Ω → δ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) (hD : Measurable D)
    (h : IndepFun (fun ω => (A ω, B ω)) (fun ω => (C ω, D ω)) P)
    (hAB : IndepFun A B P) (hCD : IndepFun C D P) :
    IndepFun (fun ω => (A ω, C ω)) (fun ω => (B ω, D ω)) P := by
  have hAC : IndepFun A C P := h.comp measurable_fst measurable_fst
  have hBD : IndepFun B D P := h.comp measurable_snd measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hC).aemeasurable
    (hB.prodMk hD).aemeasurable]
  refine ext_prod₄ fun {s t u w} hs ht hu hw => ?_
  rw [Measure.map_apply ((hA.prodMk hC).prodMk (hB.prodMk hD))
      ((hs.prod hu).prod (ht.prod hw)), Measure.prod_prod,
    Measure.map_apply (hA.prodMk hC) (hs.prod hu), Measure.map_apply (hB.prodMk hD) (ht.prod hw)]
  have e1 : (fun ω => ((A ω, C ω), (B ω, D ω))) ⁻¹' ((s ×ˢ u) ×ˢ (t ×ˢ w)) =
      (fun ω => (A ω, B ω)) ⁻¹' (s ×ˢ t) ∩ (fun ω => (C ω, D ω)) ⁻¹' (u ×ˢ w) := by
    ext ω; simp only [mem_preimage, mem_prod, mem_inter_iff]; tauto
  have e2 : (fun ω => (A ω, C ω)) ⁻¹' (s ×ˢ u) = A ⁻¹' s ∩ C ⁻¹' u := rfl
  have e3 : (fun ω => (B ω, D ω)) ⁻¹' (t ×ˢ w) = B ⁻¹' t ∩ D ⁻¹' w := rfl
  have e4 : (fun ω => (A ω, B ω)) ⁻¹' (s ×ˢ t) = A ⁻¹' s ∩ B ⁻¹' t := rfl
  have e5 : (fun ω => (C ω, D ω)) ⁻¹' (u ×ˢ w) = C ⁻¹' u ∩ D ⁻¹' w := rfl
  rw [e1, h.measure_inter_preimage_eq_mul _ _ (hs.prod ht) (hu.prod hw), e2, e3, e4, e5,
    hAB.measure_inter_preimage_eq_mul _ _ hs ht, hCD.measure_inter_preimage_eq_mul _ _ hu hw,
    hAC.measure_inter_preimage_eq_mul _ _ hs hu, hBD.measure_inter_preimage_eq_mul _ _ ht hw]
  ring

/-- Two restarts compose on monotone counts. -/
lemma resume_resume {a d : Time} {z : Cell.Catalogue} (hz : ∀ i, Monotone (z.1 i)) :
    Cell.resumeAt d (Cell.resumeAt a z) = Cell.resumeAt (a + d) z := by
  obtain ⟨n, b⟩ := z
  simp only [Cell.resumeAt]
  have h1 : ∀ i (t : Time), n i a ≤ n i (a + t) := fun i t => hz i le_self_add
  have h2 : ∀ i (t : Time), n i (a + d) ≤ n i (a + d + t) := fun i t => hz i le_self_add
  refine Prod.ext ?_ ?_
  · funext i t
    simp only [← add_assoc]
    have := h1 i d; have := h1 i (d + t); have := h2 i t
    rw [← add_assoc] at *
    omega
  · funext p
    simp only
    congr 2
    have := h1 p.1 d
    omega

/-- `iterate_bound` with the one-step inequality only for the first m steps. -/
lemma iterate_bound_le {a : ℕ → ℝ≥0∞} {ρ K : ℝ≥0∞} {m : ℕ}
    (h : ∀ k < m, a (k + 1) ≤ ρ * a k + K) : a m ≤ ρ ^ m * a 0 + K * (1 - ρ)⁻¹ := by
  have key : ∀ n ≤ m, a n ≤ ρ ^ n * a 0 + K * ∑ i ∈ Finset.range n, ρ ^ i := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      calc a (n + 1) ≤ ρ * a n + K := h n (by omega)
        _ ≤ ρ * (ρ ^ n * a 0 + K * ∑ i ∈ Finset.range n, ρ ^ i) + K := by gcongr; exact ih (by omega)
        _ = ρ ^ (n + 1) * a 0 + K * ∑ i ∈ Finset.range (n + 1), ρ ^ i := by
            rw [Finset.sum_range_succ']
            simp_rw [pow_succ' ρ, ← Finset.mul_sum]
            ring
  calc a m ≤ ρ ^ m * a 0 + K * ∑ i ∈ Finset.range m, ρ ^ i := key m le_rfl
    _ ≤ ρ ^ m * a 0 + K * (1 - ρ)⁻¹ := by
        gcongr
        rw [← ENNReal.tsum_geometric]
        exact sum_le_tsum _

/-- The multiplicative form of `follow_cond`, for the cost: an independent
increment G(y,·) with exponential moment at most C for every past value. -/
lemma cost_cond {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → A} {Z : Ω → B}
    (hY : Measurable Y) (hZ : Measurable Z) (hI : IndepFun Y Z P)
    {S : A → ℝ} (hS : Measurable S) {G : A × B → ℝ} (hG : Measurable G) {C : ℝ}
    (hC : ∀ y, ∫⁻ z, ENNReal.ofReal (exp (G (y, z))) ∂(P.map Z) ≤ ENNReal.ofReal C) :
    ∫⁻ ω, ENNReal.ofReal (exp (S (Y ω) + G (Y ω, Z ω))) ∂P ≤
      ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal (exp (S (Y ω))) ∂P := by
  have hmap : P.map (fun ω => (Y ω, Z ω)) = (P.map Y).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).mp hI
  have hg : Measurable fun p : A × B => ENNReal.ofReal (exp (S p.1 + G p)) :=
    ENNReal.measurable_ofReal.comp (measurable_exp.comp ((hS.comp measurable_fst).add hG))
  have hh : Measurable fun y => ENNReal.ofReal (exp (S y)) :=
    ENNReal.measurable_ofReal.comp (measurable_exp.comp hS)
  have hGm : ∀ y, Measurable fun z => ENNReal.ofReal (exp (G (y, z))) := fun y =>
    ENNReal.measurable_ofReal.comp (measurable_exp.comp (hG.comp measurable_prodMk_left))
  calc ∫⁻ ω, ENNReal.ofReal (exp (S (Y ω) + G (Y ω, Z ω))) ∂P
      = ∫⁻ p, ENNReal.ofReal (exp (S p.1 + G p)) ∂(P.map (fun ω => (Y ω, Z ω))) :=
        (lintegral_map hg (hY.prodMk hZ)).symm
    _ = ∫⁻ y, ∫⁻ z, ENNReal.ofReal (exp (S y + G (y, z))) ∂(P.map Z) ∂(P.map Y) := by
        rw [hmap, lintegral_prod _ hg.aemeasurable]
    _ = ∫⁻ y, ENNReal.ofReal (exp (S y)) * ∫⁻ z, ENNReal.ofReal (exp (G (y, z))) ∂(P.map Z)
          ∂(P.map Y) := by
        congr 1; funext y
        rw [← lintegral_const_mul _ (hGm y)]
        congr 1; funext z
        rw [exp_add, ENNReal.ofReal_mul (exp_pos _).le]
    _ ≤ ∫⁻ y, ENNReal.ofReal (exp (S y)) * ENNReal.ofReal C ∂(P.map Y) :=
        lintegral_mono fun y => by gcongr; exact hC y
    _ = ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal (exp (S (Y ω))) ∂P := by
        rw [lintegral_mul_const _ hh, lintegral_map hh hY, mul_comm]

/-! ### The walk following a target, on the clocks -/

section Walk

open Cell

/-- Pairs with a common independent coordinate have equal laws when the first
coordinates do. -/
lemma ident_pair {Ω E G : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace G]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → E} {U : Ω → G}
    (hf : Measurable f) (hg : Measurable g) (hU : Measurable U)
    (h : IdentDistrib f g P P) (hfU : IndepFun f U P) (hgU : IndepFun g U P) :
    IdentDistrib (fun ω => (f ω, U ω)) (fun ω => (g ω, U ω)) P P := by
  refine ⟨(hf.prodMk hU).aemeasurable, (hg.prodMk hU).aemeasurable, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hU.aemeasurable).mp hfU,
    (indepFun_iff_map_prod_eq_prod_map_map hg.aemeasurable hU.aemeasurable).mp hgU, h.map_eq]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- The record read by `Directions`: counts and cell marks. -/
def record (N : Ω → Counts) (M : Ω → Bits) (ω : Ω) : Catalogue := (N ω, marks (M ω))

omit [IsProbabilityMeasure P] in
lemma record_meas (h : MarkedClocks α P N M) : Measurable (record N M) :=
  h.1.1.prodMk (marks_meas.comp h.2.1)

/-- The record seen from the site p has the law of the record. -/
lemma record_shift_law (h : MarkedClocks α P N M) (p : ℤ) :
    IdentDistrib (fun ω => shiftCat p (record N M ω)) (record N M) P P :=
  (input_law (shifted_inputs h p) h).comp (measurable_fst.prodMk (marks_meas.comp measurable_snd))

/-- The data of an interval: the record restarted at a and seen from p, with an
independent coin, has the law of the record with that coin. -/
lemma data_law (h : MarkedClocks α P N M) {U : Ω → ℝ} (hU : Measurable U)
    (hI : IndepFun (fun ω => (N ω, M ω)) U P) (p : ℤ) (a : Time) :
    IdentDistrib (fun ω => (shiftCat p (resumeAt a (record N M ω)), U ω))
      (fun ω => (record N M ω, U ω)) P P := by
  have hr := record_meas h
  have mg : Measurable fun x : Counts × Bits => (x.1, marks x.2) :=
    measurable_fst.prodMk (marks_meas.comp measurable_snd)
  have mf : Measurable fun ω => shiftCat p (resumeAt a (record N M ω)) :=
    (shiftCat_meas p).comp ((resume_meas a).comp hr)
  have law : IdentDistrib (fun ω => shiftCat p (resumeAt a (record N M ω))) (record N M) P P :=
    (((cut_inputs (cell_inputs h) a).2).comp (shiftCat_meas p)).trans (record_shift_law h p)
  refine ident_pair mf hr hU law ?_ ?_
  · exact hI.comp ((shiftCat_meas p).comp ((resume_meas a).comp mg)) measurable_id
  · exact hI.comp mg measurable_id

variable (F : Bool → Catalogue × ℝ → ℤ × ℤ) (y : ℕ → ℝ) (x₀ : ℤ) (L : ℝ) (g : ℕ → Time)

/-- The choice at step k from the site p: sign towards the target y k, record
restarted at the bottom g k of the interval and seen from p, coin θ. -/
def stepOut (k : ℕ) (p : ℤ) (c : Catalogue) (θ : ℝ) : ℤ × ℤ :=
  F (decide ((p : ℝ) ≤ y k)) (resumeAt (g k) (shiftCat p c), θ)

/-- The walk from the output x₀, built top-down: position and accumulated cost
(L - Q)_+ after k intervals. -/
def walk : ℕ → Catalogue × (ℕ → ℝ) → ℤ × ℝ
  | 0, _ => (x₀, 0)
  | k + 1, w =>
    let o := stepOut F y g k (walk k w).1 w.1 (w.2 k)
    ((walk k w).1 + o.1, (walk k w).2 + max 0 (L - o.2))

variable {F y x₀ L g}

lemma stepOut_meas (hF : ∀ τ, Measurable (F τ)) (k : ℕ) :
    Measurable fun q : (Catalogue × ℝ) × ℤ => stepOut F y g k q.2 q.1.1 q.1.2 :=
  measurable_from_prod_countable_left fun p => by
    simp only [stepOut]
    have m1 : Measurable fun x : Catalogue × ℝ => (resumeAt (g k) (shiftCat p x.1), x.2) :=
      ((resume_meas (g k)).comp ((shiftCat_meas p).comp measurable_fst)).prodMk measurable_snd
    exact (hF (decide ((p : ℝ) ≤ y k))).comp m1

lemma walk_meas (hF : ∀ τ, Measurable (F τ)) (k : ℕ) : Measurable (walk F y x₀ L g k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have ho : Measurable fun w : Catalogue × (ℕ → ℝ) => stepOut F y g k (walk F y x₀ L g k w).1
        w.1 (w.2 k) :=
      (stepOut_meas hF k).comp ((measurable_fst.prodMk ((measurable_pi_apply k).comp
        measurable_snd)).prodMk ih.fst)
    have h1 : Measurable fun q : ℤ × ℤ => q.1 + q.2 := measurable_of_countable _
    have h2 : Measurable fun q : ℤ => max 0 (L - q) := measurable_of_countable _
    exact (h1.comp (ih.fst.prodMk ho.fst)).prodMk (ih.snd.add (h2.comp ho.snd))

/-- Restart: when the interval bottoms are a + g' j, the first steps of the walk
read only the record restarted at a. -/
lemma walk_restart {g' : ℕ → Time} {a : Time} {k : ℕ} (hg : ∀ j < k, g j = a + g' j)
    {z : Catalogue} (hz : ∀ i, Monotone (z.1 i)) (u : ℕ → ℝ) :
    ∀ j ≤ k, walk F y x₀ L g j (z, u) = walk F y x₀ L g' j (resumeAt a z, u) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have e := ih (by omega)
    have hz' : ∀ i, Monotone ((shiftCat (walk F y x₀ L g' j (resumeAt a z, u)).1 z).1 i) :=
      fun i => hz _
    simp only [walk, stepOut, e, hg j (by omega), ← resume_resume hz', shiftCat_resume]

/-- The coins after the first k are not read by the first k steps. -/
def mask (k : ℕ) (u : ℕ → ℝ) : ℕ → ℝ := fun i => if i < k then u i else 0

lemma mask_meas (k : ℕ) : Measurable (mask k) :=
  Measurable.of_eval fun i => by
    by_cases h : i < k
    · simp only [mask, h, ite_true]; exact measurable_pi_apply i
    · simp only [mask, h, ite_false]; exact measurable_const

lemma walk_mask {k : ℕ} (z : Catalogue) (u : ℕ → ℝ) :
    ∀ j ≤ k, walk F y x₀ L g j (z, u) = walk F y x₀ L g j (z, mask k u) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have e := ih (by omega)
    have hm : mask k u j = u j := by simp [mask, show j < k by omega]
    simp only [walk, e, hm]

/-- The choice of step k from a fixed site p has the law of the choice F at the
output 0 with the same coin (`data_law`). -/
lemma stepOut_law (h : MarkedClocks α P N M) (hF : ∀ τ, Measurable (F τ)) {U : Ω → ℝ}
    (hU : Measurable U) (hI : IndepFun (fun ω => (N ω, M ω)) U P) (k : ℕ) (p : ℤ)
    (φ : ℤ × ℤ → ℝ) :
    (Integrable (fun ω => φ (stepOut F y g k p (record N M ω) (U ω))) P ↔
      Integrable (fun ω => φ (F (decide ((p : ℝ) ≤ y k)) (record N M ω, U ω))) P) ∧
    ∫ ω, φ (stepOut F y g k p (record N M ω) (U ω)) ∂P =
      ∫ ω, φ (F (decide ((p : ℝ) ≤ y k)) (record N M ω, U ω)) ∂P := by
  have I := (data_law h hU hI p (g k)).comp ((measurable_of_countable φ).comp (hF (decide ((p : ℝ) ≤ y k))))
  exact ⟨I.integrable_iff, I.integral_eq⟩

omit [IsProbabilityMeasure P] in
/-- The first k coins are independent of coin k. -/
lemma mask_indep {U : ℕ → Ω → ℝ} (hUm : ∀ k, Measurable (U k)) (hUi : iIndepFun U P) (k : ℕ) :
    IndepFun (fun ω => mask k (fun i => U i ω)) (U k) P := by
  have hI := hUi.indepFun_finset (Finset.range k) {k} (by simp) hUm
  have m1 : Measurable fun v : (Finset.range k) → ℝ =>
      (fun i => if hi : i < k then v ⟨i, Finset.mem_range.mpr hi⟩ else 0 : ℕ → ℝ) :=
    Measurable.of_eval fun i => by
      by_cases hi : i < k
      · simp only [hi, dite_true]; exact measurable_pi_apply _
      · simp only [hi, dite_false]; exact measurable_const
  have m2 : Measurable fun v : ({k} : Finset ℕ) → ℝ => v ⟨k, Finset.mem_singleton_self k⟩ :=
    measurable_pi_apply _
  convert hI.comp m1 m2 using 1
  · funext ω
    funext i
    by_cases hi : i < k <;> simp [mask, hi]
  · rfl

/-- The past at the cut a (record above a, first k coins) is independent of the data below a
(record cut at a, coin k): `cut_inputs` and the coins. -/
lemma past_data_indep (h : MarkedClocks α P N M) {U : ℕ → Ω → ℝ} (hUm : ∀ k, Measurable (U k))
    (hUi : iIndepFun U P) (hXU : IndepFun (fun ω => (N ω, M ω)) (fun ω k => U k ω) P)
    (a : Time) (k : ℕ) :
    IndepFun (fun ω => (resumeAt a (record N M ω), mask k (fun i => U i ω)))
      (fun ω => (atCut a (record N M ω), U k ω)) P := by
  have hr := record_meas h
  have mg : Measurable fun x : Counts × Bits => (x.1, marks x.2) :=
    measurable_fst.prodMk (marks_meas.comp measurable_snd)
  have hV : Measurable fun ω k => U k ω := Measurable.of_eval hUm
  refine indep_regroup ((resume_meas a).comp hr) ((atCut_meas a).comp hr)
    ((mask_meas k).comp hV) (hUm k) ?_ ?_ (mask_indep hUm hUi k)
  · exact hXU.comp (((resume_meas a).comp mg).prodMk ((atCut_meas a).comp mg))
      ((mask_meas k).prodMk (measurable_pi_apply k))
  · exact ((cut_inputs (cell_inputs h) a).1).symm

/-- The new distance from the old one, in units W, with the sign towards the
old target. -/
lemma abs_step {W : ℝ} (hW : 0 < W) (y₀ y₁ p o : ℝ) :
    |y₁ - (p + o)| / W = |(|y₀ - p| / W) +
      ((if decide (p ≤ y₀) then (1:ℝ) else -1) * (y₁ - y₀) -
        (if decide (p ≤ y₀) then (1:ℝ) else -1) * o) / W| := by
  rw [← add_div, abs_div, abs_of_pos hW]
  congr 1
  by_cases hp : p ≤ y₀
  · simp only [hp, decide_true, ite_true, one_mul, abs_of_nonneg (sub_nonneg.mpr hp)]
    congr 1; ring
  · simp only [hp, decide_false, Bool.false_eq_true, ite_false,
      abs_of_neg (sub_neg.mpr (lt_of_not_ge hp))]
    rw [← abs_neg]; congr 1; ring

/-- The increment of step k from a fixed site p, through the data below the cut
g k + l: mean at most -c/2 and exponential moment at rate c at most e^{c²/2} C. -/
lemma increment_facts (h : MarkedClocks α P N M) (hF : ∀ τ, Measurable (F τ)) {l : Time}
    (hcut : ∀ τ x x' θ, atCut l x = atCut l x' → F τ (x, θ) = F τ (x', θ))
    {U : Ω → ℝ} (hU : Measurable U) (hI : IndepFun (fun ω => (N ω, M ω)) U P) (k : ℕ) (p : ℤ)
    {c C W : ℝ} (hW : 0 < W)
    (hD : Integrable (fun ω => ((F (decide ((p : ℝ) ≤ y k)) (record N M ω, U ω)).1 : ℝ)) P ∧
      c * W ≤ (if decide ((p : ℝ) ≤ y k) then (1:ℝ) else -1) *
        ∫ ω, ((F (decide ((p : ℝ) ≤ y k)) (record N M ω, U ω)).1 : ℝ) ∂P ∧
      Integrable (fun ω => exp (c * (|((F (decide ((p : ℝ) ≤ y k)) (record N M ω, U ω)).1 : ℝ)|
        / W))) P ∧
      ∫ ω, exp (c * (|((F (decide ((p : ℝ) ≤ y k)) (record N M ω, U ω)).1 : ℝ)| / W)) ∂P ≤ C)
    (hc : 0 ≤ c) (hy : |y (k + 1) - y k| ≤ c * W / 2) :
    let σ : ℝ := if decide ((p : ℝ) ≤ y k) then 1 else -1
    let Φ := fun ω => (σ * (y (k + 1) - y k) -
      σ * ((stepOut F y g k p (atCut (g k + l) (record N M ω)) (U ω)).1 : ℝ)) / W
    Integrable (fun ω => exp (c * |Φ ω|)) P ∧ ∫ ω, exp (c * |Φ ω|) ∂P ≤ exp (c ^ 2 / 2) * C ∧
      ∫ ω, Φ ω ∂P ≤ -c / 2 := by
  intro σ Φ
  have hσ : |σ| = 1 := by simp only [σ]; split_ifs <;> simp
  have e2 : ∀ ω, stepOut F y g k p (atCut (g k + l) (record N M ω)) (U ω) =
      stepOut F y g k p (record N M ω) (U ω) := fun ω =>
    interval_reads_cut (hcut _) rfl p (record N M ω) (U ω)
  set τ := decide ((p : ℝ) ≤ y k)
  set φ1 : ℤ × ℤ → ℝ := fun o => (σ * (y (k + 1) - y k) - σ * (o.1 : ℝ)) / W
  set φ2 : ℤ × ℤ → ℝ := fun o => exp (c * |φ1 o|)
  have k1 : Φ = fun ω => φ1 (stepOut F y g k p (record N M ω) (U ω)) := by
    funext ω; simp only [Φ, φ1, e2]
  have k2 : (fun ω => exp (c * |Φ ω|)) =
      fun ω => φ2 (stepOut F y g k p (record N M ω) (U ω)) := by
    funext ω; simp only [φ2, k1]
  obtain ⟨i1, j1⟩ := stepOut_law (g := g) h hF hU hI k p φ1
  obtain ⟨i2, j2⟩ := stepOut_law (g := g) h hF hU hI k p φ2
  have mG : Measurable fun ω => F τ (record N M ω, U ω) := (hF τ).comp ((record_meas h).prodMk hU)
  have bd : ∀ o : ℤ × ℤ, φ2 o ≤ exp (c ^ 2 / 2) * exp (c * (|(o.1 : ℝ)| / W)) := by
    intro o
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have : |φ1 o| ≤ c / 2 + |(o.1 : ℝ)| / W := by
      simp only [φ1]
      rw [abs_div, abs_of_pos hW, div_le_iff₀ hW]
      calc |σ * (y (k + 1) - y k) - σ * (o.1 : ℝ)|
          ≤ |σ * (y (k + 1) - y k)| + |σ * (o.1 : ℝ)| := abs_sub _ _
        _ = |y (k + 1) - y k| + |(o.1 : ℝ)| := by rw [abs_mul, abs_mul, hσ, one_mul, one_mul]
        _ ≤ c * W / 2 + |(o.1 : ℝ)| := by linarith
        _ = (c / 2 + |(o.1 : ℝ)| / W) * W := by field_simp
    nlinarith
  have iG2 : Integrable (fun ω => φ2 (F τ (record N M ω, U ω))) P :=
    Integrable.mono' (hD.2.2.1.const_mul (exp (c ^ 2 / 2)))
      ((measurable_of_countable φ2).comp mG).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact bd _)
  refine ⟨?_, ?_, ?_⟩
  · rw [k2]; exact i2.mpr iG2
  · rw [k2, j2]
    calc ∫ ω, φ2 (F τ (record N M ω, U ω)) ∂P
        ≤ ∫ ω, exp (c ^ 2 / 2) * exp (c * (|((F τ (record N M ω, U ω)).1 : ℝ)| / W)) ∂P :=
          integral_mono iG2 (hD.2.2.1.const_mul _) fun ω => bd _
      _ = exp (c ^ 2 / 2) * ∫ ω, exp (c * (|((F τ (record N M ω, U ω)).1 : ℝ)| / W)) ∂P :=
          integral_const_mul _ _
      _ ≤ exp (c ^ 2 / 2) * C := mul_le_mul_of_nonneg_left hD.2.2.2 (exp_pos _).le
  · rw [k1, j1]
    have e : ∫ ω, φ1 (F τ (record N M ω, U ω)) ∂P =
        (σ * (y (k + 1) - y k) - σ * ∫ ω, ((F τ (record N M ω, U ω)).1 : ℝ) ∂P) / W := by
      simp only [φ1]
      rw [integral_div, integral_sub (integrable_const _) (hD.1.const_mul σ), integral_const,
        integral_const_mul, probReal_univ, one_smul]
    rw [e, div_le_iff₀ hW]
    have : σ * (y (k + 1) - y k) ≤ c * W / 2 :=
      (le_abs_self _).trans (by rw [abs_mul, hσ, one_mul]; exact hy)
    have := hD.2.1
    linarith

/-- The bottoms of m intervals of length l above s, numbered from the top. -/
def sched (s : Time) (m : ℕ) (l : Time) (j : ℕ) : Time := s + ((m - 1 - j : ℕ) : Time) * l

lemma sched_restart {s l : Time} {m k : ℕ} (hk : k < m) :
    ∀ j < k, sched s m l j = (sched s m l k + l) + ((k - 1 - j : ℕ) : Time) * l := by
  intro j hj
  simp only [sched]
  rw [show m - 1 - j = (m - 1 - k) + 1 + (k - 1 - j) by omega]
  push_cast
  ring

/-- E:tt-follow, one step on the clocks. Step k < m of the walk: the past is the
record above the cut sched k + l with the first k coins, the data the record cut
there with coin k (`past_data_indep`); `follow_cond` with `increment_facts`. -/
lemma follow_walk_step (h : MarkedClocks α P N M) (hF : ∀ τ, Measurable (F τ)) {s l : Time}
    {m : ℕ} (hcut : ∀ τ x x' θ, atCut l x = atCut l x' → F τ (x, θ) = F τ (x', θ))
    {U : ℕ → Ω → ℝ} (hUm : ∀ k, Measurable (U k)) (hUi : iIndepFun U P)
    (hXU : IndepFun (fun ω => (N ω, M ω)) (fun ω k => U k ω) P) {k : ℕ} (hk : k < m)
    {c C W lam : ℝ} (hW : 0 < W) (hc : 0 < c)
    (hD : ∀ τ, Integrable (fun ω => ((F τ (record N M ω, U k ω)).1 : ℝ)) P ∧
      c * W ≤ (if τ then (1:ℝ) else -1) * ∫ ω, ((F τ (record N M ω, U k ω)).1 : ℝ) ∂P ∧
      Integrable (fun ω => exp (c * (|((F τ (record N M ω, U k ω)).1 : ℝ)| / W))) P ∧
      ∫ ω, exp (c * (|((F τ (record N M ω, U k ω)).1 : ℝ)| / W)) ∂P ≤ C)
    (hy : |y (k + 1) - y k| ≤ c * W / 2) (hl : 0 < lam) (hlk : lam ≤ c / 2)
    (hlc : lam ≤ c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C))) :
    ∫⁻ ω, ENNReal.ofReal (exp (lam * (|y (k + 1) -
        (walk F y x₀ L (sched s m l) (k + 1) (record N M ω, fun i => U i ω)).1| / W))) ∂P ≤
      ENNReal.ofReal (1 - c * lam / 4) * ∫⁻ ω, ENNReal.ofReal (exp (lam * (|y k -
        (walk F y x₀ L (sched s m l) k (record N M ω, fun i => U i ω)).1| / W))) ∂P +
      ENNReal.ofReal (exp (c ^ 2 / 2) * C) := by
  set g := sched s m l
  set a := g k + l
  set g' : ℕ → Time := fun j => ((k - 1 - j : ℕ) : Time) * l
  have hX := record_meas h
  have hV : Measurable fun ω k => U k ω := Measurable.of_eval hUm
  set Yk := fun ω => (resumeAt a (record N M ω), mask k (fun i => U i ω))
  set Zk := fun ω => (atCut a (record N M ω), U k ω)
  set Dfun : Catalogue × (ℕ → ℝ) → ℝ := fun q => |y k - ((walk F y x₀ L g' k q).1 : ℝ)| / W
  set ψ : ℤ × ℤ → ℝ := fun r => ((if decide ((r.1 : ℝ) ≤ y k) then (1:ℝ) else -1) *
    (y (k + 1) - y k) - (if decide ((r.1 : ℝ) ≤ y k) then (1:ℝ) else -1) * (r.2 : ℝ)) / W
  set Φ : (Catalogue × (ℕ → ℝ)) × (Catalogue × ℝ) → ℝ := fun q =>
    ψ ((walk F y x₀ L g' k q.1).1, (stepOut F y g k (walk F y x₀ L g' k q.1).1 q.2.1 q.2.2).1)
  have hYm : Measurable Yk := ((resume_meas a).comp hX).prodMk ((mask_meas k).comp hV)
  have hZm : Measurable Zk := ((atCut_meas a).comp hX).prodMk (hUm k)
  have pm : Measurable fun q : (Catalogue × (ℕ → ℝ)) × (Catalogue × ℝ) =>
      (walk F y x₀ L g' k q.1).1 := (walk_meas hF k).fst.comp measurable_fst
  have hDm : Measurable Dfun :=
    (measurable_of_countable fun p : ℤ => |y k - (p : ℝ)| / W).comp (walk_meas hF k).fst
  have hΦm : Measurable Φ :=
    (measurable_of_countable ψ).comp (pm.prodMk ((stepOut_meas hF k).comp
      (measurable_snd.prodMk pm)).fst)
  have hIk : IndepFun (fun ω => (N ω, M ω)) (U k) P := hXU.comp measurable_id (measurable_pi_apply k)
  have fact := fun q : Catalogue × (ℕ → ℝ) => increment_facts (g := g) (y := y) h hF hcut (hUm k)
    hIk k (walk F y x₀ L g' k q).1 hW (hD _) hc.le hy
  have hsm : ∀ q, Measurable fun z : Catalogue × ℝ => Φ (q, z) :=
    fun q => hΦm.comp (measurable_const.prodMk measurable_id)
  have hem : ∀ q, Measurable fun z : Catalogue × ℝ => exp (c * |Φ (q, z)|) := fun q =>
    measurable_exp.comp (measurable_const.mul (continuous_abs.measurable.comp (hsm q)))
  have R := follow_cond hYm hZm (past_data_indep h hUm hUi hXU a k) hDm
    (fun _ => by positivity) hΦm (κ := c) (K := exp (c ^ 2 / 2) * C) hc
    (fun q => by
      rw [integrable_map_measure (hem q).aestronglyMeasurable hZm.aemeasurable]
      exact (fact q).1)
    (fun q => by
      rw [integral_map hZm.aemeasurable (hem q).aestronglyMeasurable]
      exact (fact q).2.1)
    (fun q => by
      rw [integral_map hZm.aemeasurable (hsm q).aestronglyMeasurable]
      exact (fact q).2.2)
    hl hlk hlc
  have mono : ∀ᵐ ω ∂P, ∀ i, Monotone ((record N M ω).1 i) :=
    h.1.2.1.mono fun ω hω i => (hω i).2.1
  have E1 : ∀ᵐ ω ∂P, walk F y x₀ L g k (record N M ω, fun i => U i ω) = walk F y x₀ L g' k (Yk ω) :=
    mono.mono fun ω hz =>
      (walk_restart (sched_restart hk) hz _ k le_rfl).trans (walk_mask _ _ k le_rfl)
  calc ∫⁻ ω, ENNReal.ofReal (exp (lam * (|y (k + 1) -
        (walk F y x₀ L g (k + 1) (record N M ω, fun i => U i ω)).1| / W))) ∂P
      = ∫⁻ ω, ENNReal.ofReal (exp (lam * |Dfun (Yk ω) + Φ (Yk ω, Zk ω)|)) ∂P := by
        refine lintegral_congr_ae (E1.mono fun ω e => ?_)
        have E2 : stepOut F y g k (walk F y x₀ L g' k (Yk ω)).1 (atCut a (record N M ω)) (U k ω) =
            stepOut F y g k (walk F y x₀ L g' k (Yk ω)).1 (record N M ω) (U k ω) :=
          interval_reads_cut (hcut _) rfl _ _ _
        simp only [walk, e, Φ, Dfun, ψ, Zk, E2]
        push_cast
        rw [abs_step hW (y k)]
    _ ≤ ENNReal.ofReal (1 - c * lam / 4) * ∫⁻ ω, ENNReal.ofReal (exp (lam * Dfun (Yk ω))) ∂P +
        ENNReal.ofReal (exp (c ^ 2 / 2) * C) := R
    _ = _ := by
        congr 2
        exact lintegral_congr_ae (E1.mono fun ω e => by simp only [Dfun, e])

/-- E:tt-follow, first line, on the clocks: after m intervals the exponential
moment of the distance to the target is at most ρ^m e^{λ D₀} + K(1 - ρ)⁻¹. -/
lemma follow_walk (h : MarkedClocks α P N M) (hF : ∀ τ, Measurable (F τ)) {s l : Time}
    {m : ℕ} (hcut : ∀ τ x x' θ, atCut l x = atCut l x' → F τ (x, θ) = F τ (x', θ))
    {U : ℕ → Ω → ℝ} (hUm : ∀ k, Measurable (U k)) (hUi : iIndepFun U P)
    (hXU : IndepFun (fun ω => (N ω, M ω)) (fun ω k => U k ω) P)
    {c C W lam : ℝ} (hW : 0 < W) (hc : 0 < c)
    (hD : ∀ k τ, Integrable (fun ω => ((F τ (record N M ω, U k ω)).1 : ℝ)) P ∧
      c * W ≤ (if τ then (1:ℝ) else -1) * ∫ ω, ((F τ (record N M ω, U k ω)).1 : ℝ) ∂P ∧
      Integrable (fun ω => exp (c * (|((F τ (record N M ω, U k ω)).1 : ℝ)| / W))) P ∧
      ∫ ω, exp (c * (|((F τ (record N M ω, U k ω)).1 : ℝ)| / W)) ∂P ≤ C)
    (hy : ∀ k < m, |y (k + 1) - y k| ≤ c * W / 2) (hl : 0 < lam) (hlk : lam ≤ c / 2)
    (hlc : lam ≤ c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C))) :
    ∫⁻ ω, ENNReal.ofReal (exp (lam * (|y m -
        (walk F y x₀ L (sched s m l) m (record N M ω, fun i => U i ω)).1| / W))) ∂P ≤
      ENNReal.ofReal (1 - c * lam / 4) ^ m * ENNReal.ofReal (exp (lam * (|y 0 - x₀| / W))) +
      ENNReal.ofReal (exp (c ^ 2 / 2) * C) * (1 - ENNReal.ofReal (1 - c * lam / 4))⁻¹ := by
  have := iterate_bound_le (m := m) (ρ := ENNReal.ofReal (1 - c * lam / 4))
    (K := ENNReal.ofReal (exp (c ^ 2 / 2) * C))
    (a := fun j => ∫⁻ ω, ENNReal.ofReal (exp (lam * (|y j -
        (walk F y x₀ L (sched s m l) j (record N M ω, fun i => U i ω)).1| / W))) ∂P)
    (fun k hk => follow_walk_step h hF hcut hUm hUi hXU hk hW hc (hD k) (hy k hk) hl hlk hlc)
  simpa only [walk, lintegral_const, measure_univ, mul_one] using this

/-- The cost of step k from a fixed site p, through the data below the cut. -/
lemma cost_facts (h : MarkedClocks α P N M) (hF : ∀ τ, Measurable (F τ)) {l : Time}
    (hcut : ∀ τ x x' θ, atCut l x = atCut l x' → F τ (x, θ) = F τ (x', θ))
    {U : Ω → ℝ} (hU : Measurable U) (hI : IndepFun (fun ω => (N ω, M ω)) U P) (k : ℕ) (p : ℤ)
    {b C : ℝ}
    (hC : Integrable (fun ω => exp (b * max 0 (L -
        ((F (decide ((p : ℝ) ≤ y k)) (record N M ω, U ω)).2 : ℝ)))) P ∧
      ∫ ω, exp (b * max 0 (L - ((F (decide ((p : ℝ) ≤ y k)) (record N M ω, U ω)).2 : ℝ))) ∂P
        ≤ C) :
    ∫⁻ ω, ENNReal.ofReal (exp (b * max 0 (L -
      ((stepOut F y g k p (atCut (g k + l) (record N M ω)) (U ω)).2 : ℝ)))) ∂P ≤
      ENNReal.ofReal C := by
  have e2 : ∀ ω, stepOut F y g k p (atCut (g k + l) (record N M ω)) (U ω) =
      stepOut F y g k p (record N M ω) (U ω) := fun ω =>
    interval_reads_cut (hcut _) rfl p (record N M ω) (U ω)
  simp only [e2]
  set φ : ℤ × ℤ → ℝ≥0∞ := fun o => ENNReal.ofReal (exp (b * max 0 (L - (o.2 : ℝ))))
  have I := (data_law h hU hI p (g k)).comp
    ((measurable_of_countable φ).comp (hF (decide ((p : ℝ) ≤ y k))))
  calc ∫⁻ ω, φ (stepOut F y g k p (record N M ω) (U ω)) ∂P
      = ∫⁻ ω, φ (F (decide ((p : ℝ) ≤ y k)) (record N M ω, U ω)) ∂P := I.lintegral_eq
    _ = ENNReal.ofReal (∫ ω, exp (b * max 0 (L -
          ((F (decide ((p : ℝ) ≤ y k)) (record N M ω, U ω)).2 : ℝ))) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hC.1 (ae_of_all _ fun _ => (exp_pos _).le)).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hC.2

/-- E:tt-follow, the cost, one step on the clocks: the exponential moment of the
accumulated cost grows by at most the factor C per interval. -/
lemma cost_walk_step (h : MarkedClocks α P N M) (hF : ∀ τ, Measurable (F τ)) {s l : Time}
    {m : ℕ} (hcut : ∀ τ x x' θ, atCut l x = atCut l x' → F τ (x, θ) = F τ (x', θ))
    {U : ℕ → Ω → ℝ} (hUm : ∀ k, Measurable (U k)) (hUi : iIndepFun U P)
    (hXU : IndepFun (fun ω => (N ω, M ω)) (fun ω k => U k ω) P) {k : ℕ} (hk : k < m)
    {b C : ℝ}
    (hC : ∀ τ, Integrable (fun ω => exp (b * max 0 (L -
        ((F τ (record N M ω, U k ω)).2 : ℝ)))) P ∧
      ∫ ω, exp (b * max 0 (L - ((F τ (record N M ω, U k ω)).2 : ℝ))) ∂P ≤ C) :
    ∫⁻ ω, ENNReal.ofReal (exp (b *
        (walk F y x₀ L (sched s m l) (k + 1) (record N M ω, fun i => U i ω)).2)) ∂P ≤
      ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal (exp (b *
        (walk F y x₀ L (sched s m l) k (record N M ω, fun i => U i ω)).2)) ∂P := by
  set g := sched s m l
  set a := g k + l
  set g' : ℕ → Time := fun j => ((k - 1 - j : ℕ) : Time) * l
  have hX := record_meas h
  have hV : Measurable fun ω k => U k ω := Measurable.of_eval hUm
  set Yk := fun ω => (resumeAt a (record N M ω), mask k (fun i => U i ω))
  set Zk := fun ω => (atCut a (record N M ω), U k ω)
  set S : Catalogue × (ℕ → ℝ) → ℝ := fun q => b * (walk F y x₀ L g' k q).2
  set G : (Catalogue × (ℕ → ℝ)) × (Catalogue × ℝ) → ℝ := fun q =>
    b * max 0 (L - ((stepOut F y g k (walk F y x₀ L g' k q.1).1 q.2.1 q.2.2).2 : ℝ))
  have hYm : Measurable Yk := ((resume_meas a).comp hX).prodMk ((mask_meas k).comp hV)
  have hZm : Measurable Zk := ((atCut_meas a).comp hX).prodMk (hUm k)
  have pm : Measurable fun q : (Catalogue × (ℕ → ℝ)) × (Catalogue × ℝ) =>
      (walk F y x₀ L g' k q.1).1 := (walk_meas hF k).fst.comp measurable_fst
  have hS : Measurable S := (walk_meas hF k).snd.const_mul b
  have hG : Measurable G :=
    (measurable_of_countable fun o : ℤ => b * max 0 (L - (o : ℝ))).comp
      ((stepOut_meas hF k).comp (measurable_snd.prodMk pm)).snd
  have hIk : IndepFun (fun ω => (N ω, M ω)) (U k) P := hXU.comp measurable_id (measurable_pi_apply k)
  have hGe : ∀ q, Measurable fun z : Catalogue × ℝ => ENNReal.ofReal (exp (G (q, z))) := fun q =>
    ENNReal.measurable_ofReal.comp (measurable_exp.comp (hG.comp (measurable_const.prodMk measurable_id)))
  have cf := fun q : Catalogue × (ℕ → ℝ) => cost_facts (g := g) (y := y) (L := L) h hF hcut
    (hUm k) hIk k (walk F y x₀ L g' k q).1 (hC _)
  have R := cost_cond hYm hZm (past_data_indep h hUm hUi hXU a k) hS hG (C := C) (fun q => by
    rw [lintegral_map (hGe q) hZm]
    exact cf q)
  have mono : ∀ᵐ ω ∂P, ∀ i, Monotone ((record N M ω).1 i) :=
    h.1.2.1.mono fun ω hω i => (hω i).2.1
  have E1 : ∀ᵐ ω ∂P, walk F y x₀ L g k (record N M ω, fun i => U i ω) = walk F y x₀ L g' k (Yk ω) :=
    mono.mono fun ω hz =>
      (walk_restart (sched_restart hk) hz _ k le_rfl).trans (walk_mask _ _ k le_rfl)
  calc ∫⁻ ω, ENNReal.ofReal (exp (b * (walk F y x₀ L g (k + 1) (record N M ω, fun i => U i ω)).2)) ∂P
      = ∫⁻ ω, ENNReal.ofReal (exp (S (Yk ω) + G (Yk ω, Zk ω))) ∂P := by
        refine lintegral_congr_ae (E1.mono fun ω e => ?_)
        have E2 : stepOut F y g k (walk F y x₀ L g' k (Yk ω)).1 (atCut a (record N M ω)) (U k ω) =
            stepOut F y g k (walk F y x₀ L g' k (Yk ω)).1 (record N M ω) (U k ω) :=
          interval_reads_cut (hcut _) rfl _ _ _
        simp only [walk, e, S, G, Zk, E2, mul_add]
    _ ≤ ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal (exp (S (Yk ω))) ∂P := R
    _ = _ := by
        congr 1
        exact lintegral_congr_ae (E1.mono fun ω e => by simp only [S, e])

/-- E:tt-follow, second line, on the clocks: the tail of the total cost of m
intervals by Markov's inequality, P{T ≤ cost} ≤ C^m e^{-bT}. -/
lemma cost_walk (h : MarkedClocks α P N M) (hF : ∀ τ, Measurable (F τ)) {s l : Time}
    {m : ℕ} (hcut : ∀ τ x x' θ, atCut l x = atCut l x' → F τ (x, θ) = F τ (x', θ))
    {U : ℕ → Ω → ℝ} (hUm : ∀ k, Measurable (U k)) (hUi : iIndepFun U P)
    (hXU : IndepFun (fun ω => (N ω, M ω)) (fun ω k => U k ω) P) {b C : ℝ} (hb : 0 < b)
    (hC : ∀ k τ, Integrable (fun ω => exp (b * max 0 (L -
        ((F τ (record N M ω, U k ω)).2 : ℝ)))) P ∧
      ∫ ω, exp (b * max 0 (L - ((F τ (record N M ω, U k ω)).2 : ℝ))) ∂P ≤ C) (T : ℝ) :
    P {ω | T ≤ (walk F y x₀ L (sched s m l) m (record N M ω, fun i => U i ω)).2} ≤
      ENNReal.ofReal C ^ m * ENNReal.ofReal (exp (-(b * T))) := by
  have mom := iterate_bound_le (m := m) (ρ := ENNReal.ofReal C) (K := 0)
    (a := fun j => ∫⁻ ω, ENNReal.ofReal (exp (b *
        (walk F y x₀ L (sched s m l) j (record N M ω, fun i => U i ω)).2)) ∂P)
    (fun k hk => by simpa using cost_walk_step (y := y) (x₀ := x₀) h hF hcut hUm hUi hXU hk (hC k))
  simp only [walk, mul_zero, exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ,
    mul_one, zero_mul, add_zero] at mom
  have hm : Measurable fun ω => ENNReal.ofReal (exp (b *
      (walk F y x₀ L (sched s m l) m (record N M ω, fun i => U i ω)).2)) :=
    ENNReal.measurable_ofReal.comp (measurable_exp.comp (measurable_const.mul
      ((walk_meas hF m).snd.comp ((record_meas h).prodMk (Measurable.of_eval hUm)))))
  set ε := ENNReal.ofReal (exp (b * T))
  have hε0 : ε ≠ 0 := by simp [ε, exp_pos]
  have hεt : ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have mk := mul_meas_ge_le_lintegral₀ (μ := P) hm.aemeasurable ε
  have sub : {ω | T ≤ (walk F y x₀ L (sched s m l) m (record N M ω, fun i => U i ω)).2} ⊆
      {ω | ε ≤ ENNReal.ofReal (exp (b *
        (walk F y x₀ L (sched s m l) m (record N M ω, fun i => U i ω)).2))} := fun ω hω =>
    ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hb.le))
  have hinv : ε⁻¹ = ENNReal.ofReal (exp (-(b * T))) := by
    rw [exp_neg, ENNReal.ofReal_inv_of_pos (exp_pos _)]
  calc P {ω | T ≤ (walk F y x₀ L (sched s m l) m (record N M ω, fun i => U i ω)).2}
      ≤ ε⁻¹ * (ε * P {ω | T ≤ (walk F y x₀ L (sched s m l) m
          (record N M ω, fun i => U i ω)).2}) := by
        rw [ENNReal.inv_mul_cancel_left hε0 hεt]
    _ ≤ ε⁻¹ * ENNReal.ofReal C ^ m := by
        gcongr
        exact (mul_le_mul' le_rfl (measure_mono sub)).trans (mk.trans mom)
    _ = ENNReal.ofReal C ^ m * ENNReal.ofReal (exp (-(b * T))) := by rw [hinv, mul_comm]

omit [IsProbabilityMeasure P] in
/-- The single moment of `Directions` gives both moments used above: the
displacement at rate c in units W, and the cost at rate c/B. -/
lemma dir_moments {Z Q : Ω → ℝ} {c W Bt L C : ℝ} (hW : 0 < W) (hB : 0 < Bt) (hc : 0 ≤ c)
    (hZ : AEStronglyMeasurable Z P) (hQ : AEStronglyMeasurable Q P)
    (hE : Integrable (fun ω => exp (c * (|Z ω| / W + max 0 (L - Q ω) / Bt))) P)
    (hC : ∫ ω, exp (c * (|Z ω| / W + max 0 (L - Q ω) / Bt)) ∂P ≤ C) :
    (Integrable (fun ω => exp (c * (|Z ω| / W))) P ∧ ∫ ω, exp (c * (|Z ω| / W)) ∂P ≤ C) ∧
    (Integrable (fun ω => exp (c / Bt * max 0 (L - Q ω))) P ∧
      ∫ ω, exp (c / Bt * max 0 (L - Q ω)) ∂P ≤ C) := by
  have b1 : ∀ ω, exp (c * (|Z ω| / W)) ≤ exp (c * (|Z ω| / W + max 0 (L - Q ω) / Bt)) :=
    fun ω => exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (div_nonneg (le_max_left _ _) hB.le)) hc)
  have b2 : ∀ ω, exp (c / Bt * max 0 (L - Q ω)) ≤
      exp (c * (|Z ω| / W + max 0 (L - Q ω) / Bt)) := fun ω => by
    refine exp_le_exp.mpr ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (div_nonneg (abs_nonneg _) hW.le)) hc
  have m1 : AEStronglyMeasurable (fun ω => exp (c * (|Z ω| / W))) P :=
    (continuous_exp.comp (continuous_const.mul (continuous_abs.div_const W))).comp_aestronglyMeasurable hZ
  have m2 : AEStronglyMeasurable (fun ω => exp (c / Bt * max 0 (L - Q ω))) P :=
    (continuous_exp.comp (continuous_const.mul (continuous_const.max
      (continuous_const.sub continuous_id)))).comp_aestronglyMeasurable hQ
  have i1 : Integrable (fun ω => exp (c * (|Z ω| / W))) P :=
    hE.mono' m1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact b1 ω)
  have i2 : Integrable (fun ω => exp (c / Bt * max 0 (L - Q ω))) P :=
    hE.mono' m2 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact b2 ω)
  exact ⟨⟨i1, (integral_mono i1 hE b1).trans hC⟩, ⟨i2, (integral_mono i2 hE b2).trans hC⟩⟩

end Walk

/-! ### The coin space -/

section CoinSpace

/-- The uniform law on [0,1], the law of a coin in `Directions`. -/
abbrev unif : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

instance unif_prob : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

/-- Independent uniform coins. -/
noncomputable def coins : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => unif

instance coins_prob : IsProbabilityMeasure coins := by
  unfold coins; infer_instance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits}

/-- On Ω × coins the clocks stay marked clocks (`pull_marked`), the coins are
independent uniforms, and the clocks are independent of the coins: the
hypotheses of `follow_walk` and `cost_walk`. -/
lemma coin_space (h : MarkedClocks α P N M) :
    MarkedClocks α (P.prod coins) (fun q => N q.1) (fun q => M q.1) ∧
    (∀ k, Measurable fun q : Ω × (ℕ → ℝ) => q.2 k) ∧
    iIndepFun (fun k (q : Ω × (ℕ → ℝ)) => q.2 k) (P.prod coins) ∧
    (∀ k, HasLaw (fun q : Ω × (ℕ → ℝ) => q.2 k) unif (P.prod coins)) ∧
    IndepFun (fun q : Ω × (ℕ → ℝ) => (N q.1, M q.1)) (fun q k => q.2 k) (P.prod coins) := by
  have hs : MeasurePreserving (Prod.snd : Ω × (ℕ → ℝ) → ℕ → ℝ) (P.prod coins) coins :=
    measurePreserving_snd
  refine ⟨pull_marked h measurePreserving_fst, fun k => (measurable_pi_apply k).comp measurable_snd,
    pull_indep hs (fun k => measurable_pi_apply k)
      (iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id),
    fun k => (⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩ :
      HasLaw (fun u : ℕ → ℝ => u k) unif coins).comp hs.hasLaw, ?_⟩
  exact indepFun_prod (X := fun ω => (N ω, M ω)) (Y := id) (h.1.1.prodMk h.2.1) measurable_id

end CoinSpace

/-! ### J1 from `Directions` -/

section FromDirections

universe w

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits}

/-- J1 (E:tt-follow) from L:tt-directions. The constants c, C, t₁ of `Directions`
come before the space. For a duration l ≥ t₁ with B(l) > 0 its selector F drives
the walk on Ω × coins (`coin_space`); every step's moments come from the
Directions clauses through `dir_moments`. Conclusions: the first line by
`follow_walk` (distance in units W = B(l)², ρ = 1 − cλ/4, K = e^{c²/2}C) and the
second by `cost_walk` (cost at rate c/B(l), Markov). -/
lemma follow_directions {v : ℝ} {B : ℝ → ℝ} (h : MarkedClocks α P N M)
    (hd : Directions.{w} α v B) :
    ∃ c C t₁ : ℝ, 0 < c ∧ 0 < C ∧ ∀ l : Time, t₁ ≤ (l : ℝ) → 0 < B l →
      ∃ F : Bool → Cell.Catalogue × ℝ → ℤ × ℤ, (∀ τ, Measurable (F τ)) ∧
        (∀ τ x x' θ, Cell.atCut l x = Cell.atCut l x' → F τ (x, θ) = F τ (x', θ)) ∧
        ∀ (s : Time) (m : ℕ) (y : ℕ → ℝ) (x₀ : ℤ) (lam : ℝ),
          (∀ k < m, |y (k + 1) - y k| ≤ c * B l ^ 2 / 2) → 0 < lam → lam ≤ c / 2 →
          lam ≤ c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C)) →
          ∫⁻ q, ENNReal.ofReal (exp (lam * (|y m - (walk F y x₀ ((l : ℝ) * v) (sched s m l) m
              (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q,
                fun i => q.2 i)).1| / B l ^ 2))) ∂(P.prod coins) ≤
            ENNReal.ofReal (1 - c * lam / 4) ^ m *
              ENNReal.ofReal (exp (lam * (|y 0 - x₀| / B l ^ 2))) +
            ENNReal.ofReal (exp (c ^ 2 / 2) * C) * (1 - ENNReal.ofReal (1 - c * lam / 4))⁻¹ ∧
          ∀ T : ℝ, (P.prod coins) {q | T ≤ (walk F y x₀ ((l : ℝ) * v) (sched s m l) m
              (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q,
                fun i => q.2 i)).2} ≤
            ENNReal.ofReal C ^ m * ENNReal.ofReal (exp (-(c / B l * T))) := by
  obtain ⟨c, C, t₁, hc, hC, hall⟩ := hd
  refine ⟨c, C, t₁, hc, hC, fun l hl hB => ?_⟩
  obtain ⟨F, hFm, hcut, hsp⟩ := hall l hl
  refine ⟨F, hFm, hcut, fun s m y x₀ lam hy h1 h2 h3 => ?_⟩
  obtain ⟨hM, hUm, hUi, hUl, hXU⟩ := coin_space (P := P) h
  have hW : 0 < B l ^ 2 := by positivity
  have mo : ∀ k τ, Measurable fun q : Ω × (ℕ → ℝ) =>
      F τ (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, q.2 k) :=
    fun k τ => (hFm τ).comp ((record_meas hM).prodMk (hUm k))
  have dk := fun k => hsp (Ω × (ℕ → ℝ)) (P.prod coins) (fun q => N q.1) (fun q => M q.1)
    (fun q => q.2 k) hM (hUl k) (hXU.comp measurable_id (measurable_pi_apply k))
  have mom := fun k τ => dir_moments (P := P.prod coins) (W := B l ^ 2) (Bt := B l)
    (L := (l : ℝ) * v) hW hB hc.le
    ((measurable_of_countable fun o : ℤ × ℤ => (o.1 : ℝ)).comp (mo k τ)).aestronglyMeasurable
    ((measurable_of_countable fun o : ℤ × ℤ => (o.2 : ℝ)).comp (mo k τ)).aestronglyMeasurable
    ((dk k).2 τ).2.2.1 ((dk k).2 τ).2.2.2
  refine ⟨follow_walk (L := (l : ℝ) * v) hM hFm hcut hUm hUi hXU hW hc
      (fun k τ => ⟨((dk k).2 τ).1, ((dk k).2 τ).2.1, (mom k τ).1⟩) hy h1 h2 h3,
    fun T => cost_walk (y := y) (x₀ := x₀) hM hFm hcut hUm hUi hXU (div_pos hc hB)
      (fun k τ => (mom k τ).2) T⟩

end FromDirections

end TetrominoDeposition.Ring.Join
