/-
Le Chen. The edge chord, module 8 (mean), part 1: tools. The sizes and the mean of the flat
score agree on Ω and on its film model; a measurable best site in an interval; the flat score
over [0, s + r'] dominates the flat score at a site over [0, s] plus a path from that site to
0 over [s, s + r']; and the integration of the pointwise bound of the mean. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.Edge.Joining

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical
open Chord

/-! ### From Ω to the film model -/

section Transfer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {ρ : Measure Film} [IsProbabilityMeasure ρ] {g : Ω → Film}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] in
/-- The integral of a functional of the record is the same on Ω and on the film model. -/
lemma record_integral (hg : MeasurePreserving g P ρ)
    (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω, marks (B ω))) (F : Counts → Marks → ℝ)
    (hF : AEStronglyMeasurable (fun f : Film => F (frames f) (marks (flags f))) ρ) :
    ∫ ω, F (N ω) (marks (B ω)) ∂P = ∫ f, F (frames f) (marks (flags f)) ∂ρ := by
  set Φ : Film → ℝ := fun f => F (frames f) (marks (flags f))
  have hae : (fun ω => F (N ω) (marks (B ω))) =ᵐ[P] fun ω => Φ (g ω) := by
    filter_upwards [htape] with ω h
    have h1 : frames (g ω) = N ω := congrArg Prod.fst h
    have h2 : marks (flags (g ω)) = marks (B ω) :=
      congrArg Prod.snd ((tape_eq (g ω)).symm.trans h)
    simp only [Φ, h1, h2]
  have hF' : AEStronglyMeasurable Φ (P.map g) := by rw [hg.map_eq]; exact hF
  calc ∫ ω, F (N ω) (marks (B ω)) ∂P = ∫ ω, Φ (g ω) ∂P := integral_congr_ae hae
    _ = ∫ f, Φ f ∂(P.map g) := (integral_map hg.measurable.aemeasurable hF').symm
    _ = ∫ f, Φ f ∂ρ := by rw [hg.map_eq]

/-- X_t as a function of the record. -/
def xRec (v : ℝ) (t : Time) (n : Counts) (m : Marks) : ℝ :=
  (sites t).sup' ⟨0, zero_mem_sites t⟩ fun y => max (lineScore n m y (initialWindow t) .output 0 - t * v) 0

/-- Y_t as a function of the record. -/
def yRec (v : ℝ) (t : Time) (n : Counts) (m : Marks) : ℝ :=
  max (t * v - lineScore n m 0 (initialWindow t) .output 0) 0

lemma Yr_aemeas (hc : MarkedClocks α P N B) (v : ℝ) (t : Time) : AEMeasurable (Yr N B v t) P :=
  (aemeasurable_const.sub (flat_aemeas hc t 0)).max aemeasurable_const

lemma Xr_film_aemeas (hcρ : MarkedClocks α ρ frames flags) (v : ℝ) (t : Time) :
    AEMeasurable (Xr frames flags v t) ρ := Xr_aemeas hcρ v t

lemma Yr_film_aemeas (hcρ : MarkedClocks α ρ frames flags) (v : ℝ) (t : Time) :
    AEMeasurable (Yr frames flags v t) ρ := Yr_aemeas hcρ v t

/-- The p-th power of X_t is integrable. -/
lemma Xr_pow_int (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) (t : Time) :
    Integrable (fun ω => |Xr N B (velocity P N (marks ∘ B) 0) t ω| ^ pe) P := by
  set V := velocity P N (marks ∘ B) 0
  have hint : Integrable (fun ω => ∑ y ∈ sites t, |flat N B t y ω - t * V| ^ pe) P :=
    integrable_finsetSum _ fun y _ => flat_pow_int hc hα t y
  refine hint.mono' ((continuous_abs.measurable.comp_aemeasurable
    (Xr_aemeas hc V t)).pow_const pe).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_sup' ⟨0, zero_mem_sites t⟩
    (fun y => max (flat N B t y ω - t * V) 0)
  have hx : |Xr N B V t ω| ≤ |flat N B t y ω - t * V| := by
    rw [abs_of_nonneg (Xr_nonneg V t ω)]
    simp only [Xr, he]
    exact max_le (le_abs_self _) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc |Xr N B V t ω| ^ pe ≤ |flat N B t y ω - t * V| ^ pe := by gcongr
    _ ≤ _ := Finset.single_le_sum (f := fun y => |flat N B t y ω - t * V| ^ pe)
        (fun y _ => by positivity) hy

/-- The p-th power of Y_t is integrable. -/
lemma Yr_pow_int (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) (t : Time) :
    Integrable (fun ω => |Yr N B (velocity P N (marks ∘ B) 0) t ω| ^ pe) P := by
  set V := velocity P N (marks ∘ B) 0
  refine (flat_pow_int hc hα t 0).mono' ((continuous_abs.measurable.comp_aemeasurable
    (Yr_aemeas hc V t)).pow_const pe).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have hy : |Yr N B V t ω| ≤ |flat N B t 0 ω - t * V| := by
    rw [abs_of_nonneg (Yr_nonneg V t ω), abs_sub_comm]
    exact max_le (le_abs_self _) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (abs_nonneg _) hy pe

omit [IsProbabilityMeasure P] in
lemma pnorm_X_model (hcρ : MarkedClocks α ρ frames flags) (hg : MeasurePreserving g P ρ)
    (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω, marks (B ω))) (v : ℝ) (t : Time) :
    pnorm P (Xr N B v t) = pnorm ρ (Xr frames flags v t) := by
  unfold pnorm
  congr 1
  exact record_integral hg htape (fun n m => |xRec v t n m| ^ pe)
    ((continuous_abs.measurable.comp_aemeasurable (Xr_film_aemeas hcρ v t)).pow_const pe).aestronglyMeasurable

omit [IsProbabilityMeasure P] in
lemma pnorm_Y_model (hcρ : MarkedClocks α ρ frames flags) (hg : MeasurePreserving g P ρ)
    (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω, marks (B ω))) (v : ℝ) (t : Time) :
    pnorm P (Yr N B v t) = pnorm ρ (Yr frames flags v t) := by
  unfold pnorm
  congr 1
  exact record_integral hg htape (fun n m => |yRec v t n m| ^ pe)
    ((continuous_abs.measurable.comp_aemeasurable (Yr_film_aemeas hcρ v t)).pow_const pe).aestronglyMeasurable

omit [IsProbabilityMeasure P] in
/-- M_r is the same on Ω and on the film model. -/
lemma Mr_model (hcρ : MarkedClocks α ρ frames flags) (hg : MeasurePreserving g P ρ)
    (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω, marks (B ω))) (v T r : ℝ) :
    Mr P N B v T r = Mr ρ frames flags v T r := by
  have hs : sizeAt P N B v = sizeAt ρ frames flags v := by
    funext l
    unfold sizeAt
    rw [pnorm_X_model hcρ hg htape, pnorm_Y_model hcρ hg htape]
  unfold Mr Kh
  rw [hs]

omit [IsProbabilityMeasure P] in
/-- The mean flat score is the same on Ω and on the film model. -/
lemma flat_mean_model (hcρ : MarkedClocks α ρ frames flags) (hg : MeasurePreserving g P ρ)
    (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω, marks (B ω))) (t : Time) (y : ℤ) :
    ∫ ω, flat N B t y ω ∂P = ∫ f, flat frames flags t y f ∂ρ :=
  record_integral hg htape (fun n m => lineScore n m y (initialWindow t) .output 0)
    (flat_aemeas hcρ t y).aestronglyMeasurable

end Transfer

/-! ### A measurable best site in an interval -/

section Best

/-- The first site of a, …, a + n with the largest window weight. -/
def amax (s : Time) (a : ℤ) : ℕ → Film → ℤ
  | 0, _ => a
  | n + 1, e => if pathTop s e (amax s a n e) < pathTop s e (a + (n + 1 : ℕ))
      then a + (n + 1 : ℕ) else amax s a n e

lemma amax_mem (s : Time) (a : ℤ) : ∀ (n : ℕ) e, amax s a n e ∈ Finset.Icc a (a + n)
  | 0, e => by simp [amax]
  | n + 1, e => by
    have ih := amax_mem s a n e
    rw [Finset.mem_Icc] at ih ⊢
    simp only [amax]
    split_ifs <;> push_cast <;> omega

lemma le_amax (s : Time) (a : ℤ) : ∀ (n : ℕ) e, ∀ y ∈ Finset.Icc a (a + n),
    pathTop s e y ≤ pathTop s e (amax s a n e)
  | 0, e, y, hy => by
    have : y = a := by rw [Finset.mem_Icc] at hy; push_cast at hy; omega
    simp [amax, this]
  | n + 1, e, y, hy => by
    have ih := le_amax s a n e
    rw [Finset.mem_Icc] at hy
    simp only [amax]
    by_cases hy' : y ≤ a + n
    · have h1 := ih y (Finset.mem_Icc.mpr ⟨hy.1, hy'⟩)
      split_ifs with h
      · exact h1.trans h.le
      · exact h1
    · have hy2 : y = a + (n + 1 : ℕ) := by push_cast at hy ⊢; omega
      subst hy2
      split_ifs with h
      · exact le_rfl
      · exact not_lt.mp h

lemma amax_meas (s : Time) (a : ℤ) : ∀ n : ℕ, Measurable (amax s a n)
  | 0 => measurable_const
  | n + 1 => by
    have ih := amax_meas s a n
    have hm : MeasurableSet {e | pathTop s e (amax s a n e) < pathTop s e (a + (n + 1 : ℕ))} :=
      measurableSet_lt (meas_dep ih fun k => pathTop_meas s k) (pathTop_meas s _)
    exact Measurable.ite hm measurable_const ih

lemma Jmax_amax (s : Time) (c : ℝ) (n : ℕ) (a : ℤ) (e : Film) :
    Jmax s c n a e = pathTop s e (amax s a n e) - c := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun y hy => by linarith [le_amax s a n e y hy]
  · exact le_Jmax s c n (amax_mem s a n e) e

end Best

/-! ### Concatenation at an intermediate time -/

section Join

variable {f : Film}

lemma flat_attain (hf : readyFilm f) (s : Time) (y : ℤ) :
    ∃ x v : ℤ, passage (frames f) f.val.2 0 s x y = ↑v ∧ pathTop s (early s f) y = v := by
  have hP := scoreLaws.{0}.1 (frames f) hf.1 hf.2 f.val.2 y (initialWindow s) .output 0
  dsimp only at hP
  obtain ⟨hG, -, -, -⟩ := hP
  obtain ⟨⟨i, v⟩, hc, hpay⟩ := hG.1
  refine ⟨y + i, v, hc, ?_⟩
  rw [pathTop_early hf, ← hpay]
  simp [pay]

lemma passage_le_top (hf : readyFilm f) {t : Time} {x y w : ℤ}
    (h : passage (frames f) f.val.2 0 t x y = ↑w) : (w : ℝ) ≤ pathTop t (early t f) y := by
  have h' : passage (frames f) f.val.2 0 (0 + t) x y = ↑w := by rwa [zero_add]
  have := reward_le_pathTop hf h'
  rwa [excerpt_zero'] at this

/-- The flat score over [0, s + r'] at 0 is at least the flat score over [0, s] at y plus the
weight of a path from y at time s to 0 at time s + r'. -/
lemma flat_join (hf : readyFilm f) {s r' : Time} {y q : ℤ}
    (hq : probe (initialWindow r') y 0 q (tape (early r' (late s f)))) :
    pathTop s (early s f) y + q ≤ pathTop (s + r') (early (s + r') f) 0 := by
  obtain ⟨x, v, hv, hL⟩ := flat_attain hf s y
  have hq' : (q : WithBot ℤ) ≤ passage (frames f) f.val.2 s (s + r') y 0 :=
    (probe_excerpt hf s r' y 0 q).mp hq
  have hj := join_bound (b := f.val.2) (x := x) (z := y) (y := 0) hf.1 (bot_le : (0 : Time) ≤ s)
    (le_self_add : s ≤ s + r')
  have hsum : ((v + q : ℤ) : WithBot ℤ) ≤ passage (frames f) f.val.2 0 (s + r') x 0 := by
    calc ((v + q : ℤ) : WithBot ℤ) = (v : WithBot ℤ) + (q : WithBot ℤ) := by push_cast; rfl
      _ ≤ passage (frames f) f.val.2 0 s x y + passage (frames f) f.val.2 s (s + r') y 0 := by
          rw [hv]; exact add_le_add le_rfl hq'
      _ ≤ _ := hj
  have hne : passage (frames f) f.val.2 0 (s + r') x 0 ≠ ⊥ :=
    ne_bot_of_le_ne_bot WithBot.coe_ne_bot hsum
  obtain ⟨w, hw⟩ := WithBot.ne_bot_iff_exists.mp hne
  have hvw : v + q ≤ w := by rw [← hw] at hsum; exact_mod_cast hsum
  have htop := passage_le_top hf hw.symm
  rw [hL]
  have : ((v + q : ℤ) : ℝ) ≤ w := by exact_mod_cast hvw
  push_cast at this
  linarith

end Join

/-! ### The pointwise bound and its integral -/

section Integrate

lemma tail_split {W M c : ℝ} (hW : 0 ≤ W) (hM : 0 < M) (hc : 1 ≤ c) :
    W ≤ c * M + M / c ^ 79 * (W / M) ^ pe := by
  have h := max_sub_le_pow (div_nonneg hW hM.le) hc
  have h1 : W / M ≤ c + (W / M) ^ pe / c ^ 79 := by linarith [le_max_left (W / M - c) 0]
  calc W = M * (W / M) := by field_simp
    _ ≤ M * (c + (W / M) ^ pe / c ^ 79) := by gcongr
    _ = c * M + M / c ^ 79 * (W / M) ^ pe := by ring

/-- The pointwise bound: on the good event the shortfall is at most −Z + K; otherwise it is at
most Y, and the excess Z is at most X. -/
lemma point_alg {δ Z X Y K M c i : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hK : 0 ≤ K) (hM : 0 < M)
    (hc : 1 ≤ c) (hδY : δ ≤ Y) (hZX : Z ≤ X) (hi : (i = 0 ∧ δ ≤ -Z + K) ∨ i = 1) :
    δ ≤ -Z + K + 2 * c * M * i + M / c ^ 79 * ((X / M) ^ pe + (Y / M) ^ pe) := by
  have hXp : 0 ≤ M / c ^ 79 * (X / M) ^ pe := by positivity
  have hYp : 0 ≤ M / c ^ 79 * (Y / M) ^ pe := by positivity
  rcases hi with ⟨rfl, h⟩ | rfl
  · nlinarith
  · have h1 := tail_split hX hM hc
    have h2 := tail_split hY hM hc
    nlinarith

/-- Integrating the pointwise bound: Hölder's inequality is replaced by the split at c M. -/
lemma integral_split {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {δ Z Xs Ys : X → ℝ} {Bad : Set X} (hBm : MeasurableSet Bad) {K M c η : ℝ}
    (hM : 0 < M) (hc : 1 ≤ c)
    (hδ : Integrable δ μ) (hZ : Integrable Z μ) (hXi : Integrable (fun x => |Xs x| ^ pe) μ)
    (hYi : Integrable (fun x => |Ys x| ^ pe) μ) (hX0 : ∀ x, 0 ≤ Xs x) (hY0 : ∀ x, 0 ≤ Ys x)
    (hpt : ∀ᵐ x ∂μ, δ x ≤ -Z x + K + 2 * c * M * Bad.indicator 1 x +
      M / c ^ 79 * ((Xs x / M) ^ pe + (Ys x / M) ^ pe))
    (hXm : ∫ x, |Xs x| ^ pe ∂μ ≤ M ^ pe) (hYm : ∫ x, |Ys x| ^ pe ∂μ ≤ M ^ pe)
    (hBad : μ.real Bad ≤ η) :
    ∫ x, δ x ∂μ ≤ -∫ x, Z x ∂μ + K + 2 * c * M * η + 2 * M / c ^ 79 := by
  have hMp : 0 < M ^ pe := pow_pos hM pe
  have eX : (fun x => (Xs x / M) ^ pe) = fun x => |Xs x| ^ pe / M ^ pe := by
    funext x; rw [div_pow, abs_of_nonneg (hX0 x)]
  have eY : (fun x => (Ys x / M) ^ pe) = fun x => |Ys x| ^ pe / M ^ pe := by
    funext x; rw [div_pow, abs_of_nonneg (hY0 x)]
  have hXi' : Integrable (fun x => (Xs x / M) ^ pe) μ := by rw [eX]; exact hXi.div_const _
  have hYi' : Integrable (fun x => (Ys x / M) ^ pe) μ := by rw [eY]; exact hYi.div_const _
  have hXI : ∫ x, (Xs x / M) ^ pe ∂μ ≤ 1 := by
    rw [eX, integral_div, div_le_one hMp]; exact hXm
  have hYI : ∫ x, (Ys x / M) ^ pe ∂μ ≤ 1 := by
    rw [eY, integral_div, div_le_one hMp]; exact hYm
  have hind : Integrable (Bad.indicator (1 : X → ℝ)) μ := (integrable_const 1).indicator hBm
  have hint1 : Integrable (fun x => -Z x + K) μ := hZ.neg.add (integrable_const K)
  have hint2 : Integrable (fun x => 2 * c * M * Bad.indicator 1 x) μ := hind.const_mul _
  have hint3 : Integrable (fun x => M / c ^ 79 * ((Xs x / M) ^ pe + (Ys x / M) ^ pe)) μ :=
    (hXi'.add hYi').const_mul _
  have hint12 : Integrable (fun x => -Z x + K + 2 * c * M * Bad.indicator 1 x) μ :=
    hint1.add hint2
  have hint : Integrable (fun x => -Z x + K + 2 * c * M * Bad.indicator 1 x +
      M / c ^ 79 * ((Xs x / M) ^ pe + (Ys x / M) ^ pe)) μ := hint12.add hint3
  have hXY : Integrable (fun x => (Xs x / M) ^ pe + (Ys x / M) ^ pe) μ := hXi'.add hYi'
  have hZn : Integrable (fun x => -Z x) μ := hZ.neg
  have hmono := integral_mono_ae hδ hint hpt
  have e1 : ∫ x, (-Z x + K + 2 * c * M * Bad.indicator 1 x +
      M / c ^ 79 * ((Xs x / M) ^ pe + (Ys x / M) ^ pe)) ∂μ =
      -∫ x, Z x ∂μ + K + 2 * c * M * μ.real Bad +
        M / c ^ 79 * (∫ x, (Xs x / M) ^ pe ∂μ + ∫ x, (Ys x / M) ^ pe ∂μ) := by
    rw [integral_add hint12 hint3, integral_add hint1 hint2,
      integral_add hZn (integrable_const K), integral_neg, integral_const_mul,
      integral_const_mul, integral_add hXi' hYi', integral_indicator_one hBm]
    simp
  rw [e1] at hmono
  have hc79 : 0 < c ^ 79 := pow_pos (by linarith) 79
  have hq : 0 ≤ M / c ^ 79 := by positivity
  have h3 : M / c ^ 79 * (∫ x, (Xs x / M) ^ pe ∂μ + ∫ x, (Ys x / M) ^ pe ∂μ) ≤ 2 * M / c ^ 79 := by
    calc _ ≤ M / c ^ 79 * 2 := by gcongr; linarith
      _ = _ := by ring
  have h2 : 2 * c * M * μ.real Bad ≤ 2 * c * M * η := by
    have : 0 ≤ 2 * c * M := by positivity
    exact mul_le_mul_of_nonneg_left hBad this
  linarith

end Integrate

end TetrominoDeposition.Cell.Edge
