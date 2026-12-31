/-
Le Chen. No jump at a fixed time, for every noise with the exponential
bound, and the transport of a noise by a map that preserves the measure.
-/
module

public import TetrominoDeposition.Mix.LocalSwap

@[expose] public section
noncomputable section

open Function Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)

lemma square_exp (x : ℝ) : x ^ 2 ≤ Real.exp x + Real.exp (-x) - 2 := by
  -- the right side is the square of exp(x/2) - exp(-x/2)
  have key (y : ℝ) (hy : 0 ≤ y) : 2 * y ≤ Real.exp y - Real.exp (-y) := by
    have h1 := Real.quadratic_le_exp_of_nonneg hy
    have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    have h3 : 0 < 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
    have h4 : 1 ≤ Real.exp y * (1 - y + y ^ 2 / 2) :=
      (by nlinarith [sq_nonneg (y ^ 2)] : (1 : ℝ) ≤ (1 + y + y ^ 2 / 2) * (1 - y + y ^ 2 / 2)).trans
        (mul_le_mul_of_nonneg_right h1 h3.le)
    have h5 : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 :=
      le_of_mul_le_mul_left (h2.trans_le h4) (Real.exp_pos y)
    linarith
  have e : Real.exp x + Real.exp (-x) - 2 = (Real.exp (x/2) - Real.exp (-(x/2))) ^ 2 := by
    have h1 : Real.exp x = Real.exp (x/2) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have h2 : Real.exp (-x) = Real.exp (-(x/2)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have h3 : Real.exp (x/2) * Real.exp (-(x/2)) = 1 := by rw [← Real.exp_add]; simp
    rw [h1,h2]
    linear_combination 2 * h3
  rw [e,← sq_abs x]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    exact pow_le_pow_left₀ h (by linarith [key (x/2) (by linarith)]) 2
  · rw [abs_of_nonpos h,← neg_sq (Real.exp (x/2) - _)]
    refine pow_le_pow_left₀ (by linarith) ?_ 2
    have := key (-(x/2)) (by linarith)
    rw [neg_neg] at this
    linarith

section Jump

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise}

/-- The second moment of an increment is small with its length. -/
lemma sticky_square (h : StickyNoise P N W) (i : ℤ) {s t : Time} (hst : s ≤ t) :
    ∫⁻ ω, ENNReal.ofReal ((W ω i t - W ω i s) ^ 2) ∂P ≤
      ENNReal.ofReal (2 * Real.exp (Real.exp 1 / 2 * ((t : ℝ) - s)) - 2) := by
  obtain ⟨i1,b1⟩ := h.exponential i s t hst 1 (by simp)
  obtain ⟨i2,b2⟩ := h.exponential i s t hst (-1) (by simp)
  simp only [one_mul,neg_one_mul,neg_sq,one_pow,mul_one] at i1 b1 i2 b2
  have hi := (i1.add i2).sub (integrable_const (μ := P) (2 : ℝ))
  calc ∫⁻ ω, ENNReal.ofReal ((W ω i t - W ω i s) ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (W ω i t - W ω i s) +
          Real.exp (-(W ω i t - W ω i s)) - 2) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (square_exp _)
    _ = ENNReal.ofReal (∫ ω, (Real.exp (W ω i t - W ω i s) +
          Real.exp (-(W ω i t - W ω i s)) - 2) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω =>
          (sq_nonneg _).trans (square_exp _))).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 := integral_sub (i1.add i2) (integrable_const (μ := P) (2 : ℝ))
        have e2 := integral_add i1 i2
        simp only [Pi.add_apply,integral_const,probReal_univ,one_smul] at e1
        rw [e1,e2]
        linarith

/-- No jump at a fixed time. -/
lemma sticky_left (h : StickyNoise P N W) (i : ℤ) (s : Time) :
    ∀ᵐ ω ∂P, leftLim (W ω i) s = W ω i s := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact ae_of_all _ fun ω => leftLim_eq_of_isBot fun _ => bot_le
  have hs : 0 < s := pos_iff_ne_zero.mpr hs
  obtain ⟨σ,-,hσ,hl⟩ := exists_seq_strictMono_tendsto' hs
  have hl' : Tendsto σ atTop (𝓝[<] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall fun m => (hσ m).2⟩
  let f : ℕ → Ω → ℝ≥0∞ := fun m ω => ENNReal.ofReal ((W ω i s - W ω i (σ m)) ^ 2)
  have hf (m : ℕ) : Measurable (f m) :=
    (((noise_value h i s).sub (noise_value h i (σ m))).pow_const 2).ennreal_ofReal
  have h0 : Tendsto (fun m => ∫⁻ ω, f m ω ∂P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => bot_le) fun m => sticky_square h i (hσ m).2.le
    have c : Continuous fun x : ℝ => 2 * Real.exp (Real.exp 1 / 2 * ((s : ℝ) - x)) - 2 := by
      fun_prop
    have := (ENNReal.continuous_ofReal.tendsto _).comp
      ((c.tendsto s).comp ((NNReal.continuous_coe.tendsto s).comp hl))
    simpa [Function.comp_def] using this
  have hz : ∫⁻ ω, liminf (fun m => f m ω) atTop ∂P = 0 :=
    le_antisymm ((lintegral_liminf_le hf).trans_eq h0.liminf_eq) bot_le
  have hz := (lintegral_eq_zero_iff (Measurable.liminf hf)).mp hz
  filter_upwards [hz,h.cadlag] with ω hω hc
  have hlim : Tendsto (fun m => f m ω) atTop
      (𝓝 (ENNReal.ofReal ((W ω i s - leftLim (W ω i) s) ^ 2))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds.sub (((hc i).tendsto_nhdsLT_leftLim s).comp hl')).pow 2)
  rw [hlim.liminf_eq] at hω
  have hω : (W ω i s - leftLim (W ω i) s) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hω
  have := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hω (sq_nonneg _))
  linarith

end Jump

section Transport

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {g : Ω → Ω'}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma map_through {β : Type*} [MeasurableSpace β] (hg : MeasurePreserving g P Q) {X : Ω' → β}
    (hX : Measurable X) : P.map (fun ω => X (g ω)) = Q.map X := by
  rw [← hg.map_eq,Measure.map_map hX hg.measurable]
  rfl

lemma family_through {ι β : Type*} [MeasurableSpace β] (hg : MeasurePreserving g P Q)
    {X : ι → Ω' → β} (hX : ∀ i, Measurable (X i)) :
    iIndepFun (fun i ω => X i (g ω)) P ↔ iIndepFun X Q := by
  have hX' (i : ι) : Measurable fun ω => X i (g ω) := (hX i).comp hg.measurable
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hX',iIndepFun_iff_map_fun_eq_infinitePi_map hX,
    map_through hg (X := fun ω i => X i ω) (Measurable.of_eval hX)]
  simp only [map_through hg (hX _)]

lemma pair_through {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (hg : MeasurePreserving g P Q) {X : Ω' → β} {Y : Ω' → γ} (hX : Measurable X)
    (hY : Measurable Y) :
    IndepFun (fun ω => X (g ω)) (fun ω => Y (g ω)) P ↔ IndepFun X Y Q := by
  have hX' : Measurable fun ω => X (g ω) := hX.comp hg.measurable
  have hY' : Measurable fun ω => Y (g ω) := hY.comp hg.measurable
  rw [indepFun_iff_map_prod_eq_prod_map_map hX'.aemeasurable hY'.aemeasurable,
    indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    map_through hg hX,map_through hg hY,
    map_through hg (X := fun ω => (X ω,Y ω)) (hX.prodMk hY)]

/-- A noise may be read on either side of a map that preserves the measure. The paths must be
good almost surely below, since this event need not be measurable. -/
lemma sticky_through (hg : MeasurePreserving g P Q) {N : Ω' → Counts} {W : Ω' → Noise}
    (hN : Measurable N) (hW : Measurable W)
    (pN : ∀ᵐ ω ∂Q, ∀ i, N ω i 0 = 0 ∧ Monotone (N ω i) ∧ IsCadlag (N ω i))
    (pW : ∀ᵐ ω ∂Q, ∀ i, IsCadlag (W ω i)) :
    StickyNoise P (fun ω => N (g ω)) (fun ω => W (g ω)) ↔ StickyNoise Q N W := by
  have vN (i : ℤ) (t : Time) : Measurable fun ω => N ω i t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply i).comp hN)
  have vW (i : ℤ) (t : Time) : Measurable fun ω => W ω i t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply i).comp hW)
  have law (i : ℤ) (s t : Time) (μ : Measure ℕ) :
      HasLaw (fun ω => N (g ω) i t - N (g ω) i s) μ P ↔
        HasLaw (fun ω => N ω i t - N ω i s) μ Q := by
    have hm := (vN i t).sub (vN i s)
    have e := map_through hg (X := fun ω => N ω i t - N ω i s) hm
    exact ⟨fun h => ⟨hm.aemeasurable,e ▸ h.map_eq⟩,
      fun h => ⟨(hm.comp hg.measurable).aemeasurable,e.trans h.map_eq⟩⟩
  have ex (i : ℤ) (s t : Time) (θ : ℝ) :
      Measurable fun ω => Real.exp (θ * (W ω i t - W ω i s)) :=
    (((vW i t).sub (vW i s)).const_mul θ).exp
  have int (i : ℤ) (s t : Time) (θ : ℝ) :
      Integrable (fun ω => Real.exp (θ * (W (g ω) i t - W (g ω) i s))) P ↔
        Integrable (fun ω => Real.exp (θ * (W ω i t - W ω i s))) Q :=
    hg.integrable_comp (ex i s t θ).aestronglyMeasurable
  have val (i : ℤ) (s t : Time) (θ : ℝ) :
      ∫ ω, Real.exp (θ * (W (g ω) i t - W (g ω) i s)) ∂P =
        ∫ ω, Real.exp (θ * (W ω i t - W ω i s)) ∂Q := by
    rw [← hg.map_eq,integral_map hg.measurable.aemeasurable
      (ex i s t θ).aestronglyMeasurable]
  have incN (i : ℤ) : HasIndepIncrements (fun t ω => N (g ω) i t) P ↔
      HasIndepIncrements (fun t ω => N ω i t) Q :=
    forall₃_congr fun k τ _ => family_through hg
      (X := fun (j : Fin k) ω => N ω i (τ j.succ) - N ω i (τ j.castSucc))
      fun j => (vN i _).sub (vN i _)
  have incW (i : ℤ) : HasIndepIncrements (fun t ω => W (g ω) i t) P ↔
      HasIndepIncrements (fun t ω => W ω i t) Q :=
    forall₃_congr fun k τ _ => family_through hg
      (X := fun (j : Fin k) ω => W ω i (τ j.succ) - W ω i (τ j.castSucc))
      fun j => (vW i _).sub (vW i _)
  have sN := family_through hg (X := fun i ω => N ω i) fun i => (measurable_pi_apply i).comp hN
  have sW := family_through hg (X := fun i ω => W ω i) fun i => (measurable_pi_apply i).comp hW
  constructor
  · rintro ⟨⟨-,-,h3,h4,h5⟩,-,h7,h8,-,h10,h11⟩
    exact ⟨⟨hN,pN,sN.mp h3,fun i => (incN i).mp (h4 i),
      fun i s t hst => (law i s t _).mp (h5 i s t hst)⟩,hW,(pair_through hg hN hW).mp h7,
      sW.mp h8,pW,fun i => (incW i).mp (h10 i),fun i s t hst θ hθ =>
        ⟨(int i s t θ).mp (h11 i s t hst θ hθ).1,val i s t θ ▸ (h11 i s t hst θ hθ).2⟩⟩
  · rintro ⟨⟨-,-,h3,h4,h5⟩,-,h7,h8,-,h10,h11⟩
    exact ⟨⟨hN.comp hg.measurable,hg.quasiMeasurePreserving.ae pN,sN.mpr h3,
      fun i => (incN i).mpr (h4 i),fun i s t hst => (law i s t _).mpr (h5 i s t hst)⟩,
      hW.comp hg.measurable,(pair_through hg hN hW).mpr h7,sW.mpr h8,
      hg.quasiMeasurePreserving.ae pW,fun i => (incW i).mpr (h10 i),fun i s t hst θ hθ =>
        ⟨(int i s t θ).mpr (h11 i s t hst θ hθ).1,
          (val i s t θ).trans_le (h11 i s t hst θ hθ).2⟩⟩

end Transport

end TetrominoDeposition.Mix
