/-
Probability bound for `boxEvent` and assembly of `UniformSpatialSlope`,
`UniformSpatialSlopeOne` and `UniformRange` from the pre-space secant inputs.
-/

module

public import TetrominoDeposition.Mix.SlopeRange.SlopeCover
public import TetrominoDeposition.Mix.SlopeRange.RangeBridge
public import TetrominoDeposition.Mix.SlopeRange.PreSpaceSecants

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical
set_option maxHeartbeats 800000

namespace TetrominoDeposition.Mix.SlopeRange

open Graphical TetrominoDeposition.Mix
open Ages (Diagram)
open Cell.SpatialTest (secant)
open TetrominoDeposition.Mix.PlainSpace (levelBad_tail)

universe v

/-- Level part of the dyadic box event. -/
def Lpart {Ω : Type*} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω) (e : ℕ) : Set Ω :=
  {ω | boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y e))
    (ctx.t - (dyadR ctx.Y e).toNNReal) ctx.t ω ∈ Flevels ctx (dyadR ctx.Y e) e}

/-- Bottom part of the dyadic box event. -/
def Bpart {Ω : Type*} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω) (e : ℕ) : Set Ω :=
  {ω | boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y e))
    (ctx.t - (dyadR ctx.Y e).toNNReal) ctx.t ω ∈
    FbotIf ctx (closeSites ctx.i (dyadR ctx.Y e)) e}

lemma boxEvent_eq_Lpart_union_Bpart {Ω : Type*} [MeasurableSpace Ω] (ctx : SlopeCtx)
    (X : Diagram Ω) (e : ℕ) : boxEvent ctx X e = Lpart ctx X e ∪ Bpart ctx X e := by
  ext ω
  simp only [boxEvent, Lpart, Bpart, Fbox, Set.mem_ofPred_eq, Set.mem_union]

/-- Final constant and rate formulas. -/
def finC (CL cL CB : ℝ) (W0 : ℝ) : ℝ := max CL (Real.exp (cL * W0)) + CB

def finc (cL cB : ℝ) : ℝ := min cL cB

lemma finC_pos {CL cL CB W0 : ℝ} (hCL : 0 < CL) (hCB : 0 < CB) : 0 < finC CL cL CB W0 := by
  unfold finC
  have hmax : 0 < max CL (Real.exp (cL * W0)) := lt_of_lt_of_le hCL (le_max_left _ _)
  linarith

lemma finc_pos {cL cB : ℝ} (hcL : 0 < cL) (hcB : 0 < cB) : 0 < finc cL cB := lt_min hcL hcB

lemma Lpart_prob_le {Ω : Type v} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω) (e : ℕ)
    (hlevel : LevelTailSpec.{v} ctx.A ctx.c_lvl)
    (hu : ∀ j, 0 < ctx.u (j + 1) ∧ ctx.u (j + 1) < ctx.β j ∧ ctx.β j < ctx.u j ∧ ctx.u j ≤ ctx.b / 2)
    (hρ : X.d = ctx.ρ) (hspX : X.speed = ctx.sp) (hmnX : ∀ p u, X.mean p u = ctx.mn p u)
    {CL cL : ℝ} (hcL : 0 < cL)
    (habsL : ∀ (b R q : ℝ), 0 < b → b ≤ 1 → 1 ≤ R → q ≤ 1 →
      q ≤ absM * (2 + R) ^ (absA ctx.A) *
            Real.exp (-(rateL ctx.P ctx.om (Dctx ctx) ctx.c_lvl ctx.c₂ *
              (b ^ (2 * ctx.P) * R ^ (1 - ctx.om / 2)))) +
          absM * (2 + R) ^ (absA ctx.A) *
            Real.exp (-(rateL2 (Dctx ctx) * R)) →
      q ≤ CL * Real.exp (-(cL * (b ^ (2 * ctx.P) * R ^ (1 - ctx.om))))) :
    X.law.real (Lpart ctx X e) ≤
      max CL (Real.exp (cL * smallW0 ctx)) *
        Real.exp (-(cL * (ctx.b ^ (2 * ctx.P) * (dyadR ctx.Y e) ^ (1 - ctx.om)))) := by
  by_cases hsm : smallBand ctx e
  · have h1 := Flevels_prob_le_of_small ctx X e hcL hsm
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · have h1 := Flevels_prob_le_of_not_small ctx X e hlevel hu hρ hspX hmnX habsL hsm
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

lemma Bpart_prob_le {Ω : Type v} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω) (e : ℕ)
    (hρ : X.d = ctx.ρ) (hmnX : ∀ p u, X.mean p u = ctx.mn p u)
    (hu0 : 0 < ctx.u 0) (hu0' : ctx.u 0 ≤ 1 / 2)
    {CB cB : ℝ} (hCB : 0 < CB)
    (habsB : ∀ (b R q : ℝ), 0 < b → b ≤ 1 → 1 ≤ R → q ≤ 1 →
      q ≤ absM * (2 + R) ^ (absA ctx.A) *
            Real.exp (-(botRate1 * (b ^ (2 * ctx.P) * R ^ (1 - ctx.om / 2)))) +
          absM * (2 + R) ^ (absA ctx.A) *
            Real.exp (-(botRate2 * R)) →
      q ≤ CB * Real.exp (-(cB * (b ^ (2 * ctx.P) * R ^ (1 - ctx.om))))) :
    X.law.real (Bpart ctx X e) ≤
      CB * Real.exp (-(cB * (ctx.b ^ (2 * ctx.P) * (dyadR ctx.Y e) ^ (1 - ctx.om)))) := by
  by_cases hcond : (0 < (ctx.t : ℝ)) ∧ e = eBotIdx
  · obtain ⟨htpos, heb⟩ := hcond
    subst e
    have hB_eq : Bpart ctx X eBotIdx =
        {ω | boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y eBotIdx))
          (ctx.t - (dyadR ctx.Y eBotIdx).toNNReal) ctx.t ω ∈
          botBoxFam ctx (closeSites ctx.i (dyadR ctx.Y eBotIdx))} := by
      have hcond2 : (0 < (ctx.t : ℝ)) ∧ eBotIdx = eBotIdx := ⟨htpos, rfl⟩
      ext ω
      simp [Bpart, FbotIf, hcond2]
    rw [hB_eq]
    exact Fbot_prob_le ctx X htpos hρ hmnX hu0 hu0' habsB
  · have hB_empty : Bpart ctx X e = (∅ : Set Ω) := by
      ext ω
      rw [Set.mem_empty_iff_false]
      constructor
      · intro hω
        simp only [Bpart, Set.mem_ofPred_eq] at hω
        simp only [FbotIf, hcond, ↓reduceIte] at hω
        simp at hω
      · exact fun h => h.elim
    rw [hB_empty, measureReal_empty]
    exact mul_nonneg hCB.le (Real.exp_pos _).le

lemma boxEvent_prob_le {Ω : Type v} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω) (e : ℕ)
    (hlevel : LevelTailSpec.{v} ctx.A ctx.c_lvl)
    (hu : ∀ j, 0 < ctx.u (j + 1) ∧ ctx.u (j + 1) < ctx.β j ∧ ctx.β j < ctx.u j ∧ ctx.u j ≤ ctx.b / 2)
    (hρ : X.d = ctx.ρ) (hspX : X.speed = ctx.sp) (hmnX : ∀ p u, X.mean p u = ctx.mn p u)
    (hu0 : 0 < ctx.u 0) (hu0' : ctx.u 0 ≤ 1 / 2)
    {CL cL CB cB : ℝ} (hCL : 0 < CL) (hcL : 0 < cL) (hCB : 0 < CB) (hcB : 0 < cB)
    (habsL : ∀ (b R q : ℝ), 0 < b → b ≤ 1 → 1 ≤ R → q ≤ 1 →
      q ≤ absM * (2 + R) ^ (absA ctx.A) *
            Real.exp (-(rateL ctx.P ctx.om (Dctx ctx) ctx.c_lvl ctx.c₂ *
              (b ^ (2 * ctx.P) * R ^ (1 - ctx.om / 2)))) +
          absM * (2 + R) ^ (absA ctx.A) *
            Real.exp (-(rateL2 (Dctx ctx) * R)) →
      q ≤ CL * Real.exp (-(cL * (b ^ (2 * ctx.P) * R ^ (1 - ctx.om)))))
    (habsB : ∀ (b R q : ℝ), 0 < b → b ≤ 1 → 1 ≤ R → q ≤ 1 →
      q ≤ absM * (2 + R) ^ (absA ctx.A) *
            Real.exp (-(botRate1 * (b ^ (2 * ctx.P) * R ^ (1 - ctx.om / 2)))) +
          absM * (2 + R) ^ (absA ctx.A) *
            Real.exp (-(botRate2 * R)) →
      q ≤ CB * Real.exp (-(cB * (b ^ (2 * ctx.P) * R ^ (1 - ctx.om))))) :
    X.law.real (boxEvent ctx X e) ≤
      finC CL cL CB (smallW0 ctx) *
        Real.exp (-(finc cL cB * ctx.b ^ (2 * ctx.P) * (dyadR ctx.Y e) ^ (1 - ctx.om))) := by
  have hL := Lpart_prob_le ctx X e hlevel hu hρ hspX hmnX hcL habsL
  have hB := Bpart_prob_le ctx X e hρ hmnX hu0 hu0' hCB habsB
  have hCLmax : (0 : ℝ) < max CL (Real.exp (cL * smallW0 ctx)) :=
    lt_of_lt_of_le hCL (le_max_left _ _)
  have hW : (0 : ℝ) ≤ ctx.b ^ (2 * ctx.P) * (dyadR ctx.Y e) ^ (1 - ctx.om) :=
    mul_nonneg (Real.rpow_pos_of_pos ctx.hb (2 * ctx.P)).le
      (Real.rpow_nonneg (dyadR_pos (by linarith [ctx.hY1]) e).le _)
  have hcomb := add_exp_le hCLmax hcL hCB hcB hW hL hB
  rw [boxEvent_eq_Lpart_union_Bpart]
  refine (measureReal_union_le _ _).trans ?_
  have hexp : finc cL cB * (ctx.b ^ (2 * ctx.P) * (dyadR ctx.Y e) ^ (1 - ctx.om)) =
      finc cL cB * ctx.b ^ (2 * ctx.P) * (dyadR ctx.Y e) ^ (1 - ctx.om) := by
    unfold finc
    ring
  rw [← hexp]
  exact hcomb

/-- Per-box measurable test family assembly given pre-space slopes and centres. -/
theorem spatialBoxes_of_ctx {α : unitInterval} (ctx : SlopeCtx)
    (hlevel : LevelTailSpec.{v} ctx.A ctx.c_lvl)
    (huAll : ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α → ∀ j : ℕ,
      0 < ctx.u (j + 1) ∧ ctx.u (j + 1) < ctx.β j ∧ ctx.β j < ctx.u j ∧ ctx.u j ≤ ctx.b / 2)
    (hsecAll : ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α → ∀ j : ℕ,
      deltaOf ctx.c₂ ctx.b ctx.P j ≤ min (ctx.β j - ctx.u (j + 1)) (ctx.u j - ctx.β j) *
        (secant X.speed (ctx.β j) (ctx.u j) - secant X.speed (ctx.u (j + 1)) (ctx.β j)))
    (hdα : ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α → X.d = ctx.ρ)
    (hspα : ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α → X.speed = ctx.sp)
    (hmnα : ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α →
      ∀ p u, X.mean p u = ctx.mn p u)
    {x : ℝ} (hx : 0 ≤ x) (hYx : ctx.Y = (ctx.m : ℝ) + x)
    {CL cL CB cB : ℝ} (hCL : 0 < CL) (hcL : 0 < cL) (hCB : 0 < CB) (hcB : 0 < cB)
    (habsL : ∀ (b R q : ℝ), 0 < b → b ≤ 1 → 1 ≤ R → q ≤ 1 →
      q ≤ absM * (2 + R) ^ (absA ctx.A) *
            Real.exp (-(rateL ctx.P ctx.om (Dctx ctx) ctx.c_lvl ctx.c₂ *
              (b ^ (2 * ctx.P) * R ^ (1 - ctx.om / 2)))) +
          absM * (2 + R) ^ (absA ctx.A) *
            Real.exp (-(rateL2 (Dctx ctx) * R)) →
      q ≤ CL * Real.exp (-(cL * (b ^ (2 * ctx.P) * R ^ (1 - ctx.om)))))
    (habsB : ∀ (b R q : ℝ), 0 < b → b ≤ 1 → 1 ≤ R → q ≤ 1 →
      q ≤ absM * (2 + R) ^ (absA ctx.A) *
            Real.exp (-(botRate1 * (b ^ (2 * ctx.P) * R ^ (1 - ctx.om / 2)))) +
          absM * (2 + R) ^ (absA ctx.A) *
            Real.exp (-(botRate2 * R)) →
      q ≤ CB * Real.exp (-(cB * (b ^ (2 * ctx.P) * R ^ (1 - ctx.om))))) :
    (∀ e, MeasurableSet (Fbox ctx e)) ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α →
      (∀ᵐ ω ∂X.law, (∃ j : ℤ, |j - ctx.i| ≤ ctx.m ∧
        ctx.b * (ctx.m : ℝ) + x < |X.score 0 (ctx.t : ℝ) 0 j ω - X.score 0 (ctx.t : ℝ) 0 ctx.i ω|) →
          ∃ e, ω ∈ {ω | boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y e))
            (ctx.t - (dyadR ctx.Y e).toNNReal) ctx.t ω ∈ Fbox ctx e}) ∧
      ∀ e, X.law.real {ω | boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y e))
        (ctx.t - (dyadR ctx.Y e).toNNReal) ctx.t ω ∈ Fbox ctx e} ≤
        finC CL cL CB (smallW0 ctx) *
          Real.exp (-(finc cL cB * ctx.b ^ (2 * ctx.P) * (dyadR ctx.Y e) ^ (1 - ctx.om))) := by
  refine ⟨Fbox_measurable ctx, ?_⟩
  intro S _ X hXα
  have huX := huAll S X hXα
  have hsecX := hsecAll S X hXα
  have hρX := hdα S X hXα
  have hspX := hspα S X hXα
  have hmnX := hmnα S X hXα
  have h0 := huX 0
  have hu0 : 0 < ctx.u 0 := by
    have h1 := h0.1
    have h2 := h0.2.1
    have h3 := h0.2.2.1
    linarith
  have hu0' : ctx.u 0 ≤ 1 / 2 := by
    have h4 := h0.2.2.2
    have hb1 := ctx.hb1
    linarith
  refine ⟨?_, ?_⟩
  · exact boxEvent_cover ctx X hx hYx hρX hspX hmnX huX hsecX
  · intro e
    exact boxEvent_prob_le ctx X e hlevel huX hρX hspX hmnX hu0 hu0' hCL hcL hCB hcB habsL habsB

/-- `UniformSpatialSlope` from the pre-space `KSecantsAll` secant sequences. -/
theorem uniformSpatialSlope_of_kSecantsAll (hA : KSecantsAll.{v}) : UniformSpatialSlope.{v} := by
  obtain ⟨P, c₀, hP, hc₀, hsec⟩ := kSecantsAll_pre_space hA
  obtain ⟨A, c_lvl, hA1, hc_lvl, -, hlevel⟩ := levelBad_tail.{v}
  have hc₂ : (0 : ℝ) < min 1 c₀ := lt_min one_pos hc₀
  have hc₂1 : min 1 c₀ ≤ 1 := min_le_left _ _
  have hc₂le : min 1 c₀ ≤ c₀ := min_le_right _ _
  refine ⟨2 * P, by linarith, ?_⟩
  intro om hom homlt
  have hom1 : (0 : ℝ) < om / 2 := by linarith
  have hsub : om / 2 < om := by linarith
  have hD4 : 4 < Dcov P om := Dcov_gt_four hP hom homlt
  have hMabs : (0 : ℝ) < absM := by unfold absM; norm_num
  have hAabs : (0 : ℝ) ≤ absA A := by unfold absA; linarith
  have hlL : 0 < rateL P om (Dcov P om) c_lvl (min 1 c₀) :=
    rateL_pos (P := P) (om := om) (D := Dcov P om) (c_lvl := c_lvl) (c₂ := min 1 c₀)
      hP hom homlt hD4 hc_lvl hc₂
  have hlL2 : 0 < rateL2 (Dcov P om) := rateL2_pos (by linarith [hD4])
  obtain ⟨CL, cL, hCL, hcL, habsL⟩ := total_prob_absorb (P := P) (om := om) (om1 := om / 2)
    (A := absA A) (M := absM) (l := rateL P om (Dcov P om) c_lvl (min 1 c₀)) (l₂ := rateL2 (Dcov P om))
    (by linarith) hom homlt hom1 hsub hAabs hMabs hlL hlL2
  obtain ⟨CB, cB, hCB, hcB, habsB⟩ := total_prob_absorb (P := P) (om := om) (om1 := om / 2)
    (A := absA A) (M := absM) (l := botRate1) (l₂ := botRate2)
    (by linarith) hom homlt hom1 hsub hAabs hMabs botRate1_pos botRate2_pos
  let W₀ := (2 * CfitOf (Dcov P om)) ^ (1 - om) / (min 1 c₀) ^ 2
  refine ⟨finC CL cL CB W₀, finc cL cB, finC_pos hCL hCB, finc_pos hcL hcB, ?_⟩
  intro α hα b hb hb1 t i m hm x hx
  have hY1 : (1 : ℝ) ≤ (m : ℝ) + x := by
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  obtain ⟨u, β, huX⟩ := hsec α hα b (Set.mem_Ioc.mpr ⟨hb, hb1⟩)
  obtain ⟨ρ, sp, mn, hdα, hspα, hmnα⟩ := preSpaceParams.{v} α hα
  let ctx : SlopeCtx := {
    P := P, c₂ := min 1 c₀, A := A, c_lvl := c_lvl, om := om, b := b,
    Y := (m : ℝ) + x, tval := (t : ℝ), t := t, i := i, m := m, ρ := ρ,
    sp := sp, mn := mn, u := u, β := β,
    hP := hP, hc₂ := hc₂, hc₂1 := hc₂1, hA := hA1, hc_lvl := hc_lvl,
    hom := hom, homlt := homlt, hb := hb, hb1 := hb1, hY1 := hY1,
    hmY := by linarith, htval := rfl }
  have huAll : ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α → ∀ j : ℕ,
      0 < ctx.u (j + 1) ∧ ctx.u (j + 1) < ctx.β j ∧ ctx.β j < ctx.u j ∧ ctx.u j ≤ ctx.b / 2 := by
    intro S _ X hXα j
    have h := (huX S X hXα j)
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hsecAll : ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α → ∀ j : ℕ,
      deltaOf ctx.c₂ ctx.b ctx.P j ≤ min (ctx.β j - ctx.u (j + 1)) (ctx.u j - ctx.β j) *
        (secant X.speed (ctx.β j) (ctx.u j) - secant X.speed (ctx.u (j + 1)) (ctx.β j)) := by
    intro S _ X hXα j
    have h := (huX S X hXα j).2.2.2.2
    dsimp only [ctx]
    unfold deltaOf
    refine le_trans ?_ h
    have hbP0 := Real.rpow_pos_of_pos hb P
    have h20 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(P * (j : ℝ)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₂le hbP0.le) h20.le
  have hsp := spatialBoxes_of_ctx ctx (x := x) hlevel huAll hsecAll hdα hspα hmnα hx (by rfl)
    hCL hcL hCB hcB habsL habsB
  refine ⟨Fbox ctx, hsp.1, ?_⟩
  intro S _ X hXα
  dsimp only
  exact hsp.2 S X hXα

/-- `UniformSpatialSlopeOne` from the `KSecantInput`. -/
theorem uniformSpatialSlopeOne_of_kSecantInput (hK : KSecantInput.{v}) :
    UniformSpatialSlopeOne.{v} := by
  obtain ⟨P, c₀, hP, hc₀, hsecK⟩ := kSecantInput_pre_space hK
  obtain ⟨A, c_lvl, hA1, hc_lvl, -, hlevel⟩ := levelBad_tail.{v}
  have hc₂ : (0 : ℝ) < min 1 c₀ := lt_min one_pos hc₀
  have hc₂1 : min 1 c₀ ≤ 1 := min_le_left _ _
  have hc₂le : min 1 c₀ ≤ c₀ := min_le_right _ _
  refine ⟨2 * P, by linarith, ?_⟩
  intro om hom homlt
  have hom1 : (0 : ℝ) < om / 2 := by linarith
  have hsub : om / 2 < om := by linarith
  have hD4 : 4 < Dcov P om := Dcov_gt_four hP hom homlt
  have hMabs : (0 : ℝ) < absM := by unfold absM; norm_num
  have hAabs : (0 : ℝ) ≤ absA A := by unfold absA; linarith
  have hlL : 0 < rateL P om (Dcov P om) c_lvl (min 1 c₀) :=
    rateL_pos (P := P) (om := om) (D := Dcov P om) (c_lvl := c_lvl) (c₂ := min 1 c₀)
      hP hom homlt hD4 hc_lvl hc₂
  have hlL2 : 0 < rateL2 (Dcov P om) := rateL2_pos (by linarith [hD4])
  obtain ⟨CL, cL, hCL, hcL, habsL⟩ := total_prob_absorb (P := P) (om := om) (om1 := om / 2)
    (A := absA A) (M := absM) (l := rateL P om (Dcov P om) c_lvl (min 1 c₀)) (l₂ := rateL2 (Dcov P om))
    (by linarith) hom homlt hom1 hsub hAabs hMabs hlL hlL2
  obtain ⟨CB, cB, hCB, hcB, habsB⟩ := total_prob_absorb (P := P) (om := om) (om1 := om / 2)
    (A := absA A) (M := absM) (l := botRate1) (l₂ := botRate2)
    (by linarith) hom homlt hom1 hsub hAabs hMabs botRate1_pos botRate2_pos
  let W₀ := (2 * CfitOf (Dcov P om)) ^ (1 - om) / (min 1 c₀) ^ 2
  refine ⟨finC CL cL CB W₀, finc cL cB, finC_pos hCL hCB, finc_pos hcL hcB, ?_⟩
  intro α hα t i m hm x hx
  have hY1 : (1 : ℝ) ≤ (m : ℝ) + x := by
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  obtain ⟨u, β, huX⟩ := hsecK α hα
  obtain ⟨ρ, sp, mn, hdα, hspα, hmnα⟩ := preSpaceParams.{v} α hα
  let ctx : SlopeCtx := {
    P := P, c₂ := min 1 c₀, A := A, c_lvl := c_lvl, om := om, b := (1 : ℝ),
    Y := (m : ℝ) + x, tval := (t : ℝ), t := t, i := i, m := m, ρ := ρ,
    sp := sp, mn := mn, u := u, β := β,
    hP := hP, hc₂ := hc₂, hc₂1 := hc₂1, hA := hA1, hc_lvl := hc_lvl,
    hom := hom, homlt := homlt, hb := one_pos, hb1 := le_rfl, hY1 := hY1,
    hmY := by linarith, htval := rfl }
  have huAll : ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α → ∀ j : ℕ,
      0 < ctx.u (j + 1) ∧ ctx.u (j + 1) < ctx.β j ∧ ctx.β j < ctx.u j ∧ ctx.u j ≤ ctx.b / 2 := by
    intro S _ X hXα j
    have h := huX S X hXα j
    dsimp only [ctx]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hsecAll : ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α → ∀ j : ℕ,
      deltaOf ctx.c₂ ctx.b ctx.P j ≤ min (ctx.β j - ctx.u (j + 1)) (ctx.u j - ctx.β j) *
        (secant X.speed (ctx.β j) (ctx.u j) - secant X.speed (ctx.u (j + 1)) (ctx.β j)) := by
    intro S _ X hXα j
    have h := (huX S X hXα j).2.2.2.2
    dsimp only [ctx]
    unfold deltaOf
    rw [Real.one_rpow, mul_one]
    refine le_trans ?_ h
    exact mul_le_mul_of_nonneg_right hc₂le
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(P * (j : ℝ)))).le
  have hsp := spatialBoxes_of_ctx ctx (x := x) hlevel huAll hsecAll hdα hspα hmnα hx (by rfl)
    hCL hcL hCB hcB habsL habsB
  refine ⟨Fbox ctx, hsp.1, ?_⟩
  intro S _ X hXα
  dsimp only
  exact hsp.2 S X hXα

/-- `UniformRange` from `KSecantInput` via `uniformRange_of_slopeOne`. -/
theorem uniformRange_of_kSecantInput (hK : KSecantInput.{v}) : UniformRange.{v} :=
  TetrominoDeposition.Mix.uniformRange_of_slopeOne (uniformSpatialSlopeOne_of_kSecantInput hK)

end TetrominoDeposition.Mix.SlopeRange
