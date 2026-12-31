/-
Probability bounds for the band level test family `Flevels`: on small-gap bands `Flevels`
is `univ` and its cost uses `W < smallW0`; on other bands `Flevels` is a finite union of
`lvPairFam` whose per-pair raw bounds sum via the union bound and `total_prob_absorb`.
All constants come before `α` and `b`.
-/

module

public import TetrominoDeposition.Mix.SlopeRange.BandBounds

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical
set_option maxHeartbeats 800000

namespace TetrominoDeposition.Mix.SlopeRange

open Graphical TetrominoDeposition.Mix
open Ages (Diagram)
open TetrominoDeposition.Mix.PlainSpace (levelBad levelBad_tail)
open Cell.SpatialTest (secant)

universe v

/-- `levelBad_tail` statement with fixed constants `A, c`. -/
def LevelTailSpec (A c : ℝ) : Prop :=
  ∀ (Ω' : Type v) [MeasurableSpace Ω'] (X' : Diagram Ω') (t' S' T' D' : ℝ),
    1 ≤ S' → S' < T' → T' ≤ t' → T' ≤ D' * S' → ∀ (i' : ℤ) (w' β' z' : ℝ),
    -(1 / 2 : ℝ) ≤ w' → w' < β' → β' < z' → z' ≤ (1 / 2 : ℝ) →
    ∀ Δ' : ℝ, 0 < Δ' → Δ' ≤ 1 →
      X'.law.real (levelBad X' t' S' T' i' w' β' z' (S' * Δ' / 16)) ≤
        400 * (2 + S') ^ A * Real.exp (-(c * (S' * Δ' ^ 2 / D')))

/-- Fixed multiplier and polynomial exponent after union-card folding. -/
def absM : ℝ := 100000

def absA (A : ℝ) : ℝ := A + 2

lemma bandPairs_card_le (ctx : SlopeCtx) (e : ℕ) : (bandPairs ctx e).card ≤ 8 * ctx.m := by
  unfold bandPairs
  rw [Finset.card_product, Finset.card_product]
  have h1 := bandFin_card_le_one ctx e
  have h2 := bondsOf_card_le ctx.i ctx.m
  have h3 : (Finset.univ : Finset Bool).card = 2 := by simp
  rw [h3]
  calc (bandFin ctx e).card * ((bondsOf ctx.i ctx.m).card * 2) =
        ((bandFin ctx e).card * (bondsOf ctx.i ctx.m).card) * 2 := by ring
    _ ≤ (1 * (2 * ctx.m)) * 2 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl
    _ ≤ 8 * ctx.m := by omega

/-- Fold a cardinality bound `Ic ≤ 8 R` into the polynomial factor `absM * (2+R)^(absA A)`. -/
lemma card_poly_fold {Ic R A : ℝ} (hR1 : 1 ≤ R) (hIcR : Ic ≤ 8 * R) :
    Ic * (10000 * (2 + R) ^ (A + 1)) ≤ absM * (2 + R) ^ (absA A) := by
  have hR0 : (0 : ℝ) < R := zero_lt_one.trans_le hR1
  have hrpow : (2 + R) * (2 + R) ^ (A + 1) = (2 + R) ^ (A + 2) := by
    calc (2 + R) * (2 + R) ^ (A + 1) = (2 + R) ^ (1 : ℝ) * (2 + R) ^ (A + 1) := by
          rw [Real.rpow_one]
      _ = (2 + R) ^ (1 + (A + 1)) := (Real.rpow_add (by linarith) _ _).symm
      _ = (2 + R) ^ (A + 2) := by congr 1; ring
  have hpoly : (80000 : ℝ) * R * (2 + R) ^ (A + 1) ≤ absM * (2 + R) ^ (absA A) := by
    calc (80000 : ℝ) * R * (2 + R) ^ (A + 1) =
          (80000 * R) * ((2 + R) ^ (A + 1)) := by ring
      _ ≤ (100000 * (2 + R)) * ((2 + R) ^ (A + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = absM * (2 + R) ^ (absA A) := by
          rw [show absM = (100000 : ℝ) from rfl, show absA A = A + 2 from rfl, ← hrpow]
          ring
  calc Ic * (10000 * (2 + R) ^ (A + 1)) = ((Ic * 10000)) * (2 + R) ^ (A + 1) := by ring
    _ ≤ (80000 * R) * (2 + R) ^ (A + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 80000 * R * (2 + R) ^ (A + 1) := by ring
    _ ≤ absM * (2 + R) ^ (absA A) := hpoly

/-- Non-small band probability bound, using the absorber pair `(CL, cL)` supplied from
`total_prob_absorb`. -/
theorem Flevels_prob_le_of_not_small {Ω : Type v} [MeasurableSpace Ω] (ctx : SlopeCtx)
    (X : Diagram Ω) (e : ℕ)
    (hlevel : LevelTailSpec.{v} ctx.A ctx.c_lvl)
    (hu : ∀ j, 0 < ctx.u (j + 1) ∧ ctx.u (j + 1) < ctx.β j ∧ ctx.β j < ctx.u j ∧ ctx.u j ≤ ctx.b / 2)
    (hρ : X.d = ctx.ρ) (hspX : X.speed = ctx.sp) (hmnX : ∀ p u, X.mean p u = ctx.mn p u)
    {CL cL : ℝ}
    (habsL : ∀ (b R q : ℝ), 0 < b → b ≤ 1 → 1 ≤ R → q ≤ 1 →
      q ≤ absM * (2 + R) ^ (absA ctx.A) *
            Real.exp (-(rateL ctx.P ctx.om (Dctx ctx) ctx.c_lvl ctx.c₂ *
              (b ^ (2 * ctx.P) * R ^ (1 - ctx.om / 2)))) +
          absM * (2 + R) ^ (absA ctx.A) *
            Real.exp (-(rateL2 (Dctx ctx) * R)) →
      q ≤ CL * Real.exp (-(cL * (b ^ (2 * ctx.P) * R ^ (1 - ctx.om)))))
    (hsm : ¬ smallBand ctx e) :
    X.law.real {ω | boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y e))
        (ctx.t - (dyadR ctx.Y e).toNNReal) ctx.t ω ∈ Flevels ctx (dyadR ctx.Y e) e} ≤
      CL * Real.exp (-(cL * (ctx.b ^ (2 * ctx.P) * (dyadR ctx.Y e) ^ (1 - ctx.om)))) := by
  have hR1 : 1 ≤ dyadR ctx.Y e := dyadR_one_le ctx.hY1 e
  have hYR : ctx.Y ≤ dyadR ctx.Y e := dyadR_Y_le (by linarith [ctx.hY1]) e
  have hIcardN : (bandPairs ctx e).card ≤ 8 * ctx.m := bandPairs_card_le ctx e
  have hIcardR : ((bandPairs ctx e).card : ℝ) ≤ 8 * dyadR ctx.Y e := by
    have h1 : ((bandPairs ctx e).card : ℝ) ≤ (8 * ctx.m : ℝ) := by exact_mod_cast hIcardN
    have hmR : (ctx.m : ℝ) ≤ dyadR ctx.Y e := le_trans ctx.hmY hYR
    linarith
  have hF_eq : {ω | boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y e))
        (ctx.t - (dyadR ctx.Y e).toNNReal) ctx.t ω ∈ Flevels ctx (dyadR ctx.Y e) e} =
      ⋃ p ∈ bandPairs ctx e, {ω | boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y e))
        (ctx.t - (dyadR ctx.Y e).toNNReal) ctx.t ω ∈ lvPairFam ctx (closeSites ctx.i (dyadR ctx.Y e)) p} := by
    simp only [Flevels, hsm, ↓reduceIte]
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  have hEach : ∀ p ∈ bandPairs ctx e, X.law.real {ω | boxInput (eClocks X) (sNoise X)
      (closeSites ctx.i (dyadR ctx.Y e)) (ctx.t - (dyadR ctx.Y e).toNNReal) ctx.t ω ∈
      lvPairFam ctx (closeSites ctx.i (dyadR ctx.Y e)) p} ≤
      10000 * (2 + dyadR ctx.Y e) ^ (ctx.A + 1) *
          Real.exp (-(rateL ctx.P ctx.om (Dctx ctx) ctx.c_lvl ctx.c₂ *
            (ctx.b ^ (2 * ctx.P) * dyadR ctx.Y e ^ (1 - ctx.om / 2)))) +
        10000 * (2 + dyadR ctx.Y e) ^ (ctx.A + 1) *
          Real.exp (-(rateL2 (Dctx ctx) * dyadR ctx.Y e)) := by
    intro p hp
    obtain ⟨hj, -⟩ := Finset.mem_product.mp hp
    have hbond : p.2.1 ∈ bondsOf ctx.i ctx.m := (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1
    obtain ⟨hfit, hRband, hst⟩ := (mem_bandFin ctx).mp hj
    have hfit' : CfitOf (Dctx ctx) * scaleS ctx.Y (Dctx ctx) p.1 ≤ dyadR ctx.Y e := hfit
    have hRband' : dyadR ctx.Y e ≤ 2 * CfitOf (Dctx ctx) * scaleS ctx.Y (Dctx ctx) p.1 := hRband
    have hst' : scaleS ctx.Y (Dctx ctx) p.1 < ctx.tval := hst
    obtain ⟨hw, hwβ, hβz, hz⟩ := pair_slope_bounds ctx p.1 p.2.2 (hu p.1)
    have hD4 : 4 < Dctx ctx := Dctx_gt_four ctx
    have hΔ0 : 0 < deltaOf ctx.c₂ ctx.b ctx.P p.1 := deltaOf_pos ctx.hc₂ ctx.hb p.1
    have hΔ1 : deltaOf ctx.c₂ ctx.b ctx.P p.1 ≤ 1 :=
      deltaOf_le_one ctx.hc₂ ctx.hc₂1 ctx.hb ctx.hb1 (by linarith [ctx.hP]) p.1
    have hS1 : 1 ≤ ctxS ctx p.1 := ctxS_one_le ctx p.1
    have hTt : ctxAge ctx (p.1 + 1) ≤ ctx.tval := ctxAge_le_t ctx (p.1 + 1)
    have hTD : ctxAge ctx (p.1 + 1) ≤ Dctx ctx * ctxS ctx p.1 := ctxAge_le_DS ctx p.1
    have hST : ctxS ctx p.1 < ctxAge ctx (p.1 + 1) := by
      have hTmin : ctxAge ctx (p.1 + 1) = min ctx.tval (ctxS ctx (p.1 + 1)) := rfl
      rw [hTmin]
      refine lt_min hst ?_
      have hss := ctxS_succ ctx p.1
      have hmul := mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ Dctx ctx by linarith [Dctx_gt_four ctx]) (ctxS_pos ctx p.1).le
      nlinarith [hss, hmul]
    have hBadTail := hlevel Ω X ctx.tval (ctxS ctx p.1) (ctxAge ctx (p.1 + 1)) (Dctx ctx)
      hS1 hST hTt hTD p.2.1
      (pairW ctx.u p.1 p.2.2) (pairB ctx.u ctx.β p.1 p.2.2) (pairZ ctx.u p.1 p.2.2)
      hw hwβ hβz hz (deltaOf ctx.c₂ ctx.b ctx.P p.1) hΔ0 hΔ1
    exact lvBox_raw_bound (X := X) (D := Dctx ctx) (R := dyadR ctx.Y e) (t := ctx.t)
      (i := ctx.i) (bond := p.2.1) (j := p.1) (m := ctx.m)
      ctx.hP ctx.hom ctx.homlt hD4 (Dctx_eq ctx) ctx.hc₂ ctx.hc₂1 ctx.hc_lvl ctx.hA
      ctx.hb ctx.hb1 ctx.hY1 ctx.hmY (mem_bondsOf hbond) hρ hspX hmnX
      hfit' hRband' hst' ctx.htval hw hwβ hβz hz hBadTail
  have hU := real_biUnion_le X.law (bandPairs ctx e)
    (fun p => {ω | boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y e))
      (ctx.t - (dyadR ctx.Y e).toNNReal) ctx.t ω ∈ lvPairFam ctx (closeSites ctx.i (dyadR ctx.Y e)) p})
    (q := 10000 * (2 + dyadR ctx.Y e) ^ (ctx.A + 1) *
        Real.exp (-(rateL ctx.P ctx.om (Dctx ctx) ctx.c_lvl ctx.c₂ *
          (ctx.b ^ (2 * ctx.P) * dyadR ctx.Y e ^ (1 - ctx.om / 2)))) +
      10000 * (2 + dyadR ctx.Y e) ^ (ctx.A + 1) * Real.exp (-(rateL2 (Dctx ctx) * dyadR ctx.Y e))) hEach
  rw [← hF_eq] at hU
  set E1 := Real.exp (-(rateL ctx.P ctx.om (Dctx ctx) ctx.c_lvl ctx.c₂ *
    (ctx.b ^ (2 * ctx.P) * dyadR ctx.Y e ^ (1 - ctx.om / 2)))) with hE1def
  set E2 := Real.exp (-(rateL2 (Dctx ctx) * dyadR ctx.Y e)) with hE2def
  have hterm1 : ((bandPairs ctx e).card : ℝ) *
      (10000 * (2 + dyadR ctx.Y e) ^ (ctx.A + 1) * E1) ≤
      absM * (2 + dyadR ctx.Y e) ^ (absA ctx.A) * E1 := by
    calc ((bandPairs ctx e).card : ℝ) * (10000 * (2 + dyadR ctx.Y e) ^ (ctx.A + 1) * E1)
        = (((bandPairs ctx e).card : ℝ) * (10000 * (2 + dyadR ctx.Y e) ^ (ctx.A + 1))) * E1 := by ring
      _ ≤ (absM * (2 + dyadR ctx.Y e) ^ (absA ctx.A)) * E1 :=
          mul_le_mul_of_nonneg_right (card_poly_fold (A := ctx.A) hR1 hIcardR) (Real.exp_pos _).le
  have hterm2 : ((bandPairs ctx e).card : ℝ) *
      (10000 * (2 + dyadR ctx.Y e) ^ (ctx.A + 1) * E2) ≤
      absM * (2 + dyadR ctx.Y e) ^ (absA ctx.A) * E2 := by
    calc ((bandPairs ctx e).card : ℝ) * (10000 * (2 + dyadR ctx.Y e) ^ (ctx.A + 1) * E2)
        = (((bandPairs ctx e).card : ℝ) * (10000 * (2 + dyadR ctx.Y e) ^ (ctx.A + 1))) * E2 := by ring
      _ ≤ (absM * (2 + dyadR ctx.Y e) ^ (absA ctx.A)) * E2 :=
          mul_le_mul_of_nonneg_right (card_poly_fold (A := ctx.A) hR1 hIcardR) (Real.exp_pos _).le
  have hinput : X.law.real {ω | boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y e))
        (ctx.t - (dyadR ctx.Y e).toNNReal) ctx.t ω ∈ Flevels ctx (dyadR ctx.Y e) e} ≤
      absM * (2 + dyadR ctx.Y e) ^ (absA ctx.A) * E1 +
        absM * (2 + dyadR ctx.Y e) ^ (absA ctx.A) * E2 := by
    have hU2 := hU
    rw [mul_add] at hU2
    exact hU2.trans (add_le_add hterm1 hterm2)
  exact habsL ctx.b (dyadR ctx.Y e) _ ctx.hb ctx.hb1 hR1 measureReal_le_one hinput

/-- Small band (`Flevels = univ`) probability bound with rate `c` and constant `exp(c * W₀)`. -/
theorem Flevels_prob_le_of_small {Ω : Type v} [MeasurableSpace Ω] (ctx : SlopeCtx)
    (X : Diagram Ω) (e : ℕ) {c : ℝ} (hc : 0 < c) (hsm : smallBand ctx e) :
    X.law.real {ω | boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y e))
        (ctx.t - (dyadR ctx.Y e).toNNReal) ctx.t ω ∈ Flevels ctx (dyadR ctx.Y e) e} ≤
      Real.exp (c * smallW0 ctx) *
        Real.exp (-(c * (ctx.b ^ (2 * ctx.P) * (dyadR ctx.Y e) ^ (1 - ctx.om)))) := by
  have hR1 : 1 ≤ dyadR ctx.Y e := dyadR_one_le ctx.hY1 e
  unfold smallBand at hsm
  obtain ⟨j, hj, hsmj⟩ := hsm
  obtain ⟨hfit, hRband, -⟩ := (mem_bandFin ctx).mp hj
  have hW := small_W_bound ctx hR1 hfit hRband hsmj
  have h1 : X.law.real {ω | boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y e))
        (ctx.t - (dyadR ctx.Y e).toNNReal) ctx.t ω ∈ Flevels ctx (dyadR ctx.Y e) e} ≤ 1 :=
    measureReal_le_one
  exact h1.trans (one_le_small_exp hc hW)

end TetrominoDeposition.Mix.SlopeRange
