/-
Context bundle and dyadic band level-test definitions shared by the proofs of
`UniformSpatialSlope` and `UniformSpatialSlopeOne`: pair-level test families (`Bool` sign
for `up`/`dn` slopes), band box set `Flevels e` (the sure set on small-gap bands),
measurability, pair slope bounds and the small-gap `W` bound.
-/

module

public import TetrominoDeposition.Mix.SlopeRange.LevelUnion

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

/-- Finite intersection of almost-sure facts over a `Finset`. -/
lemma ae_all_of_finset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {α : Type*}
    (s : Finset α) (p : α → Ω → Prop) (h : ∀ x ∈ s, ∀ᵐ ω ∂μ, p x ω) :
    ∀ᵐ ω ∂μ, ∀ x ∈ s, p x ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      filter_upwards [h a (by simp), ih (fun x hx => h x (by simp [hx]))] with ω h1 h2 x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h1
      · exact h2 x hx'

/-- Bundled parameters for one fraction-independent spatial proof at fixed `P, om` etc. -/
structure SlopeCtx where
  P : ℝ
  c₂ : ℝ
  A : ℝ
  c_lvl : ℝ
  om : ℝ
  b : ℝ
  Y : ℝ
  tval : ℝ
  t : Graphical.Time
  i : ℤ
  m : ℕ
  ρ : ℝ
  sp : ℝ → ℝ
  mn : ℝ → ℝ → ℝ
  u : ℕ → ℝ
  β : ℕ → ℝ
  hP : 1 ≤ P
  hc₂ : 0 < c₂
  hc₂1 : c₂ ≤ 1
  hA : 1 ≤ A
  hc_lvl : 0 < c_lvl
  hom : 0 < om
  homlt : om < 1
  hb : 0 < b
  hb1 : b ≤ 1
  hY1 : 1 ≤ Y
  hmY : (m : ℝ) ≤ Y
  htval : (t : ℝ) = tval

/-- The cover's `D` for context `ctx`. -/
def Dctx (ctx : SlopeCtx) : ℝ := Dcov ctx.P ctx.om

lemma Dctx_eq (ctx : SlopeCtx) : Dctx ctx = (4 : ℝ) ^ (ctx.P / (ctx.om / 2)) := rfl

lemma Dctx_gt_four (ctx : SlopeCtx) : 4 < Dctx ctx :=
  Dcov_gt_four ctx.hP ctx.hom ctx.homlt

lemma Dctx_pos (ctx : SlopeCtx) : 0 < Dctx ctx := by linarith [Dctx_gt_four ctx]

/-- Sticky scale `s j` of context `ctx`. -/
def ctxS (ctx : SlopeCtx) (j : ℕ) : ℝ := scaleS ctx.Y (Dctx ctx) j

lemma ctxS_eq (ctx : SlopeCtx) (j : ℕ) : ctxS ctx j = ctx.Y * (Dctx ctx) ^ j := rfl

lemma ctxS_one_le (ctx : SlopeCtx) (j : ℕ) : 1 ≤ ctxS ctx j :=
  scaleS_one_le ctx.hY1 ((by linarith [Dctx_gt_four ctx] : (1 : ℝ) ≤ Dctx ctx)) j

lemma ctxS_pos (ctx : SlopeCtx) (j : ℕ) : 0 < ctxS ctx j := zero_lt_one.trans_le (ctxS_one_le ctx j)

lemma ctxS_succ (ctx : SlopeCtx) (j : ℕ) : ctxS ctx (j + 1) = Dctx ctx * ctxS ctx j := by
  unfold ctxS
  exact scaleS_succ _ _ _

lemma ctxS_Y_le (ctx : SlopeCtx) (j : ℕ) : ctx.Y ≤ ctxS ctx j := by
  calc ctx.Y = ctxS ctx 0 := by rw [ctxS_eq]; simp
    _ ≤ ctxS ctx j := scaleS_mono (by linarith [ctx.hY1]) ((by linarith [Dctx_gt_four ctx] : (1 : ℝ) ≤ Dctx ctx)) (Nat.zero_le j)

def ctxAge (ctx : SlopeCtx) (j : ℕ) : ℝ := chainAge ctx.tval ctx.Y (Dctx ctx) j

lemma ctxAge_eq_of_lt (ctx : SlopeCtx) {j : ℕ} (h : ctxS ctx j < ctx.tval) : ctxAge ctx j = ctxS ctx j :=
  chainAge_eq_of_lt h

lemma ctxAge_le_t (ctx : SlopeCtx) (j : ℕ) : ctxAge ctx j ≤ ctx.tval := chainAge_le_t _ _ _ _

lemma ctxAge_le_s (ctx : SlopeCtx) (j : ℕ) : ctxAge ctx j ≤ ctxS ctx j := chainAge_le_s _ _ _ _

lemma ctxAge_le_DS (ctx : SlopeCtx) (j : ℕ) : ctxAge ctx (j + 1) ≤ Dctx ctx * ctxS ctx j := by
  calc ctxAge ctx (j + 1) ≤ ctxS ctx (j + 1) := ctxAge_le_s ctx (j + 1)
    _ = Dctx ctx * ctxS ctx j := ctxS_succ ctx j

/-- Bonds of interest `Ico (i - m) (i + m)`. -/
def bondsOf (i : ℤ) (m : ℕ) : Finset ℤ := Finset.Ico (i - (m : ℤ)) (i + (m : ℤ))

lemma bondsOf_card_le (i : ℤ) (m : ℕ) : (bondsOf i m).card ≤ 2 * m := by
  have e : (bondsOf i m).card = 2 * m := by
    simp only [bondsOf, Int.card_Ico]
    omega
  omega

lemma mem_bondsOf {i bond : ℤ} {m : ℕ} (hb : bond ∈ bondsOf i m) : |(bond : ℝ) - (i : ℝ)| ≤ (m : ℝ) := by
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hb
  have hr1 : (i : ℝ) - (m : ℝ) ≤ (bond : ℝ) := by exact_mod_cast h1
  have hr2 : (bond : ℝ) < (i : ℝ) + (m : ℝ) := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

def pairW (u : ℕ → ℝ) (j : ℕ) (sgn : Bool) : ℝ := if sgn then u (j + 1) else -u j
def pairB (_u β : ℕ → ℝ) (j : ℕ) (sgn : Bool) : ℝ := if sgn then β j else -β j
def pairZ (u : ℕ → ℝ) (j : ℕ) (sgn : Bool) : ℝ := if sgn then u j else -u (j + 1)

lemma pair_slope_bounds (ctx : SlopeCtx) (j : ℕ) (sgn : Bool)
    (hu : 0 < ctx.u (j + 1) ∧ ctx.u (j + 1) < ctx.β j ∧ ctx.β j < ctx.u j ∧
      ctx.u j ≤ ctx.b / 2) :
    -(1 / 2 : ℝ) ≤ pairW ctx.u j sgn ∧ pairW ctx.u j sgn < pairB ctx.u ctx.β j sgn ∧
      pairB ctx.u ctx.β j sgn < pairZ ctx.u j sgn ∧ pairZ ctx.u j sgn ≤ (1 / 2 : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hb1 := ctx.hb1
  cases sgn
  · change (-(1 / 2 : ℝ) ≤ -ctx.u j ∧ -ctx.u j < -ctx.β j ∧ -ctx.β j < -ctx.u (j + 1) ∧
      -ctx.u (j + 1) ≤ (1 / 2 : ℝ))
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · change (-(1 / 2 : ℝ) ≤ ctx.u (j + 1) ∧ ctx.u (j + 1) < ctx.β j ∧ ctx.β j < ctx.u j ∧
      ctx.u j ≤ (1 / 2 : ℝ))
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Level band at dyadic scale `e` (proof arguments computed from `ctx`). -/
def bandFin (ctx : SlopeCtx) (e : ℕ) : Finset ℕ :=
  scaleJband (CfitOf (Dctx ctx)) ctx.Y (Dctx ctx) ctx.tval e
    (Cfit_pos (Dctx_pos ctx)) ctx.hY1 (Dctx_gt_four ctx)

lemma mem_bandFin (ctx : SlopeCtx) {e j : ℕ} :
    j ∈ bandFin ctx e ↔
      CfitOf (Dctx ctx) * ctxS ctx j ≤ dyadR ctx.Y e ∧
      dyadR ctx.Y e ≤ 2 * CfitOf (Dctx ctx) * ctxS ctx j ∧ ctxS ctx j < ctx.tval := by
  unfold bandFin
  exact mem_scaleJband (Cfit_pos (Dctx_pos ctx)) ctx.hY1 (Dctx_gt_four ctx)

lemma bandFin_card_le_one (ctx : SlopeCtx) (e : ℕ) : (bandFin ctx e).card ≤ 1 :=
  scaleJband_card_le_one (Cfit_pos (Dctx_pos ctx)) ctx.hY1 (Dctx_gt_four ctx) e

lemma exists_mem_bandFin (ctx : SlopeCtx) {j : ℕ} (hj : ctxS ctx j < ctx.tval) :
    ∃ e, j ∈ bandFin ctx e :=
  exists_mem_scaleJband (Cfit_pos (Dctx_pos ctx)) (Cfit_one_le (Dctx_gt_four ctx))
    ctx.hY1 (Dctx_gt_four ctx) hj

/-- `j ∈ bandFin` has its secant gap from context hypothesis (packaged below). -/
def bandPairs (ctx : SlopeCtx) (e : ℕ) : Finset (ℕ × (ℤ × Bool)) :=
  (bandFin ctx e) ×ˢ (bondsOf ctx.i ctx.m ×ˢ (Finset.univ : Finset Bool))

/-- Small-gap band predicate: some band level has `s j * Δ j < 1`. -/
def smallBand (ctx : SlopeCtx) (e : ℕ) : Prop :=
  ∃ j ∈ bandFin ctx e, ctxS ctx j * deltaOf ctx.c₂ ctx.b ctx.P j < 1

/-- Test family for one `(level, bond, sign)` pair on outer box `Z`. -/
def lvPairFam (ctx : SlopeCtx) (Z : Set ℤ) (p : ℕ × (ℤ × Bool)) :
    Set (Z → Graphical.Time → ℕ × ℝ) :=
  lvFamily ctx.ρ Z (Dctx ctx) ctx.tval (ctxS ctx p.1) (ctxAge ctx (p.1 + 1)) p.2.1
    (pairW ctx.u p.1 p.2.2) (pairB ctx.u ctx.β p.1 p.2.2) (pairZ ctx.u p.1 p.2.2)
    (deltaOf ctx.c₂ ctx.b ctx.P p.1) ctx.sp ctx.mn

lemma lvPairFam_measurable (ctx : SlopeCtx) (Z : Set ℤ) (p : ℕ × (ℤ × Bool)) :
    MeasurableSet (lvPairFam ctx Z p) := by
  unfold lvPairFam
  apply lvFamily_measurable

/-- Band level test set `Flevels` on outer box radius `R`. -/
def Flevels (ctx : SlopeCtx) (R : ℝ) (e : ℕ) :
    Set (closeSites ctx.i R → Graphical.Time → ℕ × ℝ) :=
  if smallBand ctx e then Set.univ
  else ⋃ p ∈ bandPairs ctx e, lvPairFam ctx (closeSites ctx.i R) p

lemma Flevels_measurable (ctx : SlopeCtx) (R : ℝ) (e : ℕ) : MeasurableSet (Flevels ctx R e) := by
  unfold Flevels
  split_ifs with hsm
  · exact MeasurableSet.univ
  · exact Finset.measurableSet_biUnion _ fun p _ => lvPairFam_measurable ctx _ p

/-- Small-band threshold `W₀`. -/
def smallW0 (ctx : SlopeCtx) : ℝ :=
  (2 * CfitOf (Dctx ctx)) ^ (1 - ctx.om) / ctx.c₂ ^ 2

lemma smallW0_pos (ctx : SlopeCtx) : 0 < smallW0 ctx := by
  unfold smallW0
  have hC : (0 : ℝ) < 2 * CfitOf (Dctx ctx) := by have := Cfit_pos (Dctx_pos ctx); linarith
  have hc2 : (0 : ℝ) < ctx.c₂ ^ 2 := pow_pos ctx.hc₂ 2
  apply div_pos
  · exact Real.rpow_pos_of_pos hC _
  · exact hc2

/-- On a small-gap band, `W = b^(2P) R^(1-om)` is bounded by `smallW0`. -/
theorem small_W_bound (ctx : SlopeCtx) {R : ℝ} {j : ℕ}
    (hR1 : 1 ≤ R)
    (_hfit : CfitOf (Dctx ctx) * ctxS ctx j ≤ R)
    (hRband : R ≤ 2 * CfitOf (Dctx ctx) * ctxS ctx j)
    (hsm : ctxS ctx j * deltaOf ctx.c₂ ctx.b ctx.P j < 1) :
    ctx.b ^ (2 * ctx.P) * R ^ (1 - ctx.om) < smallW0 ctx := by
  have hom := ctx.hom
  have homlt := ctx.homlt
  have hb := ctx.hb
  have hc₂ := ctx.hc₂
  have hS1 := ctxS_one_le ctx j
  have hS0 := ctxS_pos ctx j
  have hY0 : (0 : ℝ) < ctx.Y := by linarith [ctx.hY1]
  have hYpow : (1 : ℝ) ≤ ctx.Y ^ (ctx.om / 2) := Real.one_le_rpow ctx.hY1 (by linarith)
  have hC1 : (1 : ℝ) ≤ CfitOf (Dctx ctx) := Cfit_one_le (Dctx_gt_four ctx)
  have hC0 := Cfit_pos (Dctx_pos ctx)
  -- `s j * Δ^2 ≤ (s j * Δ)^2 < 1`
  have hsΔ0 : (0 : ℝ) ≤ ctxS ctx j * deltaOf ctx.c₂ ctx.b ctx.P j := by
    have h1 := ctxS_pos ctx j
    have h2 := deltaOf_pos (P := ctx.P) ctx.hc₂ ctx.hb j
    positivity
  have hsq1 : (ctxS ctx j * deltaOf ctx.c₂ ctx.b ctx.P j) ^ 2 < 1 := by
    nlinarith
  have hle_sq : ctxS ctx j * (deltaOf ctx.c₂ ctx.b ctx.P j) ^ 2 ≤
      (ctxS ctx j * deltaOf ctx.c₂ ctx.b ctx.P j) ^ 2 := by
    have hsle : ctxS ctx j ≤ (ctxS ctx j) ^ 2 := by nlinarith
    have h := mul_le_mul_of_nonneg_right hsle (by positivity : (0 : ℝ) ≤ (deltaOf ctx.c₂ ctx.b ctx.P j) ^ 2)
    rw [mul_pow]
    exact h
  have hprod : ctxS ctx j * (deltaOf ctx.c₂ ctx.b ctx.P j) ^ 2 =
      ctx.c₂ ^ 2 * ctx.b ^ (2 * ctx.P) * (ctx.Y ^ (ctx.om / 2)) * ((ctxS ctx j) ^ (1 - ctx.om / 2)) := by
    have hp0 := levelProd_eq (P := ctx.P) (om1 := ctx.om / 2) (c₂ := ctx.c₂) (b := ctx.b)
      (Y := ctx.Y) (j := j) (by linarith [ctx.hom]) ctx.hb hY0
    rw [← Dctx_eq ctx] at hp0
    exact hp0
  have hb2P0 : (0 : ℝ) < ctx.b ^ (2 * ctx.P) := Real.rpow_pos_of_pos ctx.hb _
  have hprodS : ctx.c₂ ^ 2 * ctx.b ^ (2 * ctx.P) * (ctxS ctx j) ^ (1 - ctx.om / 2) < 1 := by
    have hstep : ctx.c₂ ^ 2 * ctx.b ^ (2 * ctx.P) * (ctxS ctx j) ^ (1 - ctx.om / 2) ≤
        ctxS ctx j * (deltaOf ctx.c₂ ctx.b ctx.P j) ^ 2 := by
      calc ctx.c₂ ^ 2 * ctx.b ^ (2 * ctx.P) * (ctxS ctx j) ^ (1 - ctx.om / 2) ≤
            (ctx.c₂ ^ 2 * ctx.b ^ (2 * ctx.P) * (ctxS ctx j) ^ (1 - ctx.om / 2)) * (ctx.Y ^ (ctx.om / 2)) :=
              le_mul_of_one_le_right (by positivity) hYpow
        _ = _ := by rw [hprod]; ring
    linarith
  have hbW : ctx.b ^ (2 * ctx.P) * (ctxS ctx j) ^ (1 - ctx.om / 2) < 1 / ctx.c₂ ^ 2 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < ctx.c₂ ^ 2)]
    nlinarith [hprodS]
  have hRpow : R ^ (1 - ctx.om) ≤
      (2 * CfitOf (Dctx ctx)) ^ (1 - ctx.om) * (ctxS ctx j) ^ (1 - ctx.om / 2) := by
    have hSle : (ctxS ctx j) ^ (1 - ctx.om) ≤ (ctxS ctx j) ^ (1 - ctx.om / 2) :=
      Real.rpow_le_rpow_of_exponent_le hS1 (by linarith)
    calc R ^ (1 - ctx.om) ≤ (2 * CfitOf (Dctx ctx) * ctxS ctx j) ^ (1 - ctx.om) :=
          Real.rpow_le_rpow (by linarith) hRband (by linarith)
      _ = (2 * CfitOf (Dctx ctx)) ^ (1 - ctx.om) * (ctxS ctx j) ^ (1 - ctx.om) := by
          rw [Real.mul_rpow (by linarith) hS0.le]
      _ ≤ (2 * CfitOf (Dctx ctx)) ^ (1 - ctx.om) * (ctxS ctx j) ^ (1 - ctx.om / 2) :=
          mul_le_mul_of_nonneg_left hSle (Real.rpow_nonneg (by linarith) _)
  have hmulC := mul_le_mul_of_nonneg_left hRpow hb2P0.le
  have hKpos : (0 : ℝ) < (2 * CfitOf (Dctx ctx)) ^ (1 - ctx.om) := Real.rpow_pos_of_pos (by linarith) _
  have hlast : (2 * CfitOf (Dctx ctx)) ^ (1 - ctx.om) *
      (ctx.b ^ (2 * ctx.P) * (ctxS ctx j) ^ (1 - ctx.om / 2)) <
      (2 * CfitOf (Dctx ctx)) ^ (1 - ctx.om) * (1 / ctx.c₂ ^ 2) :=
    mul_lt_mul_of_pos_left hbW hKpos
  have heq : (2 * CfitOf (Dctx ctx)) ^ (1 - ctx.om) * (1 / ctx.c₂ ^ 2) = smallW0 ctx := by
    unfold smallW0
    ring
  nlinarith [hmulC, hlast]

/-- `1 ≤ exp(c W₀) * exp(-(c W))` when `W < W₀` and `c > 0`. -/
lemma one_le_small_exp {c W W₀ : ℝ} (hc : 0 < c) (hW : W < W₀) :
    (1 : ℝ) ≤ Real.exp (c * W₀) * Real.exp (-(c * W)) := by
  have h1 : Real.exp (-(c * W₀)) ≤ Real.exp (-(c * W)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hprod : Real.exp (c * W₀) * Real.exp (-(c * W₀)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (1 : ℝ) = Real.exp (c * W₀) * Real.exp (-(c * W₀)) := hprod.symm
    _ ≤ Real.exp (c * W₀) * Real.exp (-(c * W)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

end TetrominoDeposition.Mix.SlopeRange
