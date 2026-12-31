/-
Dyadic box test family `Fbox` combining band level tests `Flevels` and the bottom test
family at `eBotIdx`, with measurability and the almost-sure failure cover from `flat_chain`
and `rise_order`.
-/

module

public import TetrominoDeposition.Mix.SlopeRange.BandBottomProb

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical
set_option maxHeartbeats 800000

namespace TetrominoDeposition.Mix.SlopeRange

open Graphical TetrominoDeposition.Mix
open Ages (Diagram)
open Cell (exactDepth)
open TetrominoDeposition.Mix.PlainSpace (levelBad rise rise_mono rise_order flat_chain)
open Cell.SpatialTest (secant secant_neg)

universe v

/-- Bottom tests included only on the bottom scale `eBotIdx` and when `0 < t`. -/
def FbotIf (ctx : SlopeCtx) (Z : Set ℤ) (e : ℕ) : Set (Z → Graphical.Time → ℕ × ℝ) :=
  if (0 < (ctx.t : ℝ)) ∧ e = eBotIdx then botBoxFam ctx Z else ∅

lemma FbotIf_measurable (ctx : SlopeCtx) (Z : Set ℤ) (e : ℕ) : MeasurableSet (FbotIf ctx Z e) := by
  unfold FbotIf
  split_ifs with h
  · exact botBoxFam_measurable ctx Z
  · exact MeasurableSet.empty

/-- Full dyadic test family `F e` on the target's box domain. -/
def Fbox (ctx : SlopeCtx) (e : ℕ) :
    Set (closeSites ctx.i (dyadR ctx.Y e) → Graphical.Time → ℕ × ℝ) :=
  Flevels ctx (dyadR ctx.Y e) e ∪ FbotIf ctx (closeSites ctx.i (dyadR ctx.Y e)) e

lemma Fbox_measurable (ctx : SlopeCtx) (e : ℕ) : MeasurableSet (Fbox ctx e) :=
  (Flevels_measurable ctx _ e).union (FbotIf_measurable ctx _ e)

/-- The event that test `e` fires for diagram `X`. -/
def boxEvent {Ω : Type*} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω) (e : ℕ) : Set Ω :=
  {ω | boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y e))
    (ctx.t - (dyadR ctx.Y e).toNNReal) ctx.t ω ∈ Fbox ctx e}

/-- Test of one `(level, bond, sign)` on dyadic scale `e` (a set of `Ω`). -/
def pairBoxSet {Ω : Type*} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω)
    (j : ℕ) (bond : ℤ) (sgn : Bool) (e : ℕ) : Set Ω :=
  {ω | boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y e))
    (ctx.t - (dyadR ctx.Y e).toNNReal) ctx.t ω ∈
    lvPairFam ctx (closeSites ctx.i (dyadR ctx.Y e)) (j, (bond, sgn))}

/-- True event represented by `pairBoxSet` (level bad event plus extra early depth). -/
def pairBadSet {Ω : Type v} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω)
    (j : ℕ) (bond : ℤ) (sgn : Bool) : Set Ω :=
  levelBad X ctx.tval (ctxS ctx j) (ctxAge ctx (j + 1)) bond
    (pairW ctx.u j sgn) (pairB ctx.u ctx.β j sgn) (pairZ ctx.u j sgn)
    (ctxS ctx j * deltaOf ctx.c₂ ctx.b ctx.P j / 16) ∪
  ⋃ y ∈ Finset.Icc (bond - ⌊24 * ctxS ctx j + 1⌋) (bond + ⌊24 * ctxS ctx j + 1⌋),
    {ω | ∃ x q, X.HasScore (ctx.tval - ctxAge ctx (j + 1)) (ctxAge ctx (j + 1) - ctxS ctx j) 0 x y ω q ∧
      LearlyOf (Dctx ctx) (ctxS ctx j) < |(x : ℝ) - y|}

lemma ctxS_lt_succ (ctx : SlopeCtx) (j : ℕ) : ctxS ctx j < ctxS ctx (j + 1) := by
  rw [ctxS_succ]
  have h1 : (1 : ℝ) < Dctx ctx := by linarith [Dctx_gt_four ctx]
  calc ctxS ctx j = (1 : ℝ) * ctxS ctx j := (one_mul _).symm
    _ < Dctx ctx * ctxS ctx j := mul_lt_mul_of_pos_right h1 (ctxS_pos ctx j)

lemma ctxS_lt_ctxAge (ctx : SlopeCtx) (j : ℕ) (hst : ctxS ctx j < ctx.tval) :
    ctxS ctx j < ctxAge ctx (j + 1) := by
  have hTmin : ctxAge ctx (j + 1) = min ctx.tval (ctxS ctx (j + 1)) := rfl
  rw [hTmin]
  exact lt_min hst (ctxS_lt_succ ctx j)

/-- Assigned band scale for a level with `s j < tval`. -/
noncomputable def eOf (ctx : SlopeCtx) (j : ℕ) : ℕ :=
  if h : ctxS ctx j < ctx.tval then (exists_mem_bandFin ctx h).choose else 0

lemma mem_bandFin_eOf (ctx : SlopeCtx) {j : ℕ} (h : ctxS ctx j < ctx.tval) :
    j ∈ bandFin ctx (eOf ctx j) := by
  have hs := (exists_mem_bandFin ctx h).choose_spec
  simp only [eOf, h, ↓reduceDIte]
  exact hs

lemma pairBox_subset_boxEvent {Ω : Type*} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω)
    {j : ℕ} {bond : ℤ} {e : ℕ} (sgn : Bool) (hj : j ∈ bandFin ctx e)
    (hbond : bond ∈ bondsOf ctx.i ctx.m) :
    pairBoxSet ctx X j bond sgn e ⊆ boxEvent ctx X e := by
  intro ω hmem
  have hF : boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y e))
      (ctx.t - (dyadR ctx.Y e).toNNReal) ctx.t ω ∈ Flevels ctx (dyadR ctx.Y e) e := by
    unfold Flevels
    split_ifs with hsm
    · exact Set.mem_univ _
    · exact Set.mem_iUnion.mpr ⟨(j, (bond, sgn)),
        Set.mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨hj,
          Finset.mem_product.mpr ⟨hbond, Finset.mem_univ _⟩⟩, hmem⟩⟩
  exact Or.inl hF

lemma botBox_subset_boxEvent {Ω : Type*} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω)
    (htpos : 0 < (ctx.t : ℝ)) (ω : Ω)
    (hb : boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y eBotIdx))
      (ctx.t - (dyadR ctx.Y eBotIdx).toNNReal) ctx.t ω ∈
      botBoxFam ctx (closeSites ctx.i (dyadR ctx.Y eBotIdx))) :
    ω ∈ boxEvent ctx X eBotIdx := by
  unfold boxEvent Fbox FbotIf
  refine Or.inr ?_
  have hcond : (0 < (ctx.t : ℝ)) ∧ eBotIdx = eBotIdx := ⟨htpos, rfl⟩
  simp only [hcond]
  exact hb

lemma mem_boxEvent_of_smallBand {Ω : Type*} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω)
    {e : ℕ} (hsm : smallBand ctx e) (ω : Ω) : ω ∈ boxEvent ctx X e := by
  unfold boxEvent Fbox Flevels
  simp only [hsm, ↓reduceIte]
  exact Or.inl (Set.mem_univ _)

lemma pairBox_iff_pairBad {Ω : Type v} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω)
    {j : ℕ} {bond : ℤ} {sgn : Bool} {e : ℕ} (hj : j ∈ bandFin ctx e)
    (hbond : bond ∈ bondsOf ctx.i ctx.m) (hρ : X.d = ctx.ρ) (hspX : X.speed = ctx.sp)
    (hmnX : ∀ p u, X.mean p u = ctx.mn p u) :
    ∀ᵐ ω ∂X.law, (ω ∈ pairBoxSet ctx X j bond sgn e ↔ ω ∈ pairBadSet ctx X j bond sgn) := by
  obtain ⟨hfit, -, hst⟩ := (mem_bandFin ctx).mp hj
  have hS1 := ctxS_one_le ctx j
  have hTt := ctxAge_le_t ctx (j + 1)
  have hTD := ctxAge_le_DS ctx j
  have hST := ctxS_lt_ctxAge ctx j hst
  have hYS := ctxS_Y_le ctx j
  have hfit' : CfitOf (Dctx ctx) * ctxS ctx j ≤ dyadR ctx.Y e := hfit
  have hr := lvFamily_box_iff (X := X) (D := Dctx ctx) (t := ctx.t) (tval := ctx.tval)
    (S := ctxS ctx j) (T := ctxAge ctx (j + 1)) (R := dyadR ctx.Y e) (m := ctx.m)
    (i := ctx.i) (bond := bond) (w := pairW ctx.u j sgn) (β := pairB ctx.u ctx.β j sgn)
    (z := pairZ ctx.u j sgn) (Δ := deltaOf ctx.c₂ ctx.b ctx.P j)
    hρ hspX hmnX (Dctx_gt_four ctx) hS1 hST hTt hTD ctx.hmY hYS hfit' (mem_bondsOf hbond) ctx.htval
  filter_upwards [hr] with ω hω
  exact hω

lemma sec_gap_dn {Ω : Type*} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω) (j : ℕ)
    (hgap : deltaOf ctx.c₂ ctx.b ctx.P j ≤
      min (ctx.β j - ctx.u (j + 1)) (ctx.u j - ctx.β j) *
        (secant X.speed (ctx.β j) (ctx.u j) - secant X.speed (ctx.u (j + 1)) (ctx.β j))) :
    deltaOf ctx.c₂ ctx.b ctx.P j ≤
      min (-ctx.β j - -ctx.u j) (-ctx.u (j + 1) - -ctx.β j) *
        (secant X.speed (-ctx.β j) (-ctx.u (j + 1)) - secant X.speed (-ctx.u j) (-ctx.β j)) := by
  have e₁ : -ctx.β j - -ctx.u j = ctx.u j - ctx.β j := by ring
  have e₂ : -ctx.u (j + 1) - -ctx.β j = ctx.β j - ctx.u (j + 1) := by ring
  rw [secant_neg (Speed.speed_even X), secant_neg (Speed.speed_even X), e₁, e₂, min_comm,
    neg_sub_neg]
  exact hgap

private lemma levelBad_not_of_band {Ω : Type v} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω)
    {j : ℕ} {bond : ℤ} {sgn : Bool} {e : ℕ} {ω : Ω} (hj : j ∈ bandFin ctx e)
    (hbond : bond ∈ bondsOf ctx.i ctx.m) (hns : ¬ smallBand ctx e)
    (hiff : (ω ∈ pairBoxSet ctx X j bond sgn e ↔ ω ∈ pairBadSet ctx X j bond sgn))
    (hnoe : ω ∉ boxEvent ctx X e) :
    (1 : ℝ) ≤ ctxS ctx j * deltaOf ctx.c₂ ctx.b ctx.P j ∧
      ω ∉ levelBad X ctx.tval (ctxS ctx j) (ctxAge ctx (j + 1)) bond
        (pairW ctx.u j sgn) (pairB ctx.u ctx.β j sgn) (pairZ ctx.u j sgn)
        (ctxS ctx j * deltaOf ctx.c₂ ctx.b ctx.P j / 16) := by
  constructor
  · apply le_of_not_gt
    intro hlt
    exact hns ⟨j, hj, hlt⟩
  · intro hl
    have hpb : ω ∈ pairBadSet ctx X j bond sgn := by
      unfold pairBadSet
      exact Or.inl hl
    have hboxp : ω ∈ pairBoxSet ctx X j bond sgn e := hiff.mpr hpb
    exact hnoe (pairBox_subset_boxEvent ctx X sgn hj hbond hboxp)

private lemma up_step {Ω : Type v} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω)
    {j e : ℕ} {b : ℤ} {ω : Ω} (hst : ctxS ctx j < ctx.tval) (hjband : j ∈ bandFin ctx e)
    (hbond : b ∈ bondsOf ctx.i ctx.m) (hns : ¬ smallBand ctx e)
    (hiff : (ω ∈ pairBoxSet ctx X j b true e ↔ ω ∈ pairBadSet ctx X j b true))
    (hnoe : ω ∉ boxEvent ctx X e) (hgood : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hu : 0 < ctx.u (j + 1) ∧ ctx.u (j + 1) < ctx.β j ∧ ctx.β j < ctx.u j ∧ ctx.u j ≤ ctx.b / 2)
    (hgapX : deltaOf ctx.c₂ ctx.b ctx.P j ≤
      min (ctx.β j - ctx.u (j + 1)) (ctx.u j - ctx.β j) *
        (secant X.speed (ctx.β j) (ctx.u j) - secant X.speed (ctx.u (j + 1)) (ctx.β j))) :
    rise X ctx.tval (ctxAge ctx (j + 1)) (ctx.u (j + 1)) b ω ≤
      rise X ctx.tval (ctxAge ctx j) (ctx.u j) b ω := by
  have hS1 := ctxS_one_le ctx j
  have hS0 : (0 : ℝ) ≤ ctxS ctx j := le_trans zero_le_one hS1
  have hTt := ctxAge_le_t ctx (j + 1)
  have hST := ctxS_lt_ctxAge ctx j hst
  obtain ⟨hw, hwβ, hβz, hz⟩ := pair_slope_bounds ctx j true hu
  obtain ⟨hbig, hnotBad⟩ := levelBad_not_of_band ctx X hjband hbond hns hiff hnoe
  have hgap : deltaOf ctx.c₂ ctx.b ctx.P j ≤
      min (pairB ctx.u ctx.β j true - pairW ctx.u j true) (pairZ ctx.u j true - pairB ctx.u ctx.β j true) *
        (secant X.speed (pairB ctx.u ctx.β j true) (pairZ ctx.u j true) -
          secant X.speed (pairW ctx.u j true) (pairB ctx.u ctx.β j true)) := by
    show deltaOf ctx.c₂ ctx.b ctx.P j ≤
      min (ctx.β j - ctx.u (j + 1)) (ctx.u j - ctx.β j) *
        (secant X.speed (ctx.β j) (ctx.u j) - secant X.speed (ctx.u (j + 1)) (ctx.β j))
    exact hgapX
  have hr := rise_order (X := X) (ω := ω) hgood hd (t := ctx.tval) (S := ctxS ctx j)
    (T := ctxAge ctx (j + 1)) (i := b) (w := pairW ctx.u j true)
    (β := pairB ctx.u ctx.β j true) (z := pairZ ctx.u j true) (Δ := deltaOf ctx.c₂ ctx.b ctx.P j)
    hS0 hST.le hTt hw hwβ hβz hz hbig hgap hnotBad
    (l₁ := ctxAge ctx (j + 1)) (l₂ := ctxS ctx j) (Or.inr rfl) (Or.inl rfl)
  have eW : pairW ctx.u j true = ctx.u (j + 1) := rfl
  have eZ : pairZ ctx.u j true = ctx.u j := rfl
  rw [eW, eZ] at hr
  rw [ctxAge_eq_of_lt ctx hst]
  exact hr

private lemma dn_step {Ω : Type v} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω)
    {j e : ℕ} {b : ℤ} {ω : Ω} (hst : ctxS ctx j < ctx.tval) (hjband : j ∈ bandFin ctx e)
    (hbond : b ∈ bondsOf ctx.i ctx.m) (hns : ¬ smallBand ctx e)
    (hiff : (ω ∈ pairBoxSet ctx X j b false e ↔ ω ∈ pairBadSet ctx X j b false))
    (hnoe : ω ∉ boxEvent ctx X e) (hgood : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hu : 0 < ctx.u (j + 1) ∧ ctx.u (j + 1) < ctx.β j ∧ ctx.β j < ctx.u j ∧ ctx.u j ≤ ctx.b / 2)
    (hgapX : deltaOf ctx.c₂ ctx.b ctx.P j ≤
      min (ctx.β j - ctx.u (j + 1)) (ctx.u j - ctx.β j) *
        (secant X.speed (ctx.β j) (ctx.u j) - secant X.speed (ctx.u (j + 1)) (ctx.β j))) :
    rise X ctx.tval (ctxAge ctx j) (-ctx.u j) b ω ≤
      rise X ctx.tval (ctxAge ctx (j + 1)) (-ctx.u (j + 1)) b ω := by
  have hS1 := ctxS_one_le ctx j
  have hS0 : (0 : ℝ) ≤ ctxS ctx j := le_trans zero_le_one hS1
  have hTt := ctxAge_le_t ctx (j + 1)
  have hST := ctxS_lt_ctxAge ctx j hst
  obtain ⟨hw, hwβ, hβz, hz⟩ := pair_slope_bounds ctx j false hu
  obtain ⟨hbig, hnotBad⟩ := levelBad_not_of_band ctx X hjband hbond hns hiff hnoe
  have hgap : deltaOf ctx.c₂ ctx.b ctx.P j ≤
      min (pairB ctx.u ctx.β j false - pairW ctx.u j false) (pairZ ctx.u j false - pairB ctx.u ctx.β j false) *
        (secant X.speed (pairB ctx.u ctx.β j false) (pairZ ctx.u j false) -
          secant X.speed (pairW ctx.u j false) (pairB ctx.u ctx.β j false)) := by
    show deltaOf ctx.c₂ ctx.b ctx.P j ≤
      min (-ctx.β j - -ctx.u j) (-ctx.u (j + 1) - -ctx.β j) *
        (secant X.speed (-ctx.β j) (-ctx.u (j + 1)) - secant X.speed (-ctx.u j) (-ctx.β j))
    exact sec_gap_dn ctx X j hgapX
  have hr := rise_order (X := X) (ω := ω) hgood hd (t := ctx.tval) (S := ctxS ctx j)
    (T := ctxAge ctx (j + 1)) (i := b) (w := pairW ctx.u j false)
    (β := pairB ctx.u ctx.β j false) (z := pairZ ctx.u j false) (Δ := deltaOf ctx.c₂ ctx.b ctx.P j)
    hS0 hST.le hTt hw hwβ hβz hz hbig hgap hnotBad
    (l₁ := ctxS ctx j) (l₂ := ctxAge ctx (j + 1)) (Or.inl rfl) (Or.inr rfl)
  have eW : pairW ctx.u j false = -ctx.u j := rfl
  have eZ : pairZ ctx.u j false = -ctx.u (j + 1) := rfl
  rw [eW, eZ] at hr
  rw [ctxAge_eq_of_lt ctx hst]
  exact hr

/-- **A.e. cover of the spatial failure by the dyadic box events.** -/
theorem boxEvent_cover {Ω : Type v} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω)
    {x : ℝ} (hx : 0 ≤ x) (hYx : ctx.Y = (ctx.m : ℝ) + x)
    (hρ : X.d = ctx.ρ) (hspX : X.speed = ctx.sp) (hmnX : ∀ p u, X.mean p u = ctx.mn p u)
    (hu : ∀ j, 0 < ctx.u (j + 1) ∧ ctx.u (j + 1) < ctx.β j ∧ ctx.β j < ctx.u j ∧ ctx.u j ≤ ctx.b / 2)
    (hsecX : ∀ j : ℕ, deltaOf ctx.c₂ ctx.b ctx.P j ≤
      min (ctx.β j - ctx.u (j + 1)) (ctx.u j - ctx.β j) *
        (secant X.speed (ctx.β j) (ctx.u j) - secant X.speed (ctx.u (j + 1)) (ctx.β j))) :
    ∀ᵐ ω ∂X.law, (∃ j : ℤ, |j - (ctx.i : ℤ)| ≤ ctx.m ∧
      ctx.b * (ctx.m : ℝ) + x < |X.score 0 (ctx.t : ℝ) 0 j ω - X.score 0 (ctx.t : ℝ) 0 ctx.i ω|) →
      ∃ e, ω ∈ boxEvent ctx X e := by
  have hsearch : ∀ᵐ ω ∂X.law, good (X.N ω) ∧ exactDepth (X.N ω) :=
    TetrominoDeposition.Mix.PlainSpace.search_ae X
  by_cases htpos : (0 : ℝ) < (ctx.t : ℝ)
  swap
  · have ht0 : (ctx.t : ℝ) = 0 := le_antisymm (le_of_not_gt htpos) ctx.t.2
    filter_upwards [hsearch] with ω hω hin
    obtain ⟨j, -, hj⟩ := hin
    have hs1 : X.score 0 (ctx.t : ℝ) 0 j ω = 0 := by
      rw [ht0]
      exact Diagram.score_instant hω.1 hω.2 0 0 j
    have hs2 : X.score 0 (ctx.t : ℝ) 0 ctx.i ω = 0 := by
      rw [ht0]
      exact Diagram.score_instant hω.1 hω.2 0 0 ctx.i
    rw [hs1, hs2, sub_self, abs_zero] at hj
    have hm0 : (0 : ℝ) ≤ ctx.m := Nat.cast_nonneg _
    have hbm : 0 ≤ ctx.b * (ctx.m : ℝ) := mul_nonneg ctx.hb.le hm0
    linarith
  · obtain ⟨J, hJ⟩ : ∃ J : ℕ, ctxAge ctx J = ctx.tval := by
      obtain ⟨J, hJpow⟩ := pow_unbounded_of_one_lt ctx.tval
        (show (1 : ℝ) < Dctx ctx by linarith [Dctx_gt_four ctx])
      refine ⟨J, ?_⟩
      have hDpos := Dctx_pos ctx
      have hDpow : (0 : ℝ) ≤ (Dctx ctx) ^ J := pow_nonneg hDpos.le J
      have hle : (Dctx ctx) ^ J ≤ ctx.Y * (Dctx ctx) ^ J := le_mul_of_one_le_left hDpow ctx.hY1
      show min ctx.tval (ctx.Y * (Dctx ctx) ^ J) = ctx.tval
      exact min_eq_left (hJpow.le.trans hle)
    set Jb := (Finset.range J).filter (fun j => ctxS ctx j < ctx.tval) with hJbdef
    have hmemJb : ∀ j, j ∈ Jb ↔ j < J ∧ ctxS ctx j < ctx.tval := by
      intro j
      rw [hJbdef, Finset.mem_filter, Finset.mem_range]
    have hup_ae : ∀ᵐ ω ∂X.law, ∀ q ∈ Jb ×ˢ bondsOf ctx.i ctx.m,
        (ω ∈ pairBoxSet ctx X q.1 q.2 true (eOf ctx q.1) ↔
          ω ∈ pairBadSet ctx X q.1 q.2 true) := by
      refine ae_all_of_finset _ _ ?_
      intro q hq
      obtain ⟨hj, hbond⟩ := Finset.mem_product.mp hq
      have hjJ : q.1 < J ∧ ctxS ctx q.1 < ctx.tval := (hmemJb q.1).mp hj
      exact pairBox_iff_pairBad ctx X (mem_bandFin_eOf ctx hjJ.2) hbond hρ hspX hmnX
    have hdn_ae : ∀ᵐ ω ∂X.law, ∀ q ∈ Jb ×ˢ bondsOf ctx.i ctx.m,
        (ω ∈ pairBoxSet ctx X q.1 q.2 false (eOf ctx q.1) ↔
          ω ∈ pairBadSet ctx X q.1 q.2 false) := by
      refine ae_all_of_finset _ _ ?_
      intro q hq
      obtain ⟨hj, hbond⟩ := Finset.mem_product.mp hq
      have hjJ : q.1 < J ∧ ctxS ctx q.1 < ctx.tval := (hmemJb q.1).mp hj
      exact pairBox_iff_pairBad ctx X (mem_bandFin_eOf ctx hjJ.2) hbond hρ hspX hmnX
    filter_upwards [hsearch, hup_ae, hdn_ae, Fbot_box_iff ctx X htpos hρ hmnX] with ω hω hup_iff hdn_iff hbot
    intro hin
    by_contra hno
    push Not at hno
    have hnoe : ∀ (j : ℕ), j ∈ Jb → ω ∉ boxEvent ctx X (eOf ctx j) := fun j hjJb => hno (eOf ctx j)
    have hns_of : ∀ (j : ℕ), j ∈ Jb → ¬ smallBand ctx (eOf ctx j) := by
      intro j hjJb hsm
      exact hnoe j hjJb (mem_boxEvent_of_smallBand ctx X hsm ω)
    have hup : ∀ j < J, ∀ b ∈ Finset.Ico (ctx.i - (ctx.m : ℤ)) (ctx.i + (ctx.m : ℤ)),
        rise X ctx.tval (ctxAge ctx (j + 1)) (ctx.u (j + 1)) b ω ≤
          rise X ctx.tval (ctxAge ctx j) (ctx.u j) b ω := by
      intro j hj b hb
      have hbd : b ∈ bondsOf ctx.i ctx.m := hb
      by_cases hst : ctxS ctx j < ctx.tval
      · have hjJb : j ∈ Jb := (hmemJb j).mpr ⟨hj, hst⟩
        have hiff := hup_iff (j, b) (Finset.mem_product.mpr ⟨hjJb, hbd⟩)
        exact up_step ctx X hst (mem_bandFin_eOf ctx hst) hbd (hns_of j hjJb) hiff
          (hnoe j hjJb) hω.1 hω.2 (hu j) (hsecX j)
      · have haj : ctxAge ctx j = ctx.tval := by
          have hm : ctxAge ctx j = min ctx.tval (ctxS ctx j) := rfl
          rw [hm]
          exact min_eq_left (le_of_not_gt hst)
        have haj1 : ctxAge ctx (j + 1) = ctx.tval := by
          have hm : ctxAge ctx (j + 1) = min ctx.tval (ctxS ctx (j + 1)) := rfl
          rw [hm]
          exact min_eq_left (le_trans (le_of_not_gt hst)
            (le_of_lt (ctxS_lt_succ ctx j)))
        rw [haj, haj1]
        have hu2 := (hu j).2.2.1
        have hu1 := (hu j).2.1
        exact rise_mono hω.1 ctx.tval ctx.tval (by linarith) b
    have hdn : ∀ j < J, ∀ b ∈ Finset.Ico (ctx.i - (ctx.m : ℤ)) (ctx.i + (ctx.m : ℤ)),
        rise X ctx.tval (ctxAge ctx j) (-ctx.u j) b ω ≤
          rise X ctx.tval (ctxAge ctx (j + 1)) (-ctx.u (j + 1)) b ω := by
      intro j hj b hb
      have hbd : b ∈ bondsOf ctx.i ctx.m := hb
      by_cases hst : ctxS ctx j < ctx.tval
      · have hjJb : j ∈ Jb := (hmemJb j).mpr ⟨hj, hst⟩
        have hiff := hdn_iff (j, b) (Finset.mem_product.mpr ⟨hjJb, hbd⟩)
        exact dn_step ctx X hst (mem_bandFin_eOf ctx hst) hbd (hns_of j hjJb) hiff
          (hnoe j hjJb) hω.1 hω.2 (hu j) (hsecX j)
      · have haj : ctxAge ctx j = ctx.tval := by
          have hm : ctxAge ctx j = min ctx.tval (ctxS ctx j) := rfl
          rw [hm]
          exact min_eq_left (le_of_not_gt hst)
        have haj1 : ctxAge ctx (j + 1) = ctx.tval := by
          have hm : ctxAge ctx (j + 1) = min ctx.tval (ctxS ctx (j + 1)) := rfl
          rw [hm]
          exact min_eq_left (le_trans (le_of_not_gt hst)
            (le_of_lt (ctxS_lt_succ ctx j)))
        rw [haj, haj1]
        have hu1 := (hu j).2.1
        have hu2 := (hu j).2.2.1
        have hneg : -ctx.u j ≤ -ctx.u (j + 1) := by linarith
        exact rise_mono hω.1 ctx.tval ctx.tval hneg b
    have hbotNot : ω ∉ (bottomScoreBad X ctx.tval (botA0 ctx) (ctx.u 0) ctx.i ctx.m
        (ctx.b * ctx.Y / 4) ctx.mn ∪
        bottomDepthBad X ctx.tval (botA0 ctx) (botL ctx) ctx.i ctx.m) := by
      intro hbad
      exact hno eBotIdx (botBox_subset_boxEvent ctx X htpos ω (hbot.mpr hbad))
    have hbotS : ω ∉ bottomScoreBad X ctx.tval (botA0 ctx) (ctx.u 0) ctx.i ctx.m
        (ctx.b * ctx.Y / 4) ctx.mn := fun h => hbotNot (Or.inl h)
    have ha0_eq : ctxAge ctx 0 = botA0 ctx := by
      unfold ctxAge chainAge botA0
      rw [scaleS_zero]
    have hstr₁ : ∀ y ∈ Finset.Icc (ctx.i - (ctx.m : ℤ)) (ctx.i + (ctx.m : ℤ)),
        |X.score (ctx.tval - ctxAge ctx 0) (ctxAge ctx 0) (ctx.u 0) y ω -
          ctx.mn (botA0 ctx) (ctx.u 0)| ≤ ctx.b * ctx.Y / 4 := by
      intro y hy
      rw [ha0_eq]
      apply le_of_not_gt
      intro hlt
      apply hbotS
      unfold bottomScoreBad
      exact Set.mem_iUnion.mpr ⟨(ctx.u 0, y), Set.mem_iUnion.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _, hy⟩, hlt⟩⟩
    have hstr₂ : ∀ y ∈ Finset.Icc (ctx.i - (ctx.m : ℤ)) (ctx.i + (ctx.m : ℤ)),
        |X.score (ctx.tval - ctxAge ctx 0) (ctxAge ctx 0) (-ctx.u 0) y ω -
          ctx.mn (botA0 ctx) (-ctx.u 0)| ≤ ctx.b * ctx.Y / 4 := by
      intro y hy
      rw [ha0_eq]
      apply le_of_not_gt
      intro hlt
      apply hbotS
      unfold bottomScoreBad
      exact Set.mem_iUnion.mpr ⟨(-ctx.u 0, y), Set.mem_iUnion.mpr
        ⟨Finset.mem_product.mpr ⟨by simp, hy⟩, hlt⟩⟩
    have hσ0 : ∀ j, (0 : ℝ) ≤ ctx.u j := fun j => le_of_lt (by
      have h := hu j
      linarith [h.1, h.2.1, h.2.2.1])
    obtain ⟨j', hj', hbig'⟩ := hin
    have hflat' := flat_chain (X := X) (ω := ω) (t := ctx.tval) (a := ctxAge ctx) (σ := ctx.u)
      (i := ctx.i) (m := ctx.m) hω.1 hσ0 hJ (μ := ctx.mn (botA0 ctx) (ctx.u 0))
      (ν := ctx.mn (botA0 ctx) (-ctx.u 0)) (r := ctx.b * ctx.Y / 4) hup hdn hstr₁ hstr₂
      (j := j') hj'
    rw [← ctx.htval] at hflat'

    have hu0m : ctx.u 0 * (ctx.m : ℝ) ≤ (ctx.b / 2) * (ctx.m : ℝ) :=
      mul_le_mul_of_nonneg_right (hu 0).2.2.2 (Nat.cast_nonneg _)
    have hbx : ctx.b * x ≤ x := mul_le_of_le_one_left hx ctx.hb1
    rw [hYx] at hflat'
    nlinarith [hflat', hbig']

end TetrominoDeposition.Mix.SlopeRange
