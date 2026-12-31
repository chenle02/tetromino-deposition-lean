/- Le Chen. Finite samples of the input and the extremal value together. Adapted from
Goe/StationaryBFinite.lean. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.High
public import TetrominoDeposition.Goe.GeoBrownian.Action
public import TetrominoDeposition.Goe.GeoWalk.Compact
public import TetrominoDeposition.Goe.StationaryBTransfer
public import TetrominoDeposition.Goe.StationaryBLaw

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace TetrominoDeposition.Goe.Geo.Tilt

open StationaryB (tol tol_pos tol_zero tol_anti)
variable {Ω S T : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure Ω} {Q : Measure S} {μ : Measure T}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure μ]
  {w : T → Weights} {φ : ℕ → ℕ}
  {k : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ} {h : ℝ}

abbrev Vector (J : Finset ℝ) := (J → ℝ) × (J → ℝ)

def samplePair (J : Finset ℝ) (w : T → Weights) (h : ℝ) (rev : Bool) (m : ℕ)
    (q : T × Sample) : Vector J :=
  (fun x => sampled (scale m) q.2 x,
    fun x => obs w (scale m) (levels h m) rev q (index (scale m) x))

def limitPairAt (J : Finset ℝ) (k : ℝ → Ω → ℝ → ℝ → ℝ) (B : S → ℝ → ℝ)
    (h p : ℝ) (rev : Bool) (q : Ω × S) : Vector J :=
  (fun x => motion B p q.2 x, fun x => action rev (k h q.1) (motion B p q.2) x)

omit [IsProbabilityMeasure μ] in
lemma sampled_meas (hw : FairWeights μ w) (J : Finset ℝ) (rev : Bool) (m : ℕ) :
    Measurable (samplePair J w h rev m) := by
  refine (Measurable.of_eval fun x => ?_).prodMk (Measurable.of_eval fun x => obs_meas hw _ _ _ _)
  exact ((measurable_pi_apply _).comp (scaledH_meas _)).comp measurable_snd

lemma many (strip : LatticeStrip) (hw : FairWeights μ w)
    (hφ : StrictMono φ) (hd : IsDyadic h) (hh : 0 < h) (hh' : h ≤ 1)
    (p : ℝ) (rev : Bool) (J : Finset ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ I, Near μ h w φ R I → ∀ j : ℕ,
    ∀ᶠ m in atTop, Likely (μ.prod (law p)) δ
      (fun q => ∀ x ∈ J, Pass h w rev R (tol j) (φ m) (I m) x q) := by
  let d := δ / (J.card + 1)
  have dp : 0 < d := by unfold d; positivity
  have le : J.card * d ≤ δ := by
    unfold d
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  filter_upwards [(eventually_all_finset J).mpr fun x _ =>
    one strip hw hφ hd hh hh' p rev x dp] with R hr
  intro I hI j
  have he : tol j ≤ 1 := by simpa [tol] using tol_anti (show 0 ≤ j from Nat.zero_le j)
  filter_upwards [(eventually_all_finset J).mpr fun x hx => hr x hx I hI _ (tol_pos j) he] with m hm
  exact (Likely.all J _ hm).enlarge le

omit [MeasurableSpace T] in
private lemma seq {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hφ : StrictMono φ)
    {R : ℝ} {I : ℕ → T → Patch R} {L : Patch R} {b : C(ℝ,ℝ)} {K : ℝ → ℝ → ℝ}
    {u : ℕ → T × Sample} {rev : Bool} {J : Finset ℝ}
    (ht : Tendsto (fun j => Prod.map (I (m j)) (curve (scale (φ (m j)))) (u j))
      atTop (𝓝 (L,b)))
    (hl : ∀ x y, L (x,y) = K x y)
    (hc : ∀ y ∈ J, Capture rev K b R y)
    (hg : ∀ j, ∀ y ∈ J, Pass h w rev R (tol j) (φ (m j)) (I (m j)) y (u j)) :
    Tendsto (fun j => samplePair J w h rev (φ (m j)) (u j)) atTop
      (𝓝 ((fun y : J => b y, fun y : J => action rev K b y) : Vector J)) := by
  have hn := (scale_top hφ).comp hm
  apply Tendsto.prodMk_nhds
  · refine tendsto_pi_nhds.mpr fun y => ?_
    have t := (continuous_eval.tendsto (b, y.val)).comp (((continuous_snd.tendsto (L,b)).comp ht).prodMk_nhds ((sites y).comp hn))
    refine t.congr' (Eventually.of_forall fun j => ?_)
    exact curve_site (show 0 < scale (φ (m j)) by unfold scale; positivity) _ _
  · refine tendsto_pi_nhds.mpr fun y => ?_
    obtain ⟨hy,hup,z,hz,eq⟩ := hc y y.property
    refine test_limit hn hy (I := fun j => I (m j) (u j).1)
      (X := fun j => curve (scale (φ (m j))) (u j).2) (rev := rev) ht tol_zero
      (fun j => hg j y y.property) ?_ ?_
    · intro x
      simpa only [price,hl,score] using hup x
    · exact ⟨⟨z,abs_le.mp hz.le⟩, hz, by simpa only [price,hl,score] using eq⟩

theorem finite (strip : LatticeStrip) (cut : ContinuumCut) (hw : FairWeights μ w)
    (hl : GeoLimit μ w φ P k) (hs : QuadraticStrip P k ∧ QuadraticStrip P (transposed k))
    (hd : IsDyadic h) (hh : 0 < h) (hh' : h ≤ 1)
    (hb : LineBrownian Q 2 B) (p : ℝ) (rev : Bool) (J : Finset ℝ) :
    TendstoInDistribution (fun m => samplePair J w h rev (φ m)) atTop
      (limitPairAt J k B h p rev) (fun _ => μ.prod (law p)) (P.prod Q) := by
  have good := action_good cut hs hb hh (hl.measurable h hh) (hl.continuous h hh) p rev
  have mz : Measurable (limitPairAt J k B h p rev) := by
    refine (Measurable.of_eval fun x => ?_).prodMk (Measurable.of_eval fun y => (good y).1)
    exact (((measurable_pi_apply _).comp hb.measurable).comp measurable_snd).add_const _
  refine StationaryB.weak (fun _ => (sampled_meas hw J rev _).aemeasurable) mz.aemeasurable ?_
  intro δ hδ C hc
  obtain ⟨R₀,hR₀⟩ := (eventually_atTop.1 (many strip hw hl.mono hd hh hh' p rev J hδ))
  let r := fun j : ℕ => max 1 (max R₀ (j : ℝ))
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono
    (fun _ => le_max_of_le_right (le_max_right _ _)) tendsto_natCast_atTop_atTop
  refine StationaryB.exhaust (fun j q => ∀ y ∈ J,
    Capture rev (k h q.1) (motion B p q.2) (r j) y) ?_ ?_
  · have e := (ae_all_iff.mpr fun y : J => (good y).2)
    filter_upwards [e] with q hq
    exact (eventually_all_finset J).mpr fun y hy => capture (hq ⟨y,hy⟩) hr
  intro j
  obtain ⟨I,L,hL,hconv,hclose⟩ := hl.slices h hd hh hh' (r j) (le_max_left _ _)
  have hpass := hR₀ (r j) (le_max_of_le_right (le_max_left _ _)) I hclose
  let G := fun i m q => ∀ x ∈ J, Pass h w rev (r j) (tol i) (φ m) (I m) x q
  have hwk := compact_walk hb p
  have hx : TendstoInDistribution (fun m => curve (scale (φ m))) atTop (driftPath hb p)
      (fun _ => law p) Q := ⟨fun _ => hwk.forall_aemeasurable _, hwk.aemeasurable_limit,
        hwk.tendsto.comp (scale_top hl.mono)⟩
  refine StationaryB.closed_upper (StationaryB.joint hconv hx)
    (fun m => samplePair J w h rev (φ m)) (limitPairAt J k B h p rev) G ?_ (δ := δ) hpass
    (fun q => ∀ y ∈ J, Capture rev (k h q.1) (motion B p q.2) (r j) y) ?_ hc
  · intro i l hi m q hg x hX
    obtain ⟨hj,lo,k',hk',up⟩ := hg x hX
    exact ⟨hj,fun y hy => le_trans (sub_le_sub_left (tol_anti hi) _) (lo y hy),
      k',hk',up.trans (add_le_add le_rfl (tol_anti hi))⟩
  · refine Eventually.of_forall fun q hq m u hm hg ht => ?_
    exact seq (I := I) (u := u) (b := driftPath hb p q.2) hm hl.mono ht (hL q.1) hq hg

end TetrominoDeposition.Goe.Geo.Tilt
