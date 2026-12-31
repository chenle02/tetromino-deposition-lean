/-
Le Chen. T:sh-order. The moments of the samples, the losses and the two ages.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Twin.Cost
public import TetrominoDeposition.Endgame.TripleLocalClosure
public import TetrominoDeposition.Endgame.TripleEndpointsClosure
public import TetrominoDeposition.Endgame.TripleAgesImages

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Twin

open Graphical Cell Endgame Triple.Physical

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {ρ v : ℝ} {b : ℝ → ℝ}
  {A C c t₀ ε : ℝ}

lemma early (n : ℕ) : (n : Time) ≤ 2 * (n : Time) := by rw [two_mul]; exact le_add_self

lemma cast_ge (t : ℝ) : ∀ᶠ n : ℕ in atTop, t ≤ (n : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)

lemma scale_one (hb : SlabScale b A t₀) : ∀ᶠ n : ℕ in atTop, 1 ≤ b n :=
  (cast_ge t₀).mono fun n hn => (hb n hn).1

lemma middle_has (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (r : ℕ → ℕ) (n : ℕ) :
    HasLaw (slabMiddle ρ v N n) ((twoSlabLaws ρ v ν r P N).middle n) (ν.prod P) :=
  ⟨(middle_fit hρ n).pair_ae hN, rfl⟩

lemma fresh_has (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (r : ℕ → ℕ) (n : ℕ) :
    HasLaw (slabFresh ρ v N n) ((twoSlabLaws ρ v ν r P N).fresh n) (ν.prod P) :=
  ⟨(fresh_fit hρ n).pair_ae hN, rfl⟩

lemma far_has (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (r : ℕ → ℕ) (n : ℕ) :
    HasLaw (slabFar ρ v N n (r n)) ((twoSlabLaws ρ v ν r P N).far n) (ν.prod P) :=
  ⟨(far_fit hρ n (r n)).pair_ae hN, rfl⟩

omit [IsProbabilityMeasure ν] in
lemma gain_scale {ι : Type} {ω : ℕ → Measure (ι → ℝ)} {i : ι}
    (hg : GainMoments.{u} ρ v b C c t₀ ν) (hN : Clocks P N) (hT : SlabTails ρ v b C c t₀ P N)
    (s : ℕ → Time) (y : ℕ → ℤ) (hs : ∀ n, s n ≤ 2 * (n : Time))
    (h : ∀ n, (ω n).map (fun x => x i) = (ν.prod P).map (gainAt ρ v N (s n) (y n))) :
    Triple.AtScale ω i fun n => b n := by
  refine at_scale (y := fun n => gainAt ρ v N (s n) (y n)) (.of_forall h) fun q hq => ?_
  obtain ⟨K, t₁, hK, hk⟩ := hg q hq
  exact ⟨K, hK, (cast_ge t₁).mono fun n hn => hk Ω P N hN hT n hn (s n) (hs n) (y n)⟩

theorem gains (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hT : SlabTails ρ v b C c t₀ P N)
    (hg : GainMoments.{u} ρ v b C c t₀ ν) (r : ℕ → ℕ) :
    let L := twoSlabLaws ρ v ν r P N
    Triple.Gains (fun n => (L.middle n).map (Triple.readMiddle (r n)))
      (fun n => (L.fresh n).map (Triple.readFresh (r n))) fun n => b n := by
  intro L
  have h (n : ℕ) (i : Triple.Middle) := coordinate_map (middle_has (v := v) (ν := ν) hN hρ r n)
    (Triple.measurable_readMiddle (r n)) i
  exact ⟨gain_scale hg hN hT _ (fun _ => 0) early fun n => h n .gainZero,
    gain_scale hg hN hT _ (fun n => r n) early fun n => h n .gainPlus,
    gain_scale hg hN hT _ (fun n => -(r n : ℤ)) early fun n => h n .gainMinus,
    gain_scale hg hN hT (fun n => 2 * (n : Time)) (fun _ => 0) (fun _ => le_rfl)
      fun n => h n .gainTwo,
    gain_scale hg hN hT _ (fun _ => 0) early fun n => coordinate_map
      (fresh_has (v := v) (ν := ν) hN hρ r n) (Triple.measurable_readFresh (r n)) .gain⟩

theorem endpoints (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) {d : ℝ≥0}
    (hw : Gaussian.Walk ν d) (r : ℕ → ℕ) :
    let L := twoSlabLaws ρ v ν r P N
    Triple.Endpoints (fun n => (L.middle n).map (Triple.readMiddle (r n)))
      (fun n => (L.fresh n).map (Triple.readFresh (r n))) r := by
  intro L
  have hp := probable (P := P) (N := N) (ν := ν) ρ v r
  have := fun n => (hp n).2.2.2.1
  have := fun n => (hp n).2.2.2.2.1
  have hf : (ν.prod P).map Prod.fst = ν := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  refine tripleEndpoints d r ν L.middle L.fresh hw (.of_forall fun n => ⟨?_, ?_⟩)
  · exact (project_law (middle_has (v := v) (ν := ν) hN hρ r n) (p := fun s => s.2.1)
      measurable_snd.fst).map_eq.symm.trans hf
  · exact (project_law (fresh_has (v := v) (ν := ν) hN hρ r n) (p := fun s => s.2.1)
      measurable_snd.fst).map_eq.symm.trans hf

lemma smaller {S : Type*} [MeasurableSpace S] {μ : Measure S} {f g : S → ℝ} {q K x : ℝ}
    (hq : 1 ≤ q) (hf : AEMeasurable f μ) (hg : Moment μ g q K x)
    (hle : ∀ᵐ s ∂μ, |f s| ≤ |g s|) : Moment μ f q K x := by
  have hp : ∀ᵐ s ∂μ, |f s| ^ q ≤ |g s| ^ q :=
    hle.mono fun _ h => Real.rpow_le_rpow (abs_nonneg _) h (by linarith)
  have hi : Integrable (fun s => |f s| ^ q) μ := by
    refine hg.2.1.mono' ((continuous_abs.measurable.comp_aemeasurable hf).pow_const
      q).aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)] using hp
  exact ⟨hf, hi, (integral_mono_ae hi hg.2.1 hp).trans hg.2.2⟩

omit [IsProbabilityMeasure ν] in
/-- The radius r(n) is at least n^ε widths, so each restriction is one of `ConfinedPaths`. -/
lemma loss_moments (hN : Clocks P N) (hT : SlabTails ρ v b C c t₀ P N)
    (hb : SlabScale b A t₀) (hc : ConfinedPaths.{u} ρ v b C c t₀ ν) (hε : 0 < ε) {q M : ℝ}
    (hq : 1 ≤ q) (hM : 0 < M) :
    let r := Doubling.radius (fun n : ℕ => b n) ε
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ s : Time, s ≤ 2 * (n : Time) → ∀ (y : ℤ) (k : Cut),
      Moment (ν.prod P) (lossAt ρ N k s y (r n)) q K ((n : ℝ) ^ (-M)) := by
  intro r
  obtain ⟨K, t₁, hK, h⟩ := hc 1 ε q M zero_lt_one hε hq hM
  refine ⟨K, hK, ?_⟩
  filter_upwards [scale_one hb, cast_ge t₁] with n h1 ht s hs y k
  have hw : 0 < b n ^ 2 := pow_pos (zero_lt_one.trans_le h1) _
  have hm : 1 * (n : ℝ) ^ ε ≤ r n / b n ^ 2 := by
    rw [one_mul]
    exact (le_div_iff₀ hw).mpr (Nat.le_ceil _)
  have h₁ := (h Ω P N hN hT n ht s hs y _ hm k).2
  rwa [div_mul_cancel₀ _ hw.ne'] at h₁

theorem losses (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hT : SlabTails ρ v b C c t₀ P N)
    (hb : SlabScale b A t₀) (hc : ConfinedPaths.{u} ρ v b C c t₀ ν) (hp : Offers.Pinned ν)
    (hε : 0 < ε) :
    let r := Doubling.radius (fun n : ℕ => b n) ε
    let L := twoSlabLaws ρ v ν r P N
    Triple.RapidLosses (fun n => (L.middle n).map (Triple.readMiddle (r n)))
      fun n => (L.fresh n).map (Triple.readFresh (r n)) := by
  intro r L M hM
  have hs : ∀ᵐ w ∂ν.prod P, good (N w.2) ∧ w.1 0 = 0 :=
    (Gains.good_ae hN ν).and (Measure.quasiMeasurePreserving_fst.ae hp)
  constructor
  · refine at_scale (.of_forall fun n => coordinate_map (middle_has (v := v) (ν := ν) hN hρ r n)
      (Triple.measurable_readMiddle (r n)) .loss) fun q hq => ?_
    obtain ⟨K, hK, h⟩ := loss_moments hN hT hb hc hε hq hM
    refine ⟨K, hK, h.mono fun n h => smaller hq ?_ (h _ le_rfl 0 .path) ?_⟩
    · exact (project_law (middle_has (v := v) (ν := ν) hN hρ r n)
        (p := fun s => Triple.readMiddle (r n) s .loss)
        (Triple.measurable_readMiddle (r n)).eval).aemeasurable
    · filter_upwards [hs] with w hw
      have h := middle_cost hρ v n (r n) (w.1, N w.2) hw.1 hw.2
      exact (abs_of_nonneg h.1).trans_le (h.2.trans (le_abs_self _))
  · refine at_scale (.of_forall fun n => coordinate_map (fresh_has (v := v) (ν := ν) hN hρ r n)
      (Triple.measurable_readFresh (r n)) .loss) fun q hq => ?_
    obtain ⟨K, hK, h⟩ := loss_moments hN hT hb hc hε hq hM
    refine ⟨K, hK, h.mono fun n h => smaller hq ?_ (h _ (early n) 0 .start) ?_⟩
    · exact (project_law (fresh_has (v := v) (ν := ν) hN hρ r n)
        (p := fun s => Triple.readFresh (r n) s .loss)
        (Triple.measurable_readFresh (r n)).eval).aemeasurable
    · filter_upwards [hs] with w hw
      exact (congrArg abs (fresh_cost hρ v n (r n) (w.1, N w.2) hw.1 hw.2)).le

/-- The gain over the first slab, over both and over a fresh one, each with its walk. -/
theorem ages (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (r : ℕ → ℕ) :
    let L := twoSlabLaws ρ v ν r P N
    Triple.Ages L.middle L.fresh L.age := by
  intro L
  refine .of_forall fun n => ⟨?_, ?_, ?_⟩
  · exact (project_law (middle_has (v := v) (ν := ν) hN hρ r n)
      (p := fun s => (s.2.1, s.2.2.1 0)) (measurable_snd.fst.prodMk
        ((measurable_pi_apply 0).comp measurable_snd.snd.fst))).map_eq.symm
  · refine (project_law (middle_has (v := v) (ν := ν) hN hρ r n)
      (p := fun s => (s.2.1, s.2.2.2))
      (measurable_snd.fst.prodMk measurable_snd.snd.snd)).map_eq.symm.trans ?_
    change (ν.prod P).map (fun w => (w.1, gainAt ρ v N (2 * (n : Time)) 0 w)) =
      (ν.prod P).map fun w => (w.1, gainAt ρ v N (2 * n : ℕ) 0 w)
    rw [Nat.cast_mul, Nat.cast_ofNat]
  · exact (project_law (fresh_has (v := v) (ν := ν) hN hρ r n) (p := fun s => (s.2.1, s.2.2))
      (measurable_snd.fst.prodMk measurable_snd.snd)).map_eq.symm

theorem cuts (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hT : SlabTails ρ v b C c t₀ P N)
    (hb : SlabScale b A t₀) (hc : ConfinedPaths.{u} ρ v b C c t₀ ν) (hε : 0 < ε) :
    let r := Doubling.radius (fun n : ℕ => b n) ε
    let L := twoSlabLaws ρ v ν r P N
    Triple.Cuts r L.middle L.far := by
  intro r L
  refine ⟨.of_forall fun n => ?_, fun M hM i => ?_⟩
  · exact (project_law (far_has (v := v) (ν := ν) hN hρ r n) (p := fun s => (s.1, s.2.1))
      (measurable_fst.prodMk measurable_snd.fst)).map_eq.symm.trans
      (project_law (middle_has (v := v) (ν := ν) hN hρ r n)
        (Triple.measurable_readEnds (r n))).map_eq
  · refine at_scale (.of_forall fun n => coordinate_map (far_has (v := v) (ν := ν) hN hρ r n)
      measurable_snd.snd i) fun q hq => ?_
    obtain ⟨K, t₁, hK, h⟩ := hc (1 / 16) ε q M (by norm_num) hε hq hM
    refine ⟨K, hK, ?_⟩
    filter_upwards [cut_radius hε (scale_one hb), cast_ge t₁] with n hr ht
    obtain ⟨m, hm, hr⟩ := hr
    have hh (s : Time) (hs : s ≤ 2 * (n : Time)) (y : ℤ) :
        Moment (ν.prod P) (lossAt ρ N .path s y (r n / 8 : ℕ)) q K ((n : ℝ) ^ (-M)) := by
      have h₀ := (h Ω P N hN hT n ht s hs y m hm .path).2
      rw [hr] at h₀
      exact h₀
    cases i
    · exact hh n (early n) 0
    · exact hh _ le_rfl 0
    · exact hh n (early n) (r n)
    · exact hh n (early n) (-(r n : ℤ))

end TetrominoDeposition.Sh.Twin
