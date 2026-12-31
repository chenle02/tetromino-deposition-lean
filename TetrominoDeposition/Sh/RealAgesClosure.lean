/-
Le Chen. T:sh-order. The order t^(2/3) of the variance of the square's anchor at
every real age, from the units W1 to W8. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.RealAgesTarget
public import TetrominoDeposition.Sh.SlabDoublingClosure
public import TetrominoDeposition.Sh.SlabResponseLowerClosure
public import TetrominoDeposition.Sh.AnchorSquaresClosure
public import TetrominoDeposition.Sh.AnchorReplacementClosure
public import TetrominoDeposition.Sh.AnchorWalkClosure
public import TetrominoDeposition.Endgame.DyadicClosure

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell Endgame

universe u

namespace RealAge

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma score_anchor (hN : Clocks P N) (t : Time) :
    anchorScore N t 0 0 =ᵐ[P] flatAnchor N t 0 :=
  (search_event hN).mono fun _ h => Transfer.flat_score h.1 t 0

/-- The clocks of one slab are a measurable function of all clocks. -/
lemma slab_measurable (a t : Time) (y : ℤ) : Measurable fun n : Counts => anchorSlab n a t y := by
  have m (i : ℤ) (r : Time) : Measurable fun n : Counts => n i r :=
    (measurable_pi_apply r).comp (measurable_pi_apply i)
  refine Measurable.of_eval fun i => Measurable.of_eval fun r => ?_
  exact (measurable_of_countable fun p : ℕ × ℕ => p.1 - p.2).comp
    ((m (i + y) (a + min r t)).prodMk (m (i + y) a))

/-- The path choices of V2 are the directions of W6 at output zero, with the same constants. -/
lemma directions {choose : AnchorPathRule} {v C c t₀ : ℝ} {b : ℝ → ℝ}
    (h : AnchorChosenPaths.{u} choose v b C c t₀) (hN : Clocks P N) :
    SlabDirections 1 v b C c t₀ P N := by
  intro t ht
  obtain ⟨meas, h⟩ := h t (by simpa using ht)
  obtain ⟨path, int, pos, neg, ex⟩ := h Ω P N hN 0 0
  let word := fun (τ : Bool) (p : Ω × Bool) => choose t τ (anchorSlab (N p.1) 0 t 0, p.2)
  have mw {E : Type} [MeasurableSpace E] (τ : Bool) (f : List ℤ → E) :
      Measurable fun p => f (word τ p) := by
    let _ : MeasurableSpace (List ℤ) := ⊤
    have a : Measurable (choose t τ) := measurable_to_countable' fun w => meas τ w
    exact (measurable_from_top (f := f)).comp (a.comp
      (((slab_measurable 0 t 0).comp (hN.1.comp measurable_fst)).prodMk measurable_snd))
  have good : ∀ᵐ p ∂P.prod (bernoulliMeasure true false unitInterval.half),
      Graphical.good (N p.1) :=
    Measure.quasiMeasurePreserving_fst.ae ((search_event hN).mono fun _ h => h.1)
  refine ⟨fun τ p => (word τ p).sum, fun τ p => reward 1 (word τ p),
    fun τ => ⟨(mw τ List.sum).aemeasurable, (mw τ (reward 1)).aemeasurable⟩, ?_,
    fun τ => ⟨int τ, ?_, ex τ⟩⟩
  · filter_upwards [path, good] with p hp hg τ
    have e := (((pathMaxima 1 ⟨zero_le_one, le_rfl⟩).2 (N p.1) hg full).2 0 t zero_le 0).2.2.1
      (word τ p).sum
    have q : reward 1 (word τ p) ∈ valuesAt 1 (N p.1) full 0 t (word τ p).sum 0 :=
      ⟨word τ p, by simpa only [zero_add] using hp τ⟩
    cases a : best 1 (N p.1) full 0 t (word τ p).sum 0 with
    | bot => exact absurd (e.1.1 a) (Set.ne_empty_iff_nonempty.2 ⟨_, q⟩)
    | coe u => exact WithBot.coe_le_coe.2 (((e.2.1 u).1 a).2 q)
  · cases τ
    · have n : (∫ p, ((word false p).sum : ℝ) ∂P.prod (bernoulliMeasure true false
          unitInterval.half)) ≤ -(c * b t ^ 2) := neg
      simp only [Bool.false_eq_true, ite_false, neg_one_mul]
      exact le_neg_of_le_neg n
    · simp only [ite_true, one_mul]
      exact pos

/-- The order of b(t)² at real ages, from one clock space with the tails and the directions. -/
theorem scale_order {ρ v A C c t₀ C' c' t₂ : ℝ} {g b : ℝ → ℝ} {σ ν : Gaussian.Law}
    [IsProbabilityMeasure σ] [IsProbabilityMeasure ν] {D : ℝ≥0} (hB : PhysicalScaleProps g b)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (hA : 1 ≤ A) (hC : 0 < C) (hc : 0 < c) (hb : SlabScale b A t₀)
    (hp : Offers.Pinned σ) (ho : Oscillation σ) (hi : SlabInvariant.{u} ρ σ)
    (hD : 0 < D) (hw : Gaussian.Walk ν D) (hν : Oscillation ν) {d d₀ ε e : ℝ} (h1 : 0 < ε)
    (h2 : ε < d₀) (h3 : d₀ < d) (h' : 5 * ε < e)
    (cmp : Offers.Compare (fun n => b n) d e (fun _ => σ) ν)
    (hN : Clocks P N) (hT : SlabTails ρ v b C c t₀ P N) (hC' : 0 < C') (hc' : 0 < c')
    (hZ : SlabDirections ρ v b C' c' t₂ P N) :
    ∃ k K T : ℝ, 0 < k ∧ k ≤ K ∧ 0 < T ∧ ∀ t : ℝ, T ≤ t →
      k * t ^ (2 / 3 : ℝ) ≤ b t ^ 2 ∧ b t ^ 2 ≤ K * t ^ (2 / 3 : ℝ) := by
  obtain ⟨gm, di, -⟩ := slabRestriction.{u} ρ hρ v b A C c t₀ hA hC hc hb ν hν
  obtain ⟨-, -, K, t₁, hK, up⟩ :=
    slabResponseUpper.{u} ρ hρ v b A C c t₀ hA hC hc hb ν D hD hw gm di
  obtain ⟨k, t₃, hk, low⟩ :=
    slabResponseLower.{u} ρ hρ v b A C c t₀ hA hC hc hb ν D hD hw gm di C' c' t₂ hC' hc'
  obtain ⟨δ, E, t₄, hδ, hE, dbl⟩ := slabDoubling.{u} ρ hρ v b A C c t₀ hA hC hc hb σ hp ho hi
    ν D hD hw hν d d₀ ε e h1 h2 h3 h' cmp
  obtain ⟨pos, -, mono, -, -, ratio⟩ := hB
  refine dyadicOrder (fun n => slabResponse ρ v ν P N n) b (fun t => b t ^ 2) ?_
    ⟨k, K, hk, hK, ?_⟩ ⟨δ, E, hδ, hE, ?_⟩ ⟨1, √2, one_pos, by positivity, ?_⟩
    ⟨1, 1, one_pos, one_pos, .of_forall fun t => by simp⟩
  · filter_upwards [eventually_gt_atTop 0] with t ht using pos t ht
  · filter_upwards [eventually_ge_atTop ⌈max t₁ t₃⌉₊] with n hn
    have hn := Nat.ceil_le.1 hn
    exact ⟨low Ω P N hN hT n ((le_max_right _ _).trans hn) hZ,
      up Ω P N hN hT n ((le_max_left _ _).trans hn)⟩
  · filter_upwards [eventually_ge_atTop ⌈t₄⌉₊] with n hn
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using dbl Ω P N hN hT n (Nat.ceil_le.1 hn)
  · filter_upwards [eventually_gt_atTop 0] with s hs t h h2
    refine ⟨by simpa using mono hs (hs.trans_le h) h, ?_⟩
    have q : √(t / s) ≤ √2 := Real.sqrt_le_sqrt ((div_le_iff₀ hs).2 h2)
    exact (div_le_iff₀ (pos s hs)).1 ((ratio s t hs h).trans q)

/-- From b(t)² to the variance of the anchor, by the comparison of V3. -/
theorem anchor_order {b : ℝ → ℝ} {c C t₀ k K T : ℝ} (c0 : 0 < c) (C0 : 0 < C) (h0 : 1 ≤ t₀)
    (pos : ∀ t, 0 < t → 0 < b t) (H : Duration.Heights.{u} b c C t₀) (hk : 0 < k) (hkK : k ≤ K)
    (h : ∀ t : ℝ, T ≤ t → k * t ^ (2 / 3 : ℝ) ≤ b t ^ 2 ∧ b t ^ 2 ≤ K * t ^ (2 / 3 : ℝ)) :
    AnchorOrder.{u} := by
  have K0 := hk.trans_le hkK
  refine ⟨min (c ^ 2 * k) (C ^ 2 * K), C ^ 2 * K, max t₀ T, by positivity, min_le_right _ _,
    h0.trans (le_max_left _ _), ?_⟩
  intro Ω _ P _ N hN t ht
  have t1 : t₀ ≤ (t : ℝ) := (le_max_left _ _).trans ht
  obtain ⟨m, -, -, -, low, up, -⟩ := H Ω P N hN t t1
  obtain ⟨b1, b2⟩ := h t ((le_max_right _ _).trans ht)
  have p := pos t (by linarith)
  have e := score_anchor hN t
  have q := Real.sq_sqrt (variance_nonneg (anchorScore N t 0 0) P)
  refine ⟨(memLp_congr_ae e).1 m, ?_, ?_⟩
  · rw [← variance_congr e, ← q]
    calc min (c ^ 2 * k) (C ^ 2 * K) * (t : ℝ) ^ (2 / 3 : ℝ)
        ≤ c ^ 2 * k * (t : ℝ) ^ (2 / 3 : ℝ) := by gcongr; exact min_le_left _ _
      _ = c ^ 2 * (k * (t : ℝ) ^ (2 / 3 : ℝ)) := by ring
      _ ≤ c ^ 2 * b t ^ 2 := by gcongr
      _ = (c * b t) ^ 2 := by ring
      _ ≤ _ := by gcongr
  · rw [← variance_congr e, ← q]
    calc √(variance (anchorScore N t 0 0) P) ^ 2 ≤ (C * b t) ^ 2 := by gcongr
      _ = C ^ 2 * b t ^ 2 := by ring
      _ ≤ C ^ 2 * (K * (t : ℝ) ^ (2 / 3 : ℝ)) := by gcongr
      _ = _ := by ring

end RealAge

open RealAge

/-- Unit W9. -/
theorem realAges : RealAges.{u} := by
  intro h1 h2 h3 hm
  by_cases ex : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (N : Ω → Counts), Clocks P N
  swap
  · exact ⟨1, 1, 1, one_pos, le_rfl, le_rfl, fun Ω _ P i N hN => (ex ⟨Ω, _, P, i, N, hN⟩).elim⟩
  obtain ⟨Ω, _, P, _, N, hN⟩ := ex
  obtain ⟨g', _, same, -, -, ⟨a, c₃, C₃, t₃, a0, c0, C0, t1, all⟩, -⟩ := id h3
  obtain ⟨g, b, hb, C, c, t₀, hC, hc, -, choose, hZ, σ, att, -, past, h⟩ := id h2
  obtain ⟨speed, tails, -⟩ := h Ω P N hN
  obtain rfl : g' = g := (same Ω P N hN).1.symm.trans speed
  have root : Duration.Root g' b := fun t ht => ⟨(hb.1 t ht).1, (hb.1 t ht).2.1⟩
  obtain ⟨ratio, heights⟩ := all b root
  have hσ : AnchorProfile.{u} σ := ⟨att, past⟩
  obtain ⟨_, -, osc, inv, δ, D, d0, d1, mix, step, ν, _, walk, oν⟩ := anchorWalk h1 hm σ hσ
  have sq := (anchorSquares h1).2 h2 h3 σ hσ
  obtain ⟨p, k, t₄, p0, k0, low⟩ := Adjacent.lower_power a0 c0 t1 root ratio
  obtain ⟨d, d₀, ε, e, K, e1, e2, e3, e4, K0, cmp⟩ :=
    anchorReplacement h1 σ hσ sq δ D d0 d1 mix step (fun n => b n) p k p0 k0
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop t₄ |>.mono fun n hn => low n hn)
  obtain ⟨T, -, scale⟩ := Adjacent.slab_scale hb
  obtain ⟨k', K', T', k1, kK, -, ord⟩ := scale_order (Adjacent.scale_props hb)
    ⟨zero_le_one, le_rfl⟩ one_le_two hC hc (scale (max T t₀) (le_max_left _ _)) att.2.1 osc inv
    step.1 walk oν e1 e2 e3 e4 ⟨K, K0, cmp.mono fun n h I hI hs f => h ν walk I hI hs f⟩ hN
    (Adjacent.slab_tails (le_max_right _ _) tails) hC hc (directions hZ hN)
  exact anchor_order c0 C0 t1 (fun t ht => (root t ht).1) heights k1 kK ord

end TetrominoDeposition.Sh
