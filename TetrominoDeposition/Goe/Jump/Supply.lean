/-
Le Chen. The hypotheses of L:goe-step give the laws on the rational sites: locality,
stationarity, the reversible pair and the relative level. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Pairs
public import TetrominoDeposition.Goe.Jump.Motion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Goe.Jump

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The law of the kernel of duration u on the rational sites. -/
def kerAt (P : Measure Ω) (K : ℝ → Ω → ℝ → ℝ → ℝ) (u : ℝ) : Measure Ker :=
  P.map fun ω => kerQ (K u ω)

instance (u : ℝ) : IsProbabilityMeasure (kerAt P K u) := by unfold kerAt; infer_instance

instance (t : ℝ) : IsProbabilityMeasure (kerLaw P K t) := by unfold kerLaw; infer_instance

/-- The point of the rational world. -/
def point (K : ℝ → Ω → ℝ → ℝ → ℝ) (B : S → ℝ → ℝ) (u : ℝ) (p : Ω × S) : Ker × Path :=
  (kerQ (K u p.1), pathQ (B p.2))

lemma point_meas {u : ℝ} (mK : Measurable (K u)) (mB : Measurable B) :
    Measurable (point K B u) :=
  (kerQ_meas.comp (mK.comp measurable_fst)).prodMk (pathQ_meas.comp (mB.comp measurable_snd))

lemma point_law {u : ℝ} (mK : Measurable (K u)) (mB : Measurable B) :
    (P.prod Q).map (point K B u) = (kerAt P K u).prod (pathLaw Q B) :=
  (Measure.map_prod_map P Q (kerQ_meas.comp mK) (pathQ_meas.comp mB)).symm

/-- Almost surely the maxima are finite. -/
def Finite (κ : Measure Ker) (β : Measure Path) : Prop :=
  ∀ᵐ z ∂κ.prod β, ∀ q : ℚ, BddAbove (range fun r : ℚ => z.2 r + z.1 r q)

lemma finite_set : MeasurableSet {z : Ker × Path |
    ∀ q : ℚ, BddAbove (range fun r : ℚ => z.2 r + z.1 r q)} := by
  have : {z : Ker × Path | ∀ q : ℚ, BddAbove (range fun r : ℚ => z.2 r + z.1 r q)} =
      ⋂ q : ℚ, {z | BddAbove (range fun r : ℚ => z.2 r + z.1 r q)} := by ext z; simp
  rw [this]
  refine .iInter fun q => measurableSet_bddAbove_range fun x => ?_
  exact ((measurable_pi_apply x).comp measurable_snd).add
    ((measurable_pi_apply q).comp ((measurable_pi_apply x).comp measurable_fst))

lemma finite_point {u : ℝ} (mK : Measurable (K u)) (mB : Measurable B)
    (h : ∀ᵐ p : Ω × S ∂P.prod Q, ∀ q : ℚ, BddAbove (range fun x => B p.2 x + K u p.1 x q)) :
    Finite (kerAt P K u) (pathLaw Q B) := by
  rw [Finite, ← point_law mK mB, ae_map_iff (point_meas mK mB).aemeasurable finite_set]
  filter_upwards [h] with p hp q
  refine (hp q).mono ?_
  rintro _ ⟨r, rfl⟩
  exact ⟨r, rfl⟩

lemma finite_forward (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) {u : ℝ} (h0 : 0 < u)
    (h1 : u ≤ 1) : Finite (kerAt P K u) (pathLaw Q B) := by
  refine finite_point (ev.kernel.measurable u h0 h1) hB.measurable ?_
  filter_upwards [ev.output u 0 h0 h1 (by simp)] with p hp q
  simpa using hp.1 q

/-- The confined maxima are attained almost surely. -/
lemma attained (cf : ConfinedMaxima P K Q B) {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1) (y : ℝ) :
    ∀ᵐ p : Ω × S ∂P.prod Q, ∃ x, IsMaxOn (fun x => B p.2 x + K u p.1 x y) univ x := by
  obtain ⟨C, k, hC, H⟩ := cf
  rw [ae_iff]
  refine nonpos_iff_eq_zero.1 (le_of_forall_gt fun c hc => ?_)
  have lim : Filter.Tendsto (fun ξ : ℝ => ENNReal.ofReal (C * Real.exp (-ξ))) Filter.atTop
      (nhds 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    rw [mul_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  obtain ⟨ξ, h2, h3⟩ := ((lim.eventually_lt_const hc).and (Filter.eventually_ge_atTop 1)).exists
  refine lt_of_le_of_lt (measure_mono ?_) ((H u y ξ h0 h1 h3).trans_lt h2)
  exact fun p hp hq => hp
    (hq y ⟨le_rfl, by have := Real.rpow_pos_of_pos h0 (2 / 3); linarith⟩).1

lemma finite_reverse (hB : TwoSidedMotion Q B) {u : ℝ} (mK : Measurable (K u))
    (cf : ConfinedMaxima P K Q B) (h0 : 0 < u) (h1 : u ≤ 1) :
    Finite (kerAt P K u) (pathLaw Q B) := by
  refine finite_point mK hB.measurable ?_
  rw [ae_all_iff]
  intro q
  filter_upwards [attained cf h0 h1 q] with p ⟨x, hx⟩
  refine ⟨B p.2 x + K u p.1 x q, ?_⟩
  rintro _ ⟨r, rfl⟩
  exact hx (mem_univ r)

/-- The law of the path is symmetric. -/
lemma path_sign (hB : TwoSidedMotion Q B) :
    (pathLaw Q B).map (fun (G : Path) q => -G q) = pathLaw Q B := by
  have h := (motion_unique (motion_neg hB) hB).comp pathQ_meas
  have m : Measurable fun σ => pathQ (B σ) := pathQ_meas.comp hB.measurable
  rw [pathLaw, Measure.map_map neg_meas m]
  exact h.map_eq

lemma finite_sign (hB : TwoSidedMotion Q B) {κ : Measure Ker} [IsProbabilityMeasure κ]
    (h : Finite κ (pathLaw Q B)) : ∀ᵐ z ∂κ.prod (pathLaw Q B), ∀ q : ℚ,
      BddAbove (range fun r : ℚ => -z.2 r + z.1 r q) := by
  have mp : MeasurePreserving (fun z : Ker × Path => (z.1, (fun q => -z.2 q : Path)))
      (κ.prod (pathLaw Q B)) (κ.prod (pathLaw Q B)) :=
    (MeasurePreserving.id κ).prod ⟨neg_meas, path_sign hB⟩
  exact mp.quasiMeasurePreserving.ae h

/-- The pinned output on the rational sites is the output. -/
lemma act_full {k : ℝ → ℝ → ℝ} {H : ℝ → ℝ} (hk : Continuous (uncurry k)) (hH : Continuous H)
    {q : ℚ} (bd : BddAbove (range fun r : ℚ => H r + k r q)) :
    act univ 0 (kerQ k) (pathQ H) q = fullOutput k H q := by
  have b : BddAbove (range fun x : {q : ℚ // (q : ℝ) ∈ univ} => H x.1 + k x.1 q) := by
    refine bd.mono ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨r.1, rfl⟩
  exact (act_eq (b := 0) (mem_univ _) b).trans (full_eq_rat hk hH q).symm

lemma reverse_eq (k : ℝ → ℝ → ℝ) (H : ℝ → ℝ) (x : ℝ) :
    reverseInput k H x = -fullOutput (fun a b => k b a) (fun y => -H y) x := by
  rw [reverseInput, fullOutput, iInf, Real.sInf_def, iSup]
  congr 2
  ext c
  simp only [mem_neg, mem_range]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, by linarith⟩
  · rintro ⟨y, hy⟩; exact ⟨y, by linarith⟩

/-- The output increments have the law of the path. -/
lemma still_law (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) {u : ℝ} (h0 : 0 < u)
    (h1 : u ≤ 1) : ((kerAt P K u).prod (pathLaw Q B)).map
      (fun z => pin 0 (act univ 0 z.1 z.2)) = pathLaw Q B := by
  have mK := ev.kernel.measurable u h0 h1
  have fin := finite_forward hB ev h0 h1
  rw [Finite, ← point_law mK hB.measurable, ae_map_iff (point_meas mK hB.measurable).aemeasurable
    finite_set] at fin
  rw [← point_law mK hB.measurable, Measure.map_map (by fun_prop) (point_meas mK hB.measurable)]
  refine Eq.trans (Measure.map_congr ?_) ((ev.stationary u h0 h1).comp pathQ_meas).map_eq
  filter_upwards [fin] with p hp
  ext q
  have e (q : ℚ) := act_full (ev.kernel.continuous u h0 h1 p.1) (hB.continuous p.2) (hp q)
  simp only [comp_apply, pin, point, e, pathQ, Rat.cast_zero]

/-- The reversible pair on the rational sites. -/
lemma pair_law (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B)
    (cf : ConfinedMaxima P (transposed K) Q B) (rp : ReversiblePair P K Q B) {u : ℝ} (h0 : 0 < u)
    (h1 : u ≤ 1) : ((kerAt P K u).prod (pathLaw Q B)).map (fun z => (z.2, act univ 0 z.1 z.2)) =
      ((kerAt P (transposed K) u).prod (pathLaw Q B)).map
        fun z => (pin 0 (back z.1 z.2), fun q => z.2 q - back z.1 z.2 0) := by
  have mK := ev.kernel.measurable u h0 h1
  have cK := ev.kernel.continuous u h0 h1
  have mK' : Measurable (transposed K u) := measurable_pi_iff.2 fun x => measurable_pi_iff.2
    fun y => (measurable_pi_apply x).comp ((measurable_pi_apply y).comp mK)
  have cK' (ω : Ω) : Continuous (uncurry (transposed K u ω)) := (cK ω).comp continuous_swap
  have mb : Measurable fun z : Ker × Path => back z.1 z.2 := by unfold back; fun_prop
  have mp' : Measurable fun z : Ker × Path =>
      (pin 0 (back z.1 z.2), (fun q => z.2 q - back z.1 z.2 0 : Path)) :=
    (pin_comp mb 0).prodMk (measurable_pi_iff.2 fun q => ((measurable_pi_apply q).comp
      measurable_snd).sub ((measurable_pi_apply 0).comp mb))
  have fin := finite_forward hB ev h0 h1
  have fin' := finite_sign hB (finite_reverse hB mK' cf h0 h1)
  have ms : MeasurableSet {z : Ker × Path |
      ∀ q : ℚ, BddAbove (range fun r : ℚ => -z.2 r + z.1 r q)} := by
    have m : Measurable fun z : Ker × Path => (z.1, (fun q => -z.2 q : Path)) :=
      measurable_fst.prodMk (neg_meas.comp measurable_snd)
    exact m finite_set
  rw [Finite, ← point_law mK hB.measurable, ae_map_iff (point_meas mK hB.measurable).aemeasurable
    finite_set] at fin
  rw [← point_law mK' hB.measurable, ae_map_iff (point_meas mK' hB.measurable).aemeasurable ms]
    at fin'
  have h := ((rp u h0 h1).comp (pathQ_meas.prodMap pathQ_meas)).map_eq
  rw [← point_law mK hB.measurable, ← point_law mK' hB.measurable,
    Measure.map_map (by fun_prop) (point_meas mK hB.measurable),
    Measure.map_map mp' (point_meas mK' hB.measurable)]
  refine Eq.trans (Measure.map_congr ?_) (h.trans (Measure.map_congr ?_))
  · filter_upwards [fin] with p hp
    refine Prod.ext rfl ?_
    ext q
    exact act_full (cK p.1) (hB.continuous p.2) (hp q)
  · filter_upwards [fin'] with p hp
    have e (q : ℚ) : back (point (transposed K) B u p).1 (point (transposed K) B u p).2 q =
        reverseInput (K u p.1) (B p.2) q := by
      rw [reverse_eq]
      exact congrArg Neg.neg (act_full (H := fun y => -B p.2 y) (cK' p.1)
        (hB.continuous p.2).neg (hp q))
    refine Prod.ext ?_ ?_
    · ext q
      simp only [comp_apply, Prod.map, pathQ, pin, e, Rat.cast_zero]
    · ext q
      simp only [comp_apply, Prod.map, pathQ, e, Rat.cast_zero]
      rfl

lemma Spread.mono {κ : Measure Ker} {β : Measure Path} {m : ℕ} {ρ l l' ε ε' : ℝ}
    (h : Spread κ β m ρ l ε) (hl : l' ≤ l) (hε : ε ≤ ε') : Spread κ β m ρ l' ε' := by
  intro n a b c hn hab hd hc
  obtain ⟨γ, h1, h2, h3, h4⟩ := h n a b c hn (fun i => ⟨(hab i).1, (hab i).2.trans hl⟩) hd hc
  exact ⟨γ, h1, h2, h3, h4.trans (ENNReal.ofReal_le_ofReal hε)⟩

end TetrominoDeposition.Goe.Jump
