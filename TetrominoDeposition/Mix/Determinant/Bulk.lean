/-
Le Chen. The sample in sticky units, the measure of the bulk of cuts,
and the interfaces of the exchange for one copy on a normalized set of cuts. The three losses
are premises here. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ExchangeRadiiTarget
public import TetrominoDeposition.Exchange.TimesOne

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Determinant

open Ages (Diagram)
open Exchange

variable {S : Type*} [MeasurableSpace S]

/-! ### The sample in sticky units -/

/-- Prices times α, with the cap of the slack in sticky units. -/
def scaled (X : Diagram S) (s : Sample S) : Sample S :=
  { s with
    price := fun o ω => X.α * s.price o ω
    capped := fun L o ω => X.α * s.capped (L / X.d) o ω }

lemma scaled_regular (X : Diagram S) {s : Sample S} (hs : s.Regular) : (scaled X s).Regular := by
  have hα := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.2 hα
  have dd : X.d ^ 2 = X.α := Real.sq_sqrt hα.le
  exact {
    price := hs.price.const_mul _
    capped := fun L => (hs.capped (L / X.d)).const_mul _
    meeting := hs.meeting
    meets := hs.meets
    counted := hs.counted
    reach := hs.reach
    steps := hs.steps
    meeting_nonneg := hs.meeting_nonneg
    capped_nonneg := fun L o ω hL =>
      mul_nonneg hα.le (hs.capped_nonneg _ o ω (div_pos hL hd))
    capped_le := fun L o ω hL =>
      mul_le_mul_of_nonneg_left (hs.capped_le _ o ω (div_pos hL hd)) hα.le
    capped_cap := fun L o ω hL => by
      refine (mul_le_mul_of_nonneg_left (hs.capped_cap _ o ω (div_pos hL hd)) hα.le).trans_eq ?_
      rw [div_pow, dd]
      field_simp
    sizes := hs.sizes }

/-! ### The bulk -/

lemma bulk_eq (X : Diagram S) (ζ ρ : ℝ) (n : ℕ) : exchangeBulk X ζ ρ n =
    Icc ((n:ℝ) ^ (1-ρ/8) / X.α) ((n:ℝ) ^ (1+ζ) / 2 / X.α) ×ˢ
      {z : ℤ | |(z:ℝ)| ≤ (n:ℝ) ^ (4:ℝ)} := by
  ext ⟨t, z⟩
  have h := X.pos
  simp only [exchangeBulk, bulk, mem_ofPred_eq, mem_prod, mem_Icc, div_le_iff₀ h, le_div_iff₀ h,
    mul_comm (X.α:ℝ) t, and_assoc]

lemma sticky_bulk_meas (X : Diagram S) (ζ ρ : ℝ) (n : ℕ) :
    MeasurableSet (exchangeBulk X ζ ρ n) := by
  rw [bulk_eq]
  exact measurableSet_Icc.prod MeasurableSet.of_discrete

lemma alpha_hor (X : Diagram S) (ζ : ℝ) (n : ℕ) : X.α * stickyHor X ζ n = (n:ℝ) ^ (1+ζ) :=
  mul_div_cancel₀ _ X.pos.ne'

/-- The mass of the bulk is at most 3 n^(11/2), for every fraction. -/
lemma sticky_bulk_upper (X : Diagram S) {ζ : ℝ} (hζ : ζ ≤ 1/2) (ρ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    cuts X.α (stickyHor X ζ n) (exchangeBulk X ζ ρ n) ≤
      ENNReal.ofReal (3 * (n:ℝ) ^ (11/2 : ℝ)) := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (0:ℝ) ≤ (n:ℝ) ^ (4:ℝ) := by positivity
  have hh : 0 ≤ stickyHor X ζ n := div_nonneg (by positivity) X.pos.le
  refine (measure_mono (t := {o : Cut | |(o.2:ℝ)| ≤ (n:ℝ) ^ (4:ℝ)})
    fun o (ho : o ∈ exchangeBulk X ζ ρ n) => ho.2.2).trans ((cuts_sites h4).trans ?_)
  rw [← ENNReal.ofReal_mul X.pos.le, alpha_hor, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have ha : (n:ℝ) ^ (1+ζ) ≤ (n:ℝ) ^ (3/2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
  have hb : 1 ≤ (n:ℝ) ^ (4:ℝ) := Real.one_le_rpow n1 (by norm_num)
  have hc : (n:ℝ) ^ (3/2 : ℝ) * (n:ℝ) ^ (4:ℝ) = (n:ℝ) ^ (11/2 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  calc _ ≤ (n:ℝ) ^ (3/2 : ℝ) * (3 * (n:ℝ) ^ (4:ℝ)) := by gcongr; linarith
    _ = _ := by rw [← hc]; ring

/-- Its mass is positive as soon as the interval of times is not empty. -/
lemma sticky_bulk_pos (X : Diagram S) (ζ ρ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (h : (n:ℝ) ^ (1-ρ/8) < (n:ℝ) ^ (1+ζ) / 2) :
    cuts X.α (stickyHor X ζ n) (exchangeBulk X ζ ρ n) ≠ 0 := by
  have hα := X.pos
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have l0 : 0 < (n:ℝ) ^ (1-ρ/8) := Real.rpow_pos_of_pos n0 _
  have inside : Icc ((n:ℝ) ^ (1-ρ/8) / X.α) ((n:ℝ) ^ (1+ζ) / 2 / X.α) ⊆
      Ioo 0 (stickyHor X ζ n) := fun t ht => by
    refine ⟨(div_pos l0 hα).trans_le ht.1, ht.2.trans_lt ?_⟩
    exact div_lt_div_of_pos_right (half_lt_self (Real.rpow_pos_of_pos n0 _)) hα
  rw [bulk_eq, cuts, Measure.prod_prod, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Icc, inter_eq_left.2 inside, Real.volume_Icc]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact (ENNReal.ofReal_pos.2 hα).ne'
  · exact (ENNReal.ofReal_pos.2 (sub_pos.2 (div_lt_div_of_pos_right h hα))).ne'
  · rw [Ne, Measure.count_eq_zero_iff]
    exact Set.Nonempty.ne_empty ⟨0, by simp⟩

/-! ### One copy -/

/-- One copy of the experiment for a sample, with the untruncated totals over all cuts. -/
def copyOf (s : Sample S) (P : Measure S) (ν : Measure Cut) (L : ℝ) (bad : Set (Cut × S)) :
    Ordered.Experiment (Cut × S) where
  x := fun z => s.capped L z.1 z.2
  y := fun z => s.meeting z.1 z.2
  bad := bad
  fullX := ∫ o, ∫ ω, s.price o ω ∂P ∂ν
  fullY := ∫ o, ∫ ω, s.meeting o ω ∂P ∂ν

/-- The three interfaces for one list from the losses, on any set of cuts of finite positive
mass. -/
lemma one_copy {s : Sample S} (hs : s.Regular) {P : Measure S} [IsProbabilityMeasure P]
    {ν : Measure Cut} [SigmaFinite ν] {B : Set Cut} (hB : MeasurableSet B) (h0 : ν B ≠ 0)
    (ht : ν B ≠ ⊤) {bad : Set (Cut × S)} (hbad : MeasurableSet bad) {L M U D R : ℝ} (hL : 0 < L)
    (hU : 0 ≤ U) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hcap : ∀ o ω, s.meeting o ω ≤ 2 ∧ s.capped L o ω + s.meeting o ω ≤ M)
    (hall : ∫⁻ ω, s.mass ν univ ω ∂P ≤ ENNReal.ofReal U)
    (hcut : ∫⁻ ω, ∫⁻ o, ENNReal.ofReal (s.price o ω - s.capped L o ω) ∂ν ∂P ≤
      ENNReal.ofReal (R/2))
    (hout : ∫⁻ ω, s.mass ν Bᶜ ω ∂P ≤ ENNReal.ofReal (R/2))
    (hdis : ∫⁻ z in bad ∩ B ×ˢ univ, ENNReal.ofReal (s.capped L z.1 z.2 + s.meeting z.1 z.2)
      ∂ν.prod P ≤ ENNReal.ofReal D) :
    let Q := ((ν B)⁻¹ • ν.restrict B).prod P
    let e := copyOf s P ν L bad
    ∃ u : ℝ, Ordered.TimeInput e Q (ν.real B) M U R u ∧
      Ordered.OutsideInput e Q (ν.real B) R u ∧ Ordered.DiscardInput e Q (ν.real B) D := by
  intro Q e
  have hBu : MeasurableSet (B ×ˢ (univ : Set S)) := hB.prod MeasurableSet.univ
  have : IsProbabilityMeasure ((ν B)⁻¹ • ν.restrict B) := normal_prob h0 ht
  have : IsProbabilityMeasure Q :=
    inferInstanceAs (IsProbabilityMeasure (((ν B)⁻¹ • ν.restrict B).prod P))
  obtain ⟨ix, iy, x0, y0, hxy⟩ := hs.integrals (P := P) (ν := ν) hU hall
  have ex : e.fullX = ∫ z, Function.uncurry s.price z ∂ν.prod P := (integral_prod _ ix).symm
  have ey : e.fullY = ∫ z, Function.uncurry s.meeting z ∂ν.prod P := (integral_prod _ iy).symm
  have bx : e.bulkX Q (ν.real B) =
      ∫ z in B ×ˢ univ, Function.uncurry (s.capped L) z ∂ν.prod P := normal_whole h0 ht _
  have hby : e.bulkY Q (ν.real B) =
      ∫ z in B ×ˢ univ, Function.uncurry s.meeting z ∂ν.prod P := normal_whole h0 ht _
  have ic : Integrable (Function.uncurry (s.capped L)) (ν.prod P) :=
    ix.mono (hs.capped L).aestronglyMeasurable (Eventually.of_forall fun z => by
      change ‖s.capped L z.1 z.2‖ ≤ ‖s.price z.1 z.2‖
      rw [Real.norm_of_nonneg (hs.capped_nonneg L z.1 z.2 hL),
        Real.norm_of_nonneg (hs.price_nonneg z.1 z.2)]
      exact hs.capped_le L z.1 z.2 hL)
  have hsm : Measurable fun z : Cut × S => s.capped L z.1 z.2 + s.meeting z.1 z.2 :=
    (hs.capped L).add hs.meeting
  refine ⟨∫ z in B ×ˢ univ, Function.uncurry s.price z ∂ν.prod P,
    ⟨hs.capped L, hs.meeting, ?_, ?_, ?_, hxy, ?_⟩, ⟨?_, ?_, ?_⟩, hbad, ?_⟩
  · refine Integrable.of_bound (hs.capped L).aestronglyMeasurable (4*L^2)
      (Eventually.of_forall fun z => ?_)
    change ‖s.capped L z.1 z.2‖ ≤ _
    rw [Real.norm_of_nonneg (hs.capped_nonneg L z.1 z.2 hL)]
    exact hs.capped_cap L z.1 z.2 hL
  · refine Integrable.of_bound hs.meeting.aestronglyMeasurable 2
      (Eventually.of_forall fun z => ?_)
    change ‖s.meeting z.1 z.2‖ ≤ _
    rw [Real.norm_of_nonneg (hs.meeting_nonneg z.1 z.2)]
    exact (hcap z.1 z.2).1
  · exact Eventually.of_forall fun z =>
      ⟨hs.capped_nonneg L z.1 z.2 hL, hs.meeting_nonneg z.1 z.2, (hcap z.1 z.2).2⟩
  · rw [bx, ← integral_sub ix.integrableOn ic.integrableOn]
    exact (cut_integral (P := P) (ν := ν)
      (f := fun z => Function.uncurry s.price z - Function.uncurry (s.capped L) z)
      (hs.price.sub (hs.capped L)) (fun z => sub_nonneg.mpr (hs.capped_le L z.1 z.2 hL)) hB
      (by linarith) ((lintegral_mono fun ω => setLIntegral_le_lintegral _ _).trans hcut)).2
  · rw [ex]
    exact setIntegral_le_integral ix (Eventually.of_forall fun z => hs.price_nonneg z.1 z.2)
  · rw [ey, hby]
    exact setIntegral_le_integral iy (Eventually.of_forall fun z => hs.meeting_nonneg z.1 z.2)
  · have hc : (B ×ˢ (univ : Set S))ᶜ = Bᶜ ×ˢ univ := by ext z; simp
    have e1 := integral_add_compl hBu ix
    have e2 := integral_add_compl hBu iy
    rw [hc] at e1 e2
    rw [ex, ey, hby, ← e1, ← e2, add_sub_cancel_left, add_sub_cancel_left,
      ← integral_add ix.integrableOn iy.integrableOn]
    exact (cut_integral (P := P) (ν := ν) hs.weight_meas
      (fun z => hs.weight_nonneg z.1 z.2) hB.compl (by linarith) hout).2.2
  · change ν.real B * ∫ z in bad, (s.capped L z.1 z.2 + s.meeting z.1 z.2) ∂Q ≤ D
    have := normal_integral (P := P) h0 ht
      (fun z : Cut × S => s.capped L z.1 z.2 + s.meeting z.1 z.2) bad hbad
    refine this.trans_le ?_
    have hnn : ∀ z : Cut × S, 0 ≤ s.capped L z.1 z.2 + s.meeting z.1 z.2 := fun z =>
      add_nonneg (hs.capped_nonneg L z.1 z.2 hL) (hs.meeting_nonneg z.1 z.2)
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hsm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hD hdis

/-- The experiment of the statement is the copy of the sample in sticky units. -/
lemma sticky_copy (X : Diagram S) (ζ : ℝ) (good : Set S) (bad : Set (Cut × S)) (n : ℕ)
    (l : Ordered.Offers) : stickyExperiment X ζ good bad n l =
      copyOf (scaled X ((stickyFamily X (stickyHor X ζ) good).sample n l)) X.law
        (cuts X.α (stickyHor X ζ n)) (Real.log (2+n) ^ 4) bad := by
  unfold stickyExperiment copyOf priceTotal meetTotal scaled
  simp only [integral_const_mul]
  rfl

end TetrominoDeposition.Mix.Determinant
