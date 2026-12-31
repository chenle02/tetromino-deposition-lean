/-
Le Chen. The one-copy inputs on the normalized bulk, with estimates common to all lists.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.TimesLoss

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

variable {Ω : Type*} [MeasurableSpace Ω]

lemma cap_log {b₀ : ℝ} (hb : 0 < b₀) : ∀ᶠ n : ℕ in atTop,
    cap b₀ n ≤ (4 * 2 ^ (b₀*2) + 2) * Real.log n ^ (b₀*2) := by
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1, eventually_ge_atTop 2] with n hl hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : Real.log (2+n) ≤ 2 * Real.log n := by
    rw [show 2 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have h0 : 0 ≤ Real.log (2+n) := Real.log_nonneg (by linarith)
  have h3 : (Real.log (2+n) ^ b₀) ^ 2 ≤ 2 ^ (b₀*2) * Real.log n ^ (b₀*2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0, ← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow h0 h2 (by positivity)
  have h4 : 1 ≤ Real.log n ^ (b₀*2) := Real.one_le_rpow hl (by positivity)
  unfold cap
  nlinarith

namespace Sample

variable {s : Sample Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Cut} [SigmaFinite ν]

/-- Integrability and iterated integrals of the two weights. -/
lemma Regular.integrals (hs : s.Regular) {S : ℝ} (hS : 0 ≤ S)
    (h : ∫⁻ ω, s.mass ν univ ω ∂P ≤ ENNReal.ofReal S) :
    Integrable (Function.uncurry s.price) (ν.prod P) ∧
    Integrable (Function.uncurry s.meeting) (ν.prod P) ∧
    0 ≤ ∫ o, ∫ ω, s.price o ω ∂P ∂ν ∧ 0 ≤ ∫ o, ∫ ω, s.meeting o ω ∂P ∂ν ∧
    (∫ o, ∫ ω, s.price o ω ∂P ∂ν) + (∫ o, ∫ ω, s.meeting o ω ∂P ∂ν) ≤ S := by
  simp only [mass, Measure.restrict_univ] at h
  have hp := cut_integrable (P := P) (ν := ν) hs.price (fun z => hs.price_nonneg z.1 z.2) hS
    (le_trans (lintegral_mono fun ω => lintegral_mono fun o => ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (hs.meeting_nonneg o ω))) h)
  have hm := cut_integrable (P := P) (ν := ν) hs.meeting (fun z => hs.meeting_nonneg z.1 z.2) hS
    (le_trans (lintegral_mono fun ω => lintegral_mono fun o => ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_left (hs.price_nonneg o ω))) h)
  have hw := cut_integrable (P := P) (ν := ν) hs.weight_meas
    (fun z => hs.weight_nonneg z.1 z.2) hS h
  have e1 := integral_prod _ hp.1
  have e2 := integral_prod _ hm.1
  simp only [Function.uncurry] at e1 e2
  refine ⟨hp.1, hm.1, ?_, ?_, ?_⟩
  · rw [← e1]; exact hp.2.1
  · rw [← e2]; exact hm.2.1
  · rw [← e1, ← e2]
    exact (integral_add hp.1 hm.1).symm.trans_le hw.2.2

end Sample

namespace Family

variable {F : Family Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The three interfaces for one list, from the three losses. -/
lemma interfaces {bad : ℕ → Ordered.Offers → Set (Cut × Ω)} {ρ b₀ S D R : ℝ} {n : ℕ}
    {l : Ordered.Offers} (hs : (F.sample n l).Regular)
    (hL : 0 < Real.log (2+n) ^ b₀) (hS : 0 ≤ S) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (h0 : F.ν n (bulk n (F.N n) ρ) ≠ 0) (ht : F.ν n (bulk n (F.N n) ρ) ≠ ⊤)
    (hbad : MeasurableSet (bad n l))
    (hcap : ∀ᵐ ω ∂P, ∀ᵐ o ∂F.ν n, (F.sample n l).meeting o ω ≤ 2 ∧
      (F.sample n l).capped (Real.log (2+n) ^ b₀) o ω + (F.sample n l).meeting o ω ≤ cap b₀ n)
    (hall : ∫⁻ ω, (F.sample n l).mass (F.ν n) univ ω ∂P ≤ ENNReal.ofReal S)
    (hcut : ∫⁻ ω, ∫⁻ o, ENNReal.ofReal ((F.sample n l).price o ω -
      (F.sample n l).capped (Real.log (2+n) ^ b₀) o ω) ∂F.ν n ∂P ≤ ENNReal.ofReal (R/2))
    (hout : ∫⁻ ω, (F.sample n l).mass (F.ν n) (bulk n (F.N n) ρ)ᶜ ω ∂P ≤ ENNReal.ofReal (R/2))
    (hdis : ∫⁻ z in bad n l ∩ bulk n (F.N n) ρ ×ˢ univ,
        ENNReal.ofReal ((F.sample n l).capped (Real.log (2+n) ^ b₀) z.1 z.2 +
          (F.sample n l).meeting z.1 z.2) ∂(F.ν n).prod P ≤ ENNReal.ofReal D) :
    let Q := (F.bulkLaw ρ n).prod P
    let e := F.experiment P b₀ bad n l
    ∃ u : ℝ, Ordered.TimeInput e Q (F.volume ρ n) (cap b₀ n) S R u ∧
      Ordered.OutsideInput e Q (F.volume ρ n) R u ∧
      Ordered.DiscardInput e Q (F.volume ρ n) D := by
  intro Q e
  set s := F.sample n l
  set L := Real.log (2+n) ^ b₀
  set B := bulk n (F.N n) ρ
  have hB : MeasurableSet B := bulk_meas _ _ _
  have hBu : MeasurableSet (B ×ˢ (univ : Set Ω)) := hB.prod MeasurableSet.univ
  haveI : IsProbabilityMeasure (F.bulkLaw ρ n) := normal_prob h0 ht
  haveI : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure ((F.bulkLaw ρ n).prod P))
  obtain ⟨ix, iy, x0, y0, hxy⟩ := hs.integrals (P := P) (ν := F.ν n) hS hall
  have ex : e.fullX = ∫ z, Function.uncurry s.price z ∂(F.ν n).prod P := (integral_prod _ ix).symm
  have ey : e.fullY = ∫ z, Function.uncurry s.meeting z ∂(F.ν n).prod P :=
    (integral_prod _ iy).symm
  have bx : e.bulkX Q (F.volume ρ n) =
      ∫ z in B ×ˢ univ, Function.uncurry (s.capped L) z ∂(F.ν n).prod P :=
    normal_whole h0 ht _
  have hby : e.bulkY Q (F.volume ρ n) =
      ∫ z in B ×ˢ univ, Function.uncurry s.meeting z ∂(F.ν n).prod P :=
    normal_whole h0 ht _
  have ic : Integrable (Function.uncurry (s.capped L)) ((F.ν n).prod P) :=
    ix.mono (hs.capped L).aestronglyMeasurable (Eventually.of_forall fun z => by
      change ‖s.capped L z.1 z.2‖ ≤ ‖s.price z.1 z.2‖
      rw [Real.norm_of_nonneg (hs.capped_nonneg L z.1 z.2 hL),
        Real.norm_of_nonneg (hs.price_nonneg z.1 z.2)]
      exact hs.capped_le L z.1 z.2 hL)
  have hsm : Measurable fun z : Cut × Ω => s.capped L z.1 z.2 + s.meeting z.1 z.2 :=
    (hs.capped L).add hs.meeting
  have hrange : ∀ᵐ z ∂Q, s.meeting z.1 z.2 ≤ 2 ∧
      s.capped L z.1 z.2 + s.meeting z.1 z.2 ≤ cap b₀ n :=
    normal_ae h0 ht (p := fun z => s.meeting z.1 z.2 ≤ 2 ∧
      s.capped L z.1 z.2 + s.meeting z.1 z.2 ≤ cap b₀ n)
      ((measurableSet_le hs.meeting measurable_const).inter
        (measurableSet_le hsm measurable_const)) hcap
  refine ⟨∫ z in B ×ˢ univ, Function.uncurry s.price z ∂(F.ν n).prod P,
    ⟨hs.capped L, hs.meeting, ?_, ?_, ?_, hxy, ?_⟩, ⟨?_, ?_, ?_⟩, hbad, ?_⟩
  · refine Integrable.of_bound (hs.capped L).aestronglyMeasurable (4*L^2)
      (Eventually.of_forall fun z => ?_)
    change ‖s.capped L z.1 z.2‖ ≤ _
    rw [Real.norm_of_nonneg (hs.capped_nonneg L z.1 z.2 hL)]
    exact hs.capped_cap L z.1 z.2 hL
  · refine Integrable.of_bound hs.meeting.aestronglyMeasurable 2 (hrange.mono fun z hz => ?_)
    change ‖s.meeting z.1 z.2‖ ≤ _
    rw [Real.norm_of_nonneg (hs.meeting_nonneg z.1 z.2)]
    exact hz.1
  · exact hrange.mono fun z hz =>
      ⟨hs.capped_nonneg L z.1 z.2 hL, hs.meeting_nonneg z.1 z.2, hz.2⟩
  · rw [bx, ← integral_sub ix.integrableOn ic.integrableOn]
    exact (cut_integral (P := P) (ν := F.ν n)
      (f := fun z => Function.uncurry s.price z - Function.uncurry (s.capped L) z)
      (hs.price.sub (hs.capped L)) (fun z => sub_nonneg.mpr (hs.capped_le L z.1 z.2 hL)) hB
      (by linarith) ((lintegral_mono fun ω => setLIntegral_le_lintegral _ _).trans hcut)).2
  · rw [ex]
    exact setIntegral_le_integral ix (Eventually.of_forall fun z => hs.price_nonneg z.1 z.2)
  · rw [ey, hby]
    exact setIntegral_le_integral iy (Eventually.of_forall fun z => hs.meeting_nonneg z.1 z.2)
  · have hc : (B ×ˢ (univ : Set Ω))ᶜ = Bᶜ ×ˢ univ := by ext z; simp
    have e1 := integral_add_compl hBu ix
    have e2 := integral_add_compl hBu iy
    rw [hc] at e1 e2
    rw [ex, ey, hby, ← e1, ← e2, add_sub_cancel_left, add_sub_cancel_left,
      ← integral_add ix.integrableOn iy.integrableOn]
    exact (cut_integral (P := P) (ν := F.ν n) hs.weight_meas
      (fun z => hs.weight_nonneg z.1 z.2) hB.compl (by linarith) hout).2.2
  · change F.volume ρ n * ∫ z in bad n l, (s.capped L z.1 z.2 + s.meeting z.1 z.2) ∂Q ≤ D
    have := normal_integral (P := P) h0 ht
      (fun z : Cut × Ω => s.capped L z.1 z.2 + s.meeting z.1 z.2) (bad n l) hbad
    refine this.trans_le ?_
    have hnn : ∀ z : Cut × Ω, 0 ≤ s.capped L z.1 z.2 + s.meeting z.1 z.2 := fun z =>
      add_nonneg (hs.capped_nonneg L z.1 z.2 hL) (hs.meeting_nonneg z.1 z.2)
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
      hsm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hD hdis

end Family

end TetrominoDeposition.Exchange
