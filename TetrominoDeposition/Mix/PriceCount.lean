/-
Le Chen. Proof of the direct count of prices near a tie, E:mix-7, with
the mass √α for each price. Book, Chapter 19, proof of L:mix-space.
-/
module

public import TetrominoDeposition.Mix.PriceTarget
public import TetrominoDeposition.Mix.MedianModel
public import TetrominoDeposition.Cell.PriceCountClosure

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Ages Graphical Cell

universe v

section Numbers

/-- At most (2h + d)/d prices of the mesh d lie within h of x, each of mass d. -/
lemma mesh_sum {d h : ℝ} (hd : 0 < d) (hh : 0 ≤ h) (x : ℝ) (p : ℕ) (G : ℤ → ℝ≥0∞) (K : ℝ≥0∞)
    (support : ∀ a, G a ≠ 0 → |d * a - x| ≤ h) (cap : ∀ a, G a ≤ K) :
    ∑' a : ℤ, ENNReal.ofReal (d * (1 + |d * a|) ^ p) * G a ≤
      ENNReal.ofReal ((2*h + d) * (1+h)^p) * (ENNReal.ofReal ((1+|x|)^p) * K) := by
  let J := Finset.Icc ⌈(x-h)/d⌉ ⌊(x+h)/d⌋
  have hJ : ∀ a : ℤ, |d * a - x| ≤ h → a ∈ J := by
    intro a ha
    obtain ⟨h1,h2⟩ := abs_le.mp ha
    refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_,Int.le_floor.mpr ?_⟩
    · rw [div_le_iff₀ hd]; linarith
    · rw [le_div_iff₀ hd]; linarith
  have hcard : (J.card:ℝ) * d ≤ 2*h + d := by
    have h1 := Int.floor_le ((x+h)/d)
    have h2 := Int.le_ceil ((x-h)/d)
    have h3 : ((⌊(x+h)/d⌋ + 1 - ⌈(x-h)/d⌉ : ℤ):ℝ) * d ≤ 2*h + d := by
      push_cast
      have h4 : ((⌊(x+h)/d⌋:ℝ) + 1 - ⌈(x-h)/d⌉) ≤ (x+h)/d + 1 - (x-h)/d := by linarith
      refine (mul_le_mul_of_nonneg_right h4 hd.le).trans_eq ?_
      field_simp
      ring
    rw [Int.card_Icc]
    rcases le_total 0 (⌊(x+h)/d⌋ + 1 - ⌈(x-h)/d⌉) with h5 | h5
    · rwa [← Int.cast_natCast, Int.toNat_of_nonneg h5]
    · rw [Int.toNat_of_nonpos h5, Nat.cast_zero, zero_mul]; linarith
  rw [tsum_eq_sum (s := J) (fun a ha => by
    rw [show G a = 0 by by_contra hn; exact ha (hJ a (support a hn)), mul_zero])]
  have term : ∀ a ∈ J, ENNReal.ofReal (d * (1 + |d * a|) ^ p) * G a ≤
      ENNReal.ofReal (d * ((1+h)^p * (1+|x|)^p)) * K := by
    intro a _
    by_cases hg : G a = 0
    · simp [hg]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hd.le)) (cap a)
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ p
    have h1 := abs_sub_abs_le_abs_sub (d*a) x
    nlinarith [support a hg, abs_nonneg x]
  refine (Finset.sum_le_sum term).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
  calc ENNReal.ofReal J.card * (ENNReal.ofReal (d * ((1+h)^p * (1+|x|)^p)) * K)
      = ENNReal.ofReal (J.card * (d * ((1+h)^p * (1+|x|)^p))) * K := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
    _ ≤ ENNReal.ofReal ((2*h + d) * (1+h)^p * (1+|x|)^p) * K := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        rw [← mul_assoc, mul_assoc (2*h+d)]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- E(1+|Y|)^p ≤ (E(1+|Y|)^(p+2))^(p/(p+2)). -/
lemma moment_below {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : ∀ k : ℕ, Integrable (fun ω => (1 + |Y ω|)^k) P) (p : ℕ) :
    ∫ ω, (1 + |Y ω|)^p ∂P ≤ (∫ ω, (1 + |Y ω|)^(p+2) ∂P) ^ ((p:ℝ)/(p+2)) := by
  have hq : (0:ℝ) < (p:ℝ)+2 := by positivity
  have h0 : 0 ≤ (p:ℝ)/(p+2) := by positivity
  have h1 : (p:ℝ)/(p+2) ≤ 1 := (div_le_one hq).mpr (by linarith)
  have he : ∀ ω, ((1 + |Y ω|)^(p+2)) ^ ((p:ℝ)/(p+2)) = (1 + |Y ω|)^p := by
    intro ω
    rw [← Real.rpow_natCast _ (p+2), ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ p]
    congr 1
    push_cast
    field_simp
  have hj := (Real.concaveOn_rpow h0 h1).le_map_integral (μ := P)
    (f := fun ω => (1 + |Y ω|)^(p+2))
    (Real.continuous_rpow_const h0).continuousOn isClosed_Ici
    (.of_forall fun ω => by simp only [mem_Ici]; positivity) (hY (p+2))
    ((hY p).congr (.of_forall fun ω => (he ω).symm))
  simp only [he] at hj
  exact hj

end Numbers

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

lemma gap_diff (T : ℝ) (m : ℕ) (ω : S) :
    priceGap X T m ω = X.d * FlatIncrements.diff X.N X.B (X.physical T) m ω := by
  have hw : X.slab 0 T = initialWindow (X.physical T) := by
    apply Subtype.ext
    simp [Diagram.slab, moveWindow, initialWindow, Diagram.physical]
  simp only [priceGap, Diagram.score, hw, zero_div, FlatIncrements.diff, FlatIncrements.field,
    scoreFromZero, Function.comp_apply]
  ring

lemma mesh_le_one : X.d ≤ 1 := Real.sqrt_le_one.mpr X.α.2.2

variable {T : ℝ}

lemma age_physical (hT : X.α ≤ T) : 1 ≤ (X.physical T : ℝ) := by
  rw [physical_cast X (X.pos.le.trans hT)]
  exact (one_le_div X.pos).mpr hT

lemma gap_meas (hT : X.α ≤ T) (m : ℕ) : AEMeasurable (priceGap X T m) X.law := by
  rw [show priceGap X T m = fun ω => X.d * FlatIncrements.diff X.N X.B (X.physical T) m ω from
    funext (gap_diff X T m)]
  exact (PriceCounts.diff_meas X.clocks (age_physical X hT) m).const_mul _

lemma gap_int (hT : X.α ≤ T) (m k : ℕ) :
    Integrable (fun ω => (1 + |priceGap X T m ω|)^k) X.law := by
  refine (PriceCounts.power_int X.clocks (age_physical X hT) m k).mono'
    ((continuous_const.add continuous_abs).pow k |>.measurable.comp_aemeasurable
      (gap_meas X hT m)).aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity), gap_diff, abs_mul, abs_of_pos (unit_pos X)]
  refine pow_le_pow_left₀ (by have := (unit_pos X).le; positivity) ?_ k
  linarith [mul_le_of_le_one_left
    (abs_nonneg (FlatIncrements.diff X.N X.B (X.physical T) m ω)) (mesh_le_one X)]

lemma one_le_moment (hT : X.α ≤ T) (m p : ℕ) : 1 ≤ priceMoment X T m p := by
  refine le_trans ?_ (moment_below (gap_int X hT m) p)
  calc (1:ℝ) = ∫ _ω, (1:ℝ) ∂X.law := by simp
    _ ≤ _ := integral_mono (integrable_const _) (gap_int X hT m p) fun ω =>
      one_le_pow₀ (by linarith [abs_nonneg (priceGap X T m ω)])

lemma gap_lint (hT : X.α ≤ T) (m p : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((1 + |priceGap X T m ω|)^p) ∂X.law ≤
      ENNReal.ofReal (priceMoment X T m p) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (gap_int X hT m p) (.of_forall fun ω => by positivity)]
  exact ENNReal.ofReal_le_ofReal (moment_below (gap_int X hT m) p)

lemma touch_window {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ ω ∂X.law, ∀ r : ℝ, r ≤ T → ∀ (a : ℤ) (h : ℝ),
      ω ∈ touches X T r m a h → |X.d * a - priceGap X T m ω| ≤ h := by
  have hd := unit_pos X
  filter_upwards [PriceCounts.contact_window (t := X.physical T) X.clocks hm] with ω hω r hr a h ha
  have h1 := hω (X.physical r) (Real.toNNReal_le_toNNReal
    (div_le_div_of_nonneg_right hr X.pos.le)) a _ ha
  rw [le_div_iff₀ hd] at h1
  rw [gap_diff, ← mul_sub, abs_mul, abs_of_pos hd, mul_comm]
  exact h1

lemma events_cost (hT : X.α ≤ T) (m p : ℕ) {h : ℝ} (hh : 0 ≤ h) (E : ℤ → Set S)
    (hE : ∀ a, NullMeasurableSet (E a) X.law)
    (hs : ∀ᵐ ω ∂X.law, ∀ a, ω ∈ E a → |X.d * a - priceGap X T m ω| ≤ h) :
    ∑' a, priceWeight X p a * X.law (E a) ≤
      ENNReal.ofReal ((2*h + X.d) * (1+h)^p * priceMoment X T m p) := by
  have hd := unit_pos X
  have hm : ∀ a, AEMeasurable ((E a).indicator (1 : S → ℝ≥0∞)) X.law :=
    fun a => aemeasurable_one.indicator₀ (hE a)
  calc ∑' a, priceWeight X p a * X.law (E a)
      = ∑' a, ∫⁻ ω, priceWeight X p a * (E a).indicator 1 ω ∂X.law := by
        refine tsum_congr fun a => ?_
        rw [lintegral_const_mul'' _ (hm a), lintegral_indicator_one₀ (hE a)]
    _ = ∫⁻ ω, ∑' a, priceWeight X p a * (E a).indicator 1 ω ∂X.law :=
        (lintegral_tsum fun a => (hm a).const_mul _).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((2*h + X.d) * (1+h)^p) *
          ENNReal.ofReal ((1 + |priceGap X T m ω|)^p) ∂X.law := by
        refine lintegral_mono_ae ?_
        filter_upwards [hs] with ω hω
        refine (mesh_sum hd hh (priceGap X T m ω) p (fun a => (E a).indicator 1 ω) 1
          (fun a ha => hω a ?_) fun a => ?_).trans_eq (by rw [mul_one])
        · by_contra hn
          exact ha (indicator_of_notMem hn _)
        · exact indicator_le (fun _ _ => le_rfl) ω
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ENNReal.ofReal_mul (by positivity : 0 ≤ (2*h + X.d) * (1+h)^p)]
        gcongr
        exact gap_lint X hT m p

lemma touch_null {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : r ≤ T) (a : ℤ) (h : ℝ) :
    NullMeasurableSet (touches X T r m a h) X.law :=
  PriceCounts.contact_null X.clocks
    (Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right hr X.pos.le)) hm a _

lemma touch_meas (hT : 0 ≤ T) {m : ℕ} (hm : 1 ≤ m) (a : ℤ) (h : ℝ) :
    AEMeasurable (fun r : ℝ => X.law (touches X T r m a h)) (volume.restrict (Ioc 0 T)) := by
  have hp : (0:ℝ) < X.α := X.pos
  have h1 := PriceCounts.contact_time_meas X.clocks (X.physical T) hm a (h / X.d)
  have hq : QuasiMeasurePreserving (fun r : ℝ => r / X.α)
      (volume.restrict (Ioc 0 T)) (volume.restrict (Ioc (0:ℝ) (X.physical T))) := by
    have h2 : QuasiMeasurePreserving (fun r : ℝ => r / X.α) volume volume := by
      have h3 := Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ))
        (inv_ne_zero hp.ne')
      simpa only [smul_eq_mul, inv_mul_eq_div] using h3
    refine h2.restrict fun r hr => ?_
    rw [physical_cast X hT]
    exact ⟨div_pos hr.1 hp,div_le_div_of_nonneg_right hr.2 hp.le⟩
  exact h1.comp_quasiMeasurePreserving hq

/-- E:mix-7 at every positive fraction. -/
theorem uniform_price_count : UniformPriceCount.{v} := by
  intro S _ X T hT m hm
  have hT0 : 0 ≤ T := X.pos.le.trans hT
  refine ⟨touch_window X hm,fun p => ⟨one_le_moment X hT m p,fun h hh =>
    ⟨events_cost X hT m p hh,?_⟩⟩⟩
  unfold touchTime
  calc _ = ∫⁻ r in Ioc 0 T, ∑' a : ℤ, priceWeight X p a * X.law (touches X T r m a h) := by
        rw [lintegral_tsum fun a => (touch_meas X hT0 hm a h).const_mul _]
        exact tsum_congr fun a => (lintegral_const_mul'' _ (touch_meas X hT0 hm a h)).symm
    _ ≤ ∫⁻ _r in Ioc 0 T,
          ENNReal.ofReal ((2*h + X.d) * (1+h)^p * priceMoment X T m p) := by
        refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
        refine events_cost X hT m p hh _ (fun a => touch_null X hm hr.2 a h) ?_
        filter_upwards [touch_window (T := T) X hm] with ω hω a ha
        exact hω r hr.2 a h ha
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm, ← ENNReal.ofReal_mul hT0]

end TetrominoDeposition.Mix
