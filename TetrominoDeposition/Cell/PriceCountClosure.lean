/-
Le Chen. Proof of the direct count of prices near a contact. Book, Chapter 15. The price
window and its weighted sum are those of the paired count.
-/
module

public import TetrominoDeposition.Cell.PriceCountTarget
public import TetrominoDeposition.Cell.PairedContactsEndPrices
public import TetrominoDeposition.Cell.FixedMomentsClosure
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply FlatIncrements Competition

universe u

namespace PriceCounts

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {s t : Time} {n : ℕ} {h : ℝ}

lemma diff_meas (hc : MarkedClocks α P N M) (ht : 1 ≤ (t:ℝ)) (n : ℕ) :
    AEMeasurable (diff N M t n) P :=
  (fixedMoments α Ω P N M hc t ht 0).1.sub (fixedMoments α Ω P N M hc t ht n).1

lemma power_int (hc : MarkedClocks α P N M) (ht : 1 ≤ (t:ℝ)) (n k : ℕ) :
    Integrable (fun ω => (1 + |diff N M t n ω|)^k) P := by
  have h0 := (fixedMoments α Ω P N M hc t ht 0).2 k
  have h1 := (fixedMoments α Ω P N M hc t ht n).2 k
  refine Integrable.mono' ((((integrable_const (1:ℝ)).add h0).add h1).const_mul (3^k))
    ((continuous_const.add continuous_abs).pow k |>.measurable.comp_aemeasurable
      (diff_meas hc ht n)).aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  change (1 + |field N M t 0 ω - field N M t n ω|)^k ≤
    3^k * (1 + |field N M t 0 ω|^k + |field N M t n ω|^k)
  generalize field N M t 0 ω = a
  generalize field N M t n ω = b
  have hm : 1 + |a-b| ≤ 3 * max 1 (max |a| |b|) := by
    have h2 := abs_sub a b
    linarith [le_max_left (1:ℝ) (max |a| |b|), le_max_right (1:ℝ) (max |a| |b|),
      le_max_left |a| |b|, le_max_right |a| |b|]
  refine (pow_le_pow_left₀ (by positivity) hm k).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have ha : 0 ≤ |a|^k := by positivity
  have hb : 0 ≤ |b|^k := by positivity
  rcases max_choice (1:ℝ) (max |a| |b|) with e | e
  · rw [e, one_pow]; linarith
  · rw [e]
    rcases max_choice |a| |b| with e' | e' <;> rw [e'] <;> linarith

/-- E(1+|X|)^p ≤ T_p, by concavity of x ↦ x^(p/(p+2)). -/
lemma power_scale (hc : MarkedClocks α P N M) (ht : 1 ≤ (t:ℝ)) (n p : ℕ) :
    ∫ ω, (1 + |diff N M t n ω|)^p ∂P ≤ scale P N M t n p := by
  have hq : (0:ℝ) < (p:ℝ)+2 := by positivity
  have h0 : 0 ≤ (p:ℝ)/(p+2) := by positivity
  have h1 : (p:ℝ)/(p+2) ≤ 1 := (div_le_one hq).mpr (by linarith)
  have he : ∀ ω, ((1 + |diff N M t n ω|)^(p+2)) ^ ((p:ℝ)/(p+2)) = (1 + |diff N M t n ω|)^p := by
    intro ω
    rw [← Real.rpow_natCast _ (p+2), ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ p]
    congr 1
    push_cast
    field_simp
  have hj := (Real.concaveOn_rpow h0 h1).le_map_integral (μ := P)
    (f := fun ω => (1 + |diff N M t n ω|)^(p+2))
    (Real.continuous_rpow_const h0).continuousOn isClosed_Ici
    (.of_forall fun ω => by simp only [mem_Ici]; positivity) (power_int hc ht n (p+2))
    ((power_int hc ht n p).congr (.of_forall fun ω => (he ω).symm))
  simp only [he] at hj
  exact hj

lemma one_le_scale (hc : MarkedClocks α P N M) (ht : 1 ≤ (t:ℝ)) (n p : ℕ) :
    1 ≤ scale P N M t n p := by
  refine le_trans ?_ (power_scale hc ht n p)
  calc (1:ℝ) = ∫ _ω, (1:ℝ) ∂P := by simp
    _ ≤ _ := integral_mono (integrable_const _) (power_int hc ht n p) fun ω =>
      one_le_pow₀ (by linarith [abs_nonneg (diff N M t n ω)])

lemma power_lint (hc : MarkedClocks α P N M) (ht : 1 ≤ (t:ℝ)) (n p : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((1 + |diff N M t n ω|)^p) ∂P ≤ ENNReal.ofReal (scale P N M t n p) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (power_int hc ht n p)
    (.of_forall fun ω => by positivity)]
  exact ENNReal.ofReal_le_ofReal (power_scale hc ht n p)

/-- The weighted cost of any events in the price window. -/
lemma events_price (hc : MarkedClocks α P N M) (ht : 1 ≤ (t:ℝ)) (n p : ℕ) (hh : 1 ≤ h)
    (E : ℤ → Set Ω) (hE : ∀ a, NullMeasurableSet (E a) P)
    (hs : ∀ᵐ ω ∂P, ∀ a, ω ∈ E a → |(a:ℝ) - diff N M t n ω| ≤ h) :
    ∑' a, weight p a * P (E a) ≤ ENNReal.ofReal (3*h * (1+h)^p * scale P N M t n p) := by
  have hm : ∀ a, AEMeasurable ((E a).indicator (1 : Ω → ℝ≥0∞)) P :=
    fun a => aemeasurable_one.indicator₀ (hE a)
  calc ∑' a, weight p a * P (E a)
      = ∑' a, ∫⁻ ω, weight p a * (E a).indicator 1 ω ∂P := by
        refine tsum_congr fun a => ?_
        rw [lintegral_const_mul'' _ (hm a), lintegral_indicator_one₀ (hE a)]
    _ = ∫⁻ ω, ∑' a, weight p a * (E a).indicator 1 ω ∂P :=
        (lintegral_tsum fun a => (hm a).const_mul _).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (3*h * (1+h)^p) * ENNReal.ofReal ((1 + |diff N M t n ω|)^p) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hs] with ω hω
        refine (PairedEnd.price_sum (diff N M t n ω) hh p (fun a => (E a).indicator 1 ω) 1
          (fun a ha => hω a ?_) fun a => ?_).trans_eq (by rw [mul_one])
        · by_contra hn
          exact ha (indicator_of_notMem hn _)
        · exact indicator_le (fun _ _ => le_rfl) ω
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ENNReal.ofReal_mul (by positivity : 0 ≤ 3*h * (1+h)^p)]
        gcongr
        exact power_lint hc ht n p

/-- The contact event is the reading of the search, up to a null set. -/
lemma contact_ae (hc : MarkedClocks α P N M) (hst : s ≤ t) (y a : ℤ) (h : ℝ) :
    ∀ᵐ ω ∂P, eventInd (fun Z k f => Near Z k f h) N M t y a s ω =
      {ω | Contact (N ω) (marks (M ω)) t s y a h}.indicator 1 ω := by
  filter_upwards [search_event hc.1] with ω hω
  classical
  simp only [eventInd, indicator_apply, mem_ofPred_eq]
  exact if_congr (near_contact hω.1 hst (marks (M ω)) y a h) rfl rfl

lemma contact_null (hc : MarkedClocks α P N M) (hst : s ≤ t) (hn : 1 ≤ n) (a : ℤ) (h : ℝ) :
    NullMeasurableSet {ω | Contact (N ω) (marks (M ω)) t s n a h} P := by
  have hm := (event_meas (near_local h) hc hst n (by exact_mod_cast hn) a).congr
    (contact_ae hc hst n a h)
  exact (aemeasurable_indicator_const_iff (1 : ℝ≥0∞)).mp hm

lemma contact_time_meas (hc : MarkedClocks α P N M) (t : Time) (hn : 1 ≤ n) (a : ℤ) (h : ℝ) :
    AEMeasurable (fun s : ℝ => P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a h})
      (volume.restrict (Ioc (0:ℝ) (t:ℝ))) := by
  refine (prob_meas (near_local h) hc t n (by exact_mod_cast hn) a).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
  rw [lintegral_congr_ae (contact_ae hc hst n a h),
    lintegral_indicator_one₀ (contact_null hc hst hn a h)]

lemma contact_window (hc : MarkedClocks α P N M) (hn : 1 ≤ n) :
    ∀ᵐ ω ∂P, ∀ s : Time, s ≤ t → ∀ (a : ℤ) (h : ℝ),
      Contact (N ω) (marks (M ω)) t s n a h → |(a:ℝ) - diff N M t n ω| ≤ h := by
  filter_upwards [search_event hc.1] with ω hω s hst a h hC
  exact PairedEnd.price_range hω.1 hst (M ω) (by exact_mod_cast hn) hC

/-- The polynomial bound of J_p at a fixed time. -/
lemma contact_time_le (hc : MarkedClocks α P N M) (ht : 1 ≤ (t:ℝ)) (hn : 1 ≤ n) (p : ℕ)
    (hh : 1 ≤ h) :
    contactTime P N M t n p h ≤ ENNReal.ofReal (t * (3*h * (1+h)^p * scale P N M t n p)) := by
  unfold contactTime
  calc _ = ∫⁻ s in Ioc (0:ℝ) t, ∑' a : ℤ, weight p a *
        P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a h} := by
        rw [lintegral_tsum fun a => (contact_time_meas hc t hn a h).const_mul _]
        exact tsum_congr fun a => (lintegral_const_mul'' _ (contact_time_meas hc t hn a h)).symm
    _ ≤ ∫⁻ _s in Ioc (0:ℝ) t, ENNReal.ofReal (3*h * (1+h)^p * scale P N M t n p) := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
        have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
        refine events_price hc ht n p hh _ (fun a => contact_null hc hst hn a h) ?_
        filter_upwards [contact_window (t := t) hc hn] with ω hω a ha
        exact hω _ hst a h ha
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm,
          ← ENNReal.ofReal_mul t.coe_nonneg]

lemma weight_tail {A : ℝ} (hA : 0 ≤ A) (p m : ℕ) {a : ℤ} (ha : A ≤ |(a:ℝ)|) :
    weight p a ≤ ENNReal.ofReal (1/(1+A)^m) * weight (p+m) a := by
  unfold IncrementSupply.weight
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1+A)^m ≤ (1+|(a:ℝ)|)^m := pow_le_pow_left₀ (by positivity) (by linarith) m
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity), pow_add]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

end PriceCounts

open PriceCounts

theorem priceCount : PriceCount.{u} := by
  intro α Ω _ P _ N M hc t ht n hn
  refine ⟨contact_window hc hn, fun p => ⟨one_le_scale hc ht n p, power_lint hc ht n p,
    fun h hh => ⟨fun E hE hs => events_price hc ht n p hh E hE hs,
      contact_time_le hc ht hn p hh, fun A m hA => ?_⟩⟩⟩
  have hT := zero_le_one.trans (one_le_scale (P := P) hc ht n (p+m))
  calc _ ≤ ∑' a : ℤ, ENNReal.ofReal (1/(1+A)^m) * (weight (p+m) a *
        ∫⁻ s in Ioc (0:ℝ) t, P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a h}) := by
        refine tsum_le_tsum fun a => ?_
        split_ifs with ha
        · rw [← mul_assoc]
          gcongr
          exact weight_tail hA p m ha
        · exact zero_le
    _ = ENNReal.ofReal (1/(1+A)^m) * contactTime P N M t n (p+m) h := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (1/(1+A)^m) *
        ENNReal.ofReal (t * (3*h * (1+h)^(p+m) * scale P N M t n (p+m))) := by
        gcongr
        exact contact_time_le hc ht hn (p+m) hh
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end TetrominoDeposition.Cell
