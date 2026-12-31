/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ Cumulative, Power,
Observed, Sections.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.IntegerDefs
public import TetrominoDeposition.Sh.UprightContacts.Core.Maxima
public import TetrominoDeposition.Sh.UprightContacts.Core.Reader
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

namespace Cumulative

lemma tail_measurable (μ : Measure ℝ) : Measurable (fun r : ℝ => μ (Ioi r)) :=
  Antitone.measurable fun _ _ h => measure_mono (Ioi_subset_Ioi h)

/-- Split the second time according to which of the two times is earlier.
The time carrying f is the larger one on the second triangle. -/
lemma triangles (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ]
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    μ univ * (∫⁻ x, f x ∂μ) =
      (∫⁻ x, μ (Ioi x) * f x ∂μ) + ∫⁻ y, ∫⁻ x in Ioi y, f x ∂μ ∂μ := by
  have split (x : ℝ) : μ univ = μ (Ioi x) + μ (Iio x) := by
    rw [measure_congr (Iio_ae_eq_Iic (μ := μ) (a := x)), ← compl_Ioi]
    exact (measure_add_measure_compl measurableSet_Ioi).symm
  have swap : (∫⁻ x, μ (Iio x) * f x ∂μ) = ∫⁻ y, ∫⁻ x in Ioi y, f x ∂μ ∂μ := by
    let g := fun x y : ℝ => (Iio x).indicator (fun _ => f x) y
    have hmeas : Measurable (Function.uncurry g) := by
      exact (hf.comp measurable_fst).indicator
        (measurableSet_lt (measurable_snd (α := ℝ) (β := ℝ)) measurable_fst)
    have first (x : ℝ) : (∫⁻ y, g x y ∂μ) = μ (Iio x) * f x := by
      rw [mul_comm]
      exact lintegral_indicator_const measurableSet_Iio _
    have second (y : ℝ) : (∫⁻ x, g x y ∂μ) = ∫⁻ x in Ioi y, f x ∂μ := by
      rw [← lintegral_indicator measurableSet_Ioi]
      rfl
    have eq := lintegral_lintegral_swap (μ := μ) (ν := μ) (f := g) hmeas.aemeasurable
    simpa only [first, second] using eq
  rw [← swap, ← lintegral_add_left (f := fun x => μ (Ioi x) * f x) ((tail_measurable μ).mul hf), ← lintegral_const_mul _ hf]
  apply lintegral_congr
  intro x
  rw [split x, add_mul]

/-- The pathwise power identity for an arbitrary cumulative measure on
physical cut times. The strict upper tail excludes the current time. -/
lemma power (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ] (k : ℕ) :
    μ univ ^ (k + 1) = (↑(k + 1) : ℝ≥0∞) * ∫⁻ r, μ (Ioi r) ^ k ∂μ := by
  induction k generalizing μ with
  | zero => simp
  | succ k ih =>
    have hf : Measurable (fun x : ℝ => μ (Ioi x) ^ k) := (tail_measurable μ).pow_const k
    have inner (r : ℝ) : μ (Ioi r) ^ (k + 1) =
        (↑(k + 1) : ℝ≥0∞) * ∫⁻ x in Ioi r, μ (Ioi x) ^ k ∂μ := by
      have H := ih (μ.restrict (Ioi r))
      rw [Measure.restrict_apply_univ] at H
      refine H.trans (congrArg (_ * ·) (setLIntegral_congr_fun measurableSet_Ioi ?_))
      intro x hx
      dsimp only
      rw [Measure.restrict_apply measurableSet_Ioi, inter_eq_self_of_subset_left
        (Ioi_subset_Ioi (le_of_lt hx))]
    have e : (↑(k + 1) : ℝ≥0∞) * (∫⁻ r, ∫⁻ x in Ioi r, μ (Ioi x) ^ k ∂μ ∂μ) =
        ∫⁻ r, μ (Ioi r) ^ (k + 1) ∂μ := by
      rw [← lintegral_const_mul' _ _ (by simp)]
      exact lintegral_congr fun r => (inner r).symm
    rw [pow_succ' _ (k + 1), ih μ, mul_left_comm, triangles μ hf, mul_add, e]
    simp only [← pow_succ', Nat.cast_succ]
    ring

end Cumulative

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

namespace Cumulative

variable {t : Time} {E : ℤ → Set ℝ}

/-- One copy of physical time per price, restricted to the accepted cuts. -/
def mass (t : Time) (E : ℤ → Set ℝ) : Measure ℝ :=
  Measure.sum fun a => (volume.restrict (Ioc (0 : ℝ) (t : ℝ))).restrict (E a)

lemma mass_univ (hm : ∀ a, NullMeasurableSet (E a) (volume.restrict (Ioc 0 (t : ℝ)))) :
    mass t E univ =
      ∑' a, ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), (E a).indicator (fun _ => (1 : ℝ≥0∞)) r := by
  rw [mass, Measure.sum_apply _ MeasurableSet.univ]
  refine tsum_congr fun a => ?_
  rw [lintegral_indicator₀ (hm a), setLIntegral_const, one_mul, Measure.restrict_apply_univ]

lemma mass_tail (hm : ∀ a, NullMeasurableSet (E a) (volume.restrict (Ioc 0 (t : ℝ))))
    {s : ℝ} (hs : 0 ≤ s) :
    mass t E (Ioi s) =
      ∑' a, ∫⁻ r in Ioc s (t : ℝ), (E a).indicator (fun _ => (1 : ℝ≥0∞)) r := by
  rw [mass, Measure.sum_apply _ measurableSet_Ioi]
  refine tsum_congr fun a => ?_
  have he : (volume.restrict (Ioc 0 (t : ℝ))).restrict (Ioi s) =
      volume.restrict (Ioc s (t : ℝ)) := by
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi, max_eq_right hs]
  rw [← he, lintegral_indicator₀ ((hm a).mono Measure.restrict_le_self),
    setLIntegral_const, one_mul, Measure.restrict_apply measurableSet_Ioi,
    Measure.restrict_apply₀ ((hm a).mono Measure.restrict_le_self), inter_comm]

lemma mass_power (hm : ∀ a, NullMeasurableSet (E a) (volume.restrict (Ioc 0 (t : ℝ)))) (k : ℕ) :
    mass t E univ ^ (k + 1) = (↑(k + 1) : ℝ≥0∞) *
      ∑' a, ∫⁻ r in Ioc (0 : ℝ) (t : ℝ),
        (E a).indicator (fun u => mass t E (Ioi u) ^ k) r := by
  let : SFinite (mass t E) := by unfold mass; infer_instance
  let : NullSingletonClass (mass t E) := by
    refine ⟨fun x => ?_⟩
    rw [mass, Measure.sum_apply _ (measurableSet_singleton x)]
    simp
  rw [power]
  congr 1
  rw [mass, lintegral_sum_measure]
  refine tsum_congr fun a => ?_
  rw [lintegral_indicator₀ (hm a)]

end Cumulative

/-- The power of J is the sum of the indicators times the k-th power
of earlier J, multiplied by k+1. Only the given record is used. -/
lemma contactTime_power {n : Counts} {t : Time} {A B : Sources} {h : ℝ}
    (hm : ∀ a, NullMeasurableSet {r : ℝ | Contact n t r.toNNReal A B a h}
      (volume.restrict (Ioc 0 (t : ℝ)))) (k : ℕ) :
    contactTime n t A B h ^ (k + 1) = (↑(k + 1) : ℝ≥0∞) *
      ∑' a, ∫⁻ r in Ioc (0 : ℝ) (t : ℝ),
        {u : ℝ | Contact n t u.toNNReal A B a h}.indicator
          (fun u => earlier n t u.toNNReal A B h ^ k) r := by
  let E := fun a => {u : ℝ | Contact n t u.toNNReal A B a h}
  have hmass : Cumulative.mass t E univ = contactTime n t A B h :=
    Cumulative.mass_univ hm
  rw [← hmass, Cumulative.mass_power hm]
  congr 1
  refine tsum_congr fun a => setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  have he : Cumulative.mass t E (Ioi r) = earlier n t r.toNNReal A B h := by
    unfold earlier atPrice
    rw [Real.coe_toNNReal r hr.1.le]
    exact Cumulative.mass_tail hm hr.1.le
  change (E a).indicator _ r = (E a).indicator _ r
  by_cases ha : r ∈ E a
  · rw [indicator_of_mem ha, indicator_of_mem ha, he]
  · rw [indicator_of_notMem ha, indicator_of_notMem ha]

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

/-- Weight at one observation. The factor with exponent zero is one. -/
def weight (n : Counts) (t : Time) (A B : Sources) (a : ℤ) (h : ℝ) (k : ℕ)
    (s : Time) : ℝ≥0∞ :=
  {v | Contact n t v A B a h}.indicator (fun v => earlier n t v A B h ^ k) s

private lemma atPrice_reader (hp : PathMaxima) (hs : ScoreMaxima) (t : Time)
    (A B : Sources) (a : ℤ) (h : ℝ) :
    ∃ f : Counts × Time → ℝ≥0∞, Measurable f ∧
      ∀ n, good n → ∀ s : Time, f (n,s) = atPrice n t A B a h s t := by
  obtain ⟨E,hE,hr⟩ := contact_reader hp hs t A B a h
  let g := fun (z : Counts × Time) (r : ℝ) =>
    (Ioi (z.2 : ℝ)).indicator (fun u => E.indicator (fun _ => (1 : ℝ≥0∞)) (z.1,u)) r
  have mg : Measurable (Function.uncurry g) := by
    have hm : Measurable (fun z : (Counts × Time) × ℝ => (z.1.1,z.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    exact ((measurable_one.indicator hE).comp hm).indicator
      (measurableSet_lt (measurable_coe_nnreal_real.comp measurable_fst.snd) measurable_snd)
  refine ⟨fun z => ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), g z r,
    mg.lintegral_prod_right, fun n hn s => ?_⟩
  dsimp only [g, atPrice]
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_comm, Ioc_inter_Ioi, max_eq_right (NNReal.coe_nonneg s)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun r hrt => ?_
  have he := hr n hn r ⟨lt_of_le_of_lt (NNReal.coe_nonneg s) hrt.1, hrt.2⟩
  by_cases hc : (n,r) ∈ E
  · rw [indicator_of_mem hc, indicator_of_mem (show r ∈ {y : ℝ | Contact n t y.toNNReal A B a h} from he.mp hc)]
  · rw [indicator_of_notMem hc, indicator_of_notMem (show r ∉ {y : ℝ | Contact n t y.toNNReal A B a h} from mt he.mpr hc)]

lemma earlier_reader (hp : PathMaxima) (hs : ScoreMaxima) (t : Time) (A B : Sources)
    (h : ℝ) :
    ∃ f : Counts × Time → ℝ≥0∞, Measurable f ∧
      ∀ n, good n → ∀ s, f (n,s) = earlier n t s A B h := by
  choose f mf hf using fun a => atPrice_reader hp hs t A B a h
  exact ⟨fun z => ∑' a, f a z, Measurable.tsum mf,
    fun n hn s => tsum_congr fun a => hf a n hn s⟩

/-- One jointly measurable function agrees with the weight on every
good record throughout the physical observation window. -/
lemma jointWeight_reader (hp : PathMaxima) (hs : ScoreMaxima) (t : Time) (A B : Sources)
    (a : ℤ) (h : ℝ) (k : ℕ) :
    ∃ f : Counts × ℝ → ℝ≥0∞, Measurable f ∧ ∀ n, good n → ∀ s ∈ Ioc (0 : ℝ) (t : ℝ),
      f (n,s) = weight n t A B a h k s.toNNReal := by
  obtain ⟨E,mE,hE⟩ := contact_reader hp hs t A B a h
  obtain ⟨g,mg,hg⟩ := earlier_reader hp hs t A B h
  have mu : Measurable (fun p : Counts × ℝ => (p.1,p.2.toNNReal)) :=
    measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)
  refine ⟨E.indicator (fun p => g (p.1,p.2.toNNReal) ^ k),
    ((mg.comp mu).pow_const k).indicator mE, fun n hn s hst => ?_⟩
  have he := hE n hn s hst
  unfold weight
  by_cases hc : (n,s) ∈ E
  · rw [indicator_of_mem hc, indicator_of_mem (show s.toNNReal ∈ {y | Contact n t y A B a h} from he.mp hc), hg n hn]
  · rw [indicator_of_notMem hc, indicator_of_notMem (show s.toNNReal ∉ {y | Contact n t y A B a h} from mt he.mpr hc)]

lemma weight_reader (hp : PathMaxima) (hs : ScoreMaxima) (t : Time) (A B : Sources)
    (a : ℤ) (h : ℝ) (k : ℕ) (s : Time) (hs0 : 0 < s) (hst : s ≤ t) :
    ∃ f : Counts → ℝ≥0∞, Measurable f ∧
      ∀ n, good n → f n = weight n t A B a h k s := by
  obtain ⟨f,mf,hf⟩ := jointWeight_reader hp hs t A B a h k
  refine ⟨fun n => f (n,s), mf.comp (measurable_id.prodMk measurable_const), fun n hn => ?_⟩
  simpa using hf n hn s ⟨hs0,hst⟩

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

variable {n : Counts} {t : Time} {A B : Sources} {h : ℝ} {a : ℤ}

lemma section_null (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (t : Time) (A B : Sources) (a : ℤ) (h : ℝ) :
    NullMeasurableSet {r : ℝ | Contact n t r.toNNReal A B a h}
      (volume.restrict (Ioc 0 (t : ℝ))) := by
  obtain ⟨E,mE,hE⟩ := contact_reader hp hs t A B a h
  have m : Measurable (fun r : ℝ => (n,r)) := measurable_const.prodMk measurable_id
  refine (m mE).nullMeasurableSet.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact (hE n hn r hr)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts}

lemma contact_null (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) (A B : Sources) (h : ℝ) (a : ℤ) :
    NullMeasurableSet {z : Ω × ℝ | Contact (N z.1) t z.2.toNNReal A B a h}
      (P.prod (volume.restrict (Ioc 0 (t : ℝ)))) := by
  obtain ⟨E,mE,hE⟩ := contact_reader hp hs t A B a h
  have m : Measurable (fun z : Ω × ℝ => (N z.1,z.2)) :=
    (hc.1.comp measurable_fst).prodMk measurable_snd
  refine (m mE).nullMeasurableSet.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (depth_and_good hc).2,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with z hn hr
  exact (hE _ hn z.2 hr)

lemma contactTime_ae (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) (A B : Sources) (h : ℝ) :
    AEMeasurable (fun ω => contactTime (N ω) t A B h) P := by
  obtain ⟨f,mf,hf⟩ := earlier_reader hp hs t A B h
  have m : Measurable (fun ω => (N ω,(0 : Time))) := hc.1.prodMk measurable_const
  exact (mf.comp m).aemeasurable.congr ((depth_and_good hc).2.mono fun _ hn => hf _ hn 0)

lemma weight_joint_ae (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) (A B : Sources) (a : ℤ) (h : ℝ) (k : ℕ) :
    AEMeasurable (fun z : Ω × ℝ => weight (N z.1) t A B a h k z.2.toNNReal)
      (P.prod (volume.restrict (Ioc 0 (t : ℝ)))) := by
  obtain ⟨f,mf,hf⟩ := jointWeight_reader hp hs t A B a h k
  have m : Measurable (fun z : Ω × ℝ => (N z.1,z.2)) :=
    (hc.1.comp measurable_fst).prodMk measurable_snd
  refine (mf.comp m).aemeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (depth_and_good hc).2,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with z hn hr
  exact hf _ hn z.2 hr

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
