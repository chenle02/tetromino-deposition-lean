/-
Le Chen. The contact events are measurable in the sample, and their probabilities are
measurable in the launch time, by right continuity. Used to split the time integral at Chapter
15.
-/
module

public import TetrominoDeposition.Cell.IncrementWinner
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory ProbabilityTheory

open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open IncrementSupply

variable {n : Counts} {s t : Time} {Φ : Board → ℤ → Profile ℝ → Prop}

/-! ### Right continuity in the launch time -/

lemma board_right (hn : good n) (hst : s < t) (b : Marks) (y : ℤ) (a : ℝ) :
    ∀ᶠ r in 𝓝[>] s, lineBoard n b r t y a = lineBoard n b s t y a := by
  have hF := starts_finite (b := b) (y := y) hn hst.le
  filter_upwards [(hF.eventually_all).mpr fun x _ => quiet_right hn.1 b x s,
    Ioo_mem_nhdsGT hst] with r hq hr
  refine board_unique fun h => ⟨a + flow realStep n b s h t y, ?_, lineBoard_value hn hst.le b y a h⟩
  have g := lineBoard_value hn hr.2.le b y a (flow realStep n b s h r)
  rw [← flow_comp reads_real hn b h hr.1.le hr.2.le] at g
  refine evaluates_congr (fun x hx => ?_) g
  have hp : passage n b r t x y ≠ ⊥ := fun e => hx (by
    simp only [lineBoard, e]
    change (⊥ : Value) + _ = ⊥
    exact WithBot.bot_add _)
  have hp' : passage n b s t x y ≠ ⊥ := by
    obtain ⟨q, hq'⟩ := WithBot.ne_bot_iff_exists.mp hp
    have h1 := (cut_max (b := b) (x := x) (y := y) hn hr.1.le hr.2.le).2 ⟨x, rfl⟩
    have h2 := add_le_add (passage_stay (b := b) (y := x) hn hr.1.le) (le_refl (passage n b r t x y))
    intro e
    have h3 := h2.trans h1
    rw [e, zero_add] at h3
    exact hp (le_bot_iff.mp h3)
  have := flow_quiet reads_real hn (b := b) (x := x) s h hr.1.le (hq x hp')
  rw [← this, flow_init reads_real hn.1 b h le_rfl]

lemma rest_right (hn : good n) (b : Marks) (s : Time) (j : ℤ) :
    ∀ᶠ r in 𝓝[>] s, rest n b r j = rest n b s j := by
  filter_upwards [quiet_right hn.1 b j s, self_mem_nhdsWithin] with r hq hr
  rw [← rest_flow hn, ← rest_flow hn]
  exact (flow_quiet reads_real hn (b := b) (x := j) 0 flat (le_of_lt hr) hq).symm

/-- A property of the line's board, cut and reward at time s. -/
def lineEvent (Φ : Board → ℤ → Profile ℝ → Prop) (n : Counts) (B : Bits) (t s : Time) (y a : ℤ) :
    Prop :=
  Φ (joint n (marks B) t s y a) (cut n (marks B) t s y a) (rest n (marks B) s)

lemma event_right (hΦ : Local Φ) (hn : good n) (hst : s < t) (B : Bits) (y a : ℤ) :
    ∀ᶠ r in 𝓝[>] s, (lineEvent Φ n B t r y a ↔ lineEvent Φ n B t s y a) := by
  have hl : ∀ r, left n (marks B) t r = lineBoard n (marks B) r t 0 0 := fun r => by
    funext j; simp [lineBoard, left]
  have hr : ∀ r, right n (marks B) t r y = lineBoard n (marks B) r t y 0 := fun r => by
    funext j; simp [lineBoard, right]
  filter_upwards [board_right hn hst (marks B) 0 0, board_right hn hst (marks B) y 0,
    hΦ.eventually (joint_support hn hst.le (marks B) y a) (cut n (marks B) t s y a)
      (rest_right hn (marks B) s)] with r h1 h2 h3
  have el : left n (marks B) t r = left n (marks B) t s := by rw [hl, hl, h1]
  have er : right n (marks B) t r y = right n (marks B) t s y := by rw [hr, hr, h2]
  have ej : joint n (marks B) t r y a = joint n (marks B) t s y a := by
    funext j; simp only [joint, el, er]
  have ec : cut n (marks B) t r y a = cut n (marks B) t s y a := by
    simp only [cut, isLeft, el, er]
  rw [lineEvent, ej, ec]
  exact h3

/-! ### Measurability -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- The indicator of the event at time s. -/
def eventInd (Φ : Board → ℤ → Profile ℝ → Prop) (N : Ω → Counts) (M : Ω → Bits) (t : Time)
    (y a : ℤ) (s : Time) (ω : Ω) : ℝ≥0∞ :=
  {ω | lineEvent Φ (N ω) (M ω) t s y a}.indicator 1 ω

omit [MeasurableSpace Ω] in
lemma eventInd_congr {r s : Time} {y a : ℤ} {ω : Ω}
    (h : lineEvent Φ (N ω) (M ω) t r y a ↔ lineEvent Φ (N ω) (M ω) t s y a) :
    eventInd Φ N M t y a r ω = eventInd Φ N M t y a s ω := by
  classical
  simp only [eventInd, indicator_apply, mem_ofPred_eq, h]

lemma event_meas (hΦ : Local Φ) (h : MarkedClocks α P N M) (hst : s ≤ t) (y : ℤ) (hy : 1 ≤ y)
    (a : ℤ) : AEMeasurable (eventInd Φ N M t y a s) P := by
  classical
  let F : ℕ → List Launch → List Launch → ℝ≥0∞ := fun q w v =>
    let r := w.foldl (boxSend (-q : ℤ) (2*q+2)) (runPair y 0 a)
    if Φ (score r.original) r.cut ((v.map (restore (-q : ℤ) (2*q+2))).foldr readRow flat) then 1 else 0
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (fun q : ℕ => words_meas h (-q : ℤ) (2*q+2) hst (F q)) ?_
  filter_upwards [search_event h.1] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [race_line hω.1 hst (M ω) y hy a,
    hΦ.eventually (joint_support hω.1 hst (marks (M ω)) y a) (cut (N ω) (marks (M ω)) t s y a)
      (fun j => (rest_line hω.1 (M ω) s j).2)] with q h1 h2
  simp only [F]
  rw [← raw_word _ _ hω.1.1]
  change _ = if Φ (score (boxRace y a q (N ω) (M ω) s t).original)
    (boxRace y a q (N ω) (M ω) s t).cut (boxRest q (N ω) (M ω) s) then 1 else 0
  rw [h1.1, h1.2.1]
  simp only [h2, eventInd, indicator_apply, mem_ofPred_eq, Pi.one_apply, lineEvent]

lemma event_prob (hΦ : Local Φ) (h : MarkedClocks α P N M) (hst : s ≤ t) (y : ℤ) (hy : 1 ≤ y)
    (a : ℤ) : ∫⁻ ω, eventInd Φ N M t y a s ω ∂P = P {ω | lineEvent Φ (N ω) (M ω) t s y a} := by
  have hm := event_meas hΦ h hst y hy a
  have hs : NullMeasurableSet {ω | lineEvent Φ (N ω) (M ω) t s y a} P := by
    have := hm.nullMeasurable (measurableSet_singleton (1:ℝ≥0∞))
    convert this using 1
    ext ω
    by_cases hω : lineEvent Φ (N ω) (M ω) t s y a <;> simp [eventInd, hω]
  exact lintegral_indicator_one₀ hs

/-- Dyadic times just above s. -/
def above (j : ℕ) (s : ℝ) : ℝ := ((⌊s * 2^j⌋ : ℝ) + 1) / 2^j

lemma above_tendsto (s : ℝ) : Tendsto (fun j => above j s) atTop (𝓝[>] s) := by
  have h2 : ∀ j : ℕ, (0:ℝ) < 2^j := fun j => by positivity
  have hlt : ∀ j, s < above j s := fun j => by
    rw [above, lt_div_iff₀ (h2 j)]; exact Int.lt_floor_add_one _
  have hle : ∀ j, above j s ≤ s + (1/2)^j := fun j => by
    rw [above, div_le_iff₀ (h2 j), add_mul, ← mul_pow]
    have := Int.floor_le (s * 2^j)
    norm_num
    linarith
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hlt⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun j => (hlt j).le) hle
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
    (by norm_num)).const_add s

lemma prob_meas (hΦ : Local Φ) (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (hy : 1 ≤ y)
    (a : ℤ) : AEMeasurable (fun s : ℝ => ∫⁻ ω, eventInd Φ N M t y a s.toNNReal ω ∂P)
      (volume.restrict (Ioc (0:ℝ) (t:ℝ))) := by
  let f := fun s : ℝ => ∫⁻ ω, eventInd Φ N M t y a s.toNNReal ω ∂P
  have hm : ∀ j, Measurable fun s => f (above j s) := fun j => by
    have h1 : Measurable fun s : ℝ => ⌊s * 2^j⌋ :=
      Int.measurable_floor.comp (show Measurable fun s : ℝ => s * 2^j by fun_prop)
    exact (measurable_of_countable fun z : ℤ => f (((z:ℝ)+1)/2^j)).comp h1
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun j => (hm j).aemeasurable) ?_
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hst : s.toNNReal < t := (Real.toNNReal_lt_iff_lt_coe hs.1.le).mpr hs.2
  have hu : Tendsto (fun j => (above j s).toNNReal) atTop (𝓝[>] s.toNNReal) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto s).comp
      ((above_tendsto s).mono_right nhdsWithin_le_nhds), ?_⟩
    filter_upwards [(above_tendsto s).eventually self_mem_nhdsWithin] with j hj
    exact (Real.toNNReal_lt_toNNReal_iff (hs.1.trans hj)).mpr hj
  have hin : ∀ᶠ j in atTop, (above j s).toNNReal ≤ t :=
    (hu.eventually (Ioo_mem_nhdsGT hst)).mono fun j hj => hj.2.le
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hin
  refine (tendsto_add_atTop_iff_nat J).mp ?_
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => 1)
    (fun j => event_meas hΦ h (hJ (j+J) (Nat.le_add_left _ _)) y hy a)
    (fun j => Eventually.of_forall fun ω => indicator_le_self' (fun _ _ => bot_le) ω)
    (by simp) ?_
  filter_upwards [search_event h.1] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [((tendsto_add_atTop_iff_nat J).mpr hu).eventually
    (event_right hΦ hω.1 hst (M ω) y a)] with j hj
  exact (eventInd_congr hj).symm

/-! ### The expected gain paid by the two kinds of events -/

/-- The time integral of the gain, split at the dyadic levels of Y. -/
theorem gain_paid (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (hy : 1 ≤ y) (a : ℤ) :
    ∫⁻ s in Ioc (0:ℝ) (t:ℝ), ∫⁻ ω, lineGain (N ω) (M ω) t s.toNNReal y a ∂P ≤
      6 * (∫⁻ s in Ioc (0:ℝ) (t:ℝ), P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal y a 4}) +
      ∑' m : ℕ, 12 * 2^m * ∫⁻ s in Ioc (0:ℝ) (t:ℝ),
        P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal y a (8*2^m) ∧
          ∃ i : ℤ, total (N ω) (marks (M ω)) t s.toNNReal y a i =
              ((best (N ω) (marks (M ω)) t y a : ℝ) : Value) ∧
            2^m < 1 + bonds (N ω) (marks (M ω)) t s.toNNReal y a i} := by
  let A := fun s : ℝ => ∫⁻ ω, eventInd (fun Z k h => Near Z k h 4) N M t y a s.toNNReal ω ∂P
  let R := fun (m : ℕ) (s : ℝ) =>
    ∫⁻ ω, eventInd (fun Z k h => Rough Z k h (2^m)) N M t y a s.toNNReal ω ∂P
  have hc : ∀ m : ℕ, (12 * 2^m : ℝ≥0∞) ≠ ∞ := fun m =>
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have hs : ∀ s ∈ Ioc (0:ℝ) (t:ℝ), s.toNNReal ≤ t := fun s hs =>
    Real.toNNReal_le_iff_le_coe.mpr hs.2
  have h1 : ∀ s ∈ Ioc (0:ℝ) (t:ℝ), ∫⁻ ω, lineGain (N ω) (M ω) t s.toNNReal y a ∂P ≤
      6 * A s + ∑' m : ℕ, 12 * 2^m * R m s := by
    intro s h0
    have mA := event_meas (near_local 4) h (hs s h0) y hy a
    have mR := fun m : ℕ => event_meas (rough_local (2^m)) h (hs s h0) y hy a
    calc _ ≤ ∫⁻ ω, (6 * eventInd (fun Z k h => Near Z k h 4) N M t y a s.toNNReal ω +
          ∑' m : ℕ, 12 * 2^m *
            eventInd (fun Z k h => Rough Z k h (2^m)) N M t y a s.toNNReal ω) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [search_event h.1] with ω hω
          exact boundary_paid fun h' => ⟨_, joint_value hω.1 (hs s h0) (marks (M ω)) y a h'⟩
      _ = _ := by
          rw [lintegral_add_left' (mA.const_mul 6), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_tsum fun m => (mR m).const_mul _]
          congr 1
          exact tsum_congr fun m => lintegral_const_mul' _ _ (hc m)
  have mA := prob_meas (near_local 4) h t y hy a
  have mR := fun m : ℕ => prob_meas (rough_local (2^m)) h t y hy a
  refine (setLIntegral_mono' measurableSet_Ioc h1).trans ?_
  rw [lintegral_add_left' (mA.const_mul 6), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    lintegral_tsum fun m => (mR m).const_mul _]
  refine add_le_add (mul_le_mul_right (le_of_eq ?_) _) (tsum_le_tsum fun m => ?_)
  · refine setLIntegral_congr_fun measurableSet_Ioc fun s h0 => ?_
    refine (event_prob (near_local 4) h (hs s h0) y hy a).trans (measure_congr ?_)
    filter_upwards [search_event h.1] with ω hω
    exact near_contact hω.1 (hs s h0) _ _ _ _
  · rw [lintegral_const_mul' _ _ (hc m)]
    refine mul_le_mul_right (le_of_eq ?_) _
    refine setLIntegral_congr_fun measurableSet_Ioc fun s h0 => ?_
    refine (event_prob (rough_local (2^m)) h (hs s h0) y hy a).trans (measure_congr ?_)
    filter_upwards [search_event h.1] with ω hω
    exact rough_contact hω.1 (hs s h0) _ _ _ _

end Competition

end TetrominoDeposition.Cell
