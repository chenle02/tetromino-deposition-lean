/- Uniform truncation of the lattice search using the stationary penalized mean. -/
module

public import TetrominoDeposition.Goe.StationaryBGrid
public import TetrominoDeposition.Cell.FixedSecondAnnuli

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe

namespace StationaryB
open Graphical Cell

/-- The error budget uses outer measure, including for predicates on clocks. -/
def Often {W : Type} [MeasurableSpace W] (μ : Measure W) (δ : ℝ) (p : W → Prop) : Prop :=
  μ.real {w | ¬ p w} ≤ δ

namespace Often
variable {W U : Type} [MeasurableSpace W] [MeasurableSpace U]
  {μ : Measure W} [IsProbabilityMeasure μ] {ν : Measure U} [IsProbabilityMeasure ν]
  {δ ε : ℝ} {p q : W → Prop}

omit [IsProbabilityMeasure μ] in
lemma of_ae (hp : ∀ᵐ w ∂μ, p w) : Often μ 0 p := by
  rw [ae_iff] at hp
  simp [Often, measureReal_def, hp]

lemma and (hp : Often μ δ p) (hq : Often μ ε q) : Often μ (δ + ε) (fun w => p w ∧ q w) := by
  apply le_trans _ (add_le_add hp hq)
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  exact fun w hw => not_and_or.mp hw

lemma mono (hp : Often μ δ p) (h : ∀ w, p w → q w) : Often μ δ q :=
  le_trans (measureReal_mono (s₂ := {w | ¬ p w}) (fun w hw hh => hw (h w hh))) hp

omit [IsProbabilityMeasure μ] in
lemma enlarge (hp : Often μ δ p) (h : δ ≤ ε) : Often μ ε p := le_trans hp h

omit [IsProbabilityMeasure ν] in
lemma pull {f : U → W} (hp : Often μ δ p) (hf : HasLaw f μ ν) :
    Often ν δ (fun w => p (f w)) := by
  have he := Measure.le_map_apply hf.aemeasurable {w | ¬ p w}
  rw [hf.map_eq] at he
  exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _) he) hp

lemma all (J : Finset ℝ) (f : ℝ → W → Prop)
    (hs : ∀ y ∈ J, Often μ δ (f y)) :
    Often μ (J.card * δ) (fun w => ∀ y ∈ J, f y w) := by
  have h := measureReal_biUnion_finset_le (μ := μ) J (fun y => {w | ¬ f y w})
  refine (le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h).trans ((Finset.sum_le_sum hs).trans ?_)
  · intro w hw
    simp only [mem_ofPred_eq, not_forall] at hw
    obtain ⟨y, hy⟩ := hw
    obtain ⟨h1,h2⟩ := hy
    exact mem_iUnion₂.mpr ⟨y, h1, h2⟩
  · simp

end Often

variable {α : unitInterval} {σ : Gaussian.Law} [IsProbabilityMeasure σ]
  {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
  {N : T → Counts} {A : T → Bits} {c h : ℝ}

/-- A linear penalty around a prescribed lattice site. The site can vary with n. -/
def SlopeBound (n H : ℝ) (j : ℤ) (Y : Profile ℝ) : Prop :=
  ∀ i : ℤ, (Y i - Y j) / n ^ (1/3 : ℝ) ≤ H + |site n j - site n i| / 2

omit [IsProbabilityMeasure σ] in
lemma slope_tight (hs : StationaryRoughness.{0} α c σ) {δ : ℝ} (hd : 0 < δ) :
    ∃ H : ℝ, 0 < H ∧ ∀ n : ℝ, 1 ≤ n → ∀ j : ℤ, Often σ δ (SlopeBound n H j) := by
  obtain ⟨hσ, hpin, hshift, _, _, ⟨K, hK⟩, _⟩ := hs
  obtain ⟨C, hc, bound⟩ := FixedSecond.penalized_mean K
  let H := C / δ
  have hh : 0 < H := by unfold H; positivity
  refine ⟨H, hh, ?_⟩
  intro n hn j
  let a := n ^ (1/3 : ℝ)
  have ha : 1 ≤ a := Real.one_le_rpow hn (by norm_num)
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have ha2 : n ^ (2/3 : ℝ) = a*a := by
    unfold a
    rw [← Real.rpow_add (by linarith : 0 < n)]
    norm_num
  obtain ⟨hb, hi, he⟩ := bound σ hpin hK a 1 ha one_pos le_rfl
  have hz : ∀ᵐ X ∂σ, 0 ≤ FixedSecond.penalized a 1 X := by
    filter_upwards [hb, hpin] with X hX h0
    simpa [FixedSecond.penalized, h0] using le_ciSup hX (0:ℤ)
  have hmark := mul_meas_ge_le_integral_of_nonneg hz hi (H * a)
  have hprob : Often σ δ (fun X => FixedSecond.penalized a 1 X < H * a) := by
    simp only [Often, not_lt]
    apply le_of_mul_le_mul_left _ (mul_pos hh ha0)
    refine (hmark.trans he).trans ?_
    unfold H
    rw [one_pow, div_one]
    exact le_of_eq (by field_simp)
  have h := ((Often.of_ae hb).and hprob).pull (hshift j)
  rw [zero_add] at h
  apply h.mono
  intro Y hy i
  have h1 := (le_ciSup hy.1 (i-j)).trans hy.2.le
  simp only [Ages.repin, shift, sub_add_cancel, zero_add, one_mul, Int.cast_sub] at h1
  change (Y i - Y j) / a ≤ H + |site n j - site n i| / 2
  rw [site, site, ← sub_div, abs_div, abs_of_pos (by rw [ha2]; positivity : 0 < n ^ (2/3:ℝ)),
    abs_sub_comm, ha2]
  apply (div_le_iff₀ ha0).mpr
  have h2 : (H + |(i:ℝ) - j| / (a * a) / 2) * a = H * a + |(i:ℝ) - j| / (2*a) := by
    field_simp
  rw [h2]
  linarith


omit [MeasurableSpace T] in
private lemma localize {n M b H L D R : ℝ} {p : Sample T} {j : ℤ}
    (hn : 0 < n) (hh : 0 < h) (hg : good (N p.1.2)) (hb : 0 < b) (hH : 0 < H)
    (hL : 0 < L) (hd : 1 ≤ D) (hd' : H + 2*L + 1 ≤ D*b) (hbig : D ≤ n ^ (1/3:ℝ))
    (hR : M + D ≤ R) (hj : |site n j| ≤ M)
    (hu : UpperBounds (wholeAxis N A p.1) c n 0 h h M 0 L b)
    (hl : LowerBounds (wholeAxis N A p.1) c n 0 h h M 0 L)
    (hs : SlopeBound n H j p.2) :
    Inside N A n h R p j := by
  have hm := raw_max (A := A) hn hh hg j
  obtain ⟨i, r, hr, he⟩ := hm.1
  refine ⟨i, ?_, r, hr, he⟩
  by_contra! hi
  have hdist : D ≤ |site n j - site n i| := by
    have hv := abs_sub_le (site n i) (site n j) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at hv
    linarith
  have hcost : D * |site n j - site n i| ≤ farCost n (site n j - site n i) :=
    le_min (by rw [sq]; exact mul_le_mul_of_nonneg_right hdist (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hbig (abs_nonneg _))
  have hw := mul_le_mul_of_nonneg_left hcost hb.le
  have hpen : H + 2*L + |site n j - site n i| ≤ b * farCost n (site n j - site n i) := by
    refine le_trans ?_ hw
    have h1 := mul_le_mul_of_nonneg_right hd' (abs_nonneg (site n j - site n i))
    have h2 := mul_le_mul_of_nonneg_left (hd.trans hdist) (show 0 ≤ H + 2*L by linarith)
    nlinarith
  have lower := hl 0 h le_rfl (by simp) (by simp) j (by simpa [site] using hj)
  have upper := hu 0 h le_rfl (by simp) (by simp) i j
    (min_le_of_right_le (by simpa [site] using hj)) r hr
  have h0 := hm.2 ⟨j, _, lower.1.1, rfl⟩
  rw [he] at h0
  have hv := div_le_div_of_nonneg_right h0 (by positivity : 0 ≤ n ^ (1/3:ℝ))
  simp only [add_div] at hv
  have hv' := lower.2
  have hsi := hs i
  rw [rescaledReward, sub_div] at hv'
  rw [sub_div] at upper hsi
  unfold site at hpen hdist hsi
  linarith

lemma tight_starts (lattice : LatticeTarget.{0}) {v : ℝ → ℝ}
    (ha : 0 < (α : ℝ)) (hv : Mix.PhysicalSpeed.{0} α v) (hm : MarkedClocks α μ N A)
    (hs : StationaryRoughness.{0} α c σ) (hh : 0 < h) {n : ℕ → ℝ}
    (hp : ∀ m, 0 < n m) (hn : Tendsto n atTop atTop)
    (J : Finset ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ᶠ m in atTop, Often ((μ.prod μ).prod σ) δ (fun p =>
      good (N p.1.2) ∧ ∀ y ∈ J, |site (n m) (index (n m) y)| ≤ R ∧
        Inside N A (n m) h R p (index (n m) y)) := by
  obtain ⟨M, hM⟩ := (J.finite_toSet.image (fun y => |y| + 1)).bddAbove
  let M' := max 0 M
  have hM' : 0 ≤ M' := le_max_left _ _
  have hsites : ∀ᶠ m in atTop, ∀ y ∈ J, |site (n m) (index (n m) y)| ≤ M' := by
    rw [eventually_all_finset]
    intro y hy
    have hy' : |y|+1 ≤ M := hM (mem_image_of_mem _ hy)
    exact (sites hp hn y).abs.eventually_le_const (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  obtain ⟨b, C, n₀, k, hb, hC, _, _, hl⟩ :=
    lattice α ha v hv T μ N A hm h h M' hh le_rfl hM'
  have ht : Tendsto (fun u : ℝ => C * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  obtain ⟨u, hu, hu'⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (ht.eventually_le_const (show 0 < δ/2 by positivity))).exists
  let L := C * (1 + u)^k
  have hL : 0 < L := by
    unfold L
    have : 0 < u := by linarith
    positivity
  let ε := δ/2 / (J.card + 1 : ℝ)
  obtain ⟨H, hH, hbound⟩ := slope_tight hs (show 0 < ε by unfold ε; positivity)
  let D := max 1 ((H + 2*L + 1) / b)
  have hD : 1 ≤ D := le_max_left _ _
  have hD' : H + 2*L + 1 ≤ D*b := (div_le_iff₀ hb).mp (le_max_right _ _)
  refine ⟨M' + D, fun R hR => ?_⟩
  have hpow := (tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp hn
  filter_upwards [hn.eventually (eventually_ge_atTop n₀), hn.eventually (eventually_ge_atTop 1),
    hsites, hpow.eventually (eventually_ge_atTop D)] with m h0 h1 hsite hbign
  have hclock : Often (μ.prod μ) 0 (fun w => good (N w.2)) :=
    Often.of_ae (Measure.quasiMeasurePreserving_snd.ae ((search_event hm.1).mono fun _ h => h.1))
  have hlat : Often (μ.prod μ) (δ/2) (fun w =>
      UpperBounds (wholeAxis N A w) (v 0) (n m) 0 h h M' 0 L b ∧
      LowerBounds (wholeAxis N A w) (v 0) (n m) 0 h h M' 0 L) :=
    (hl (n m) h0 0 0 u hu).trans hu'
  have hslope := Often.all J (fun y => SlopeBound (n m) H (index (n m) y))
    (fun y _ => hbound _ h1 _)
  have hfst : HasLaw Prod.fst (μ.prod μ) ((μ.prod μ).prod σ) :=
    ⟨measurable_fst.aemeasurable, by simp⟩
  have hsnd : HasLaw Prod.snd σ ((μ.prod μ).prod σ) :=
    ⟨measurable_snd.aemeasurable, by simp⟩
  refine ((((hclock.and hlat).pull hfst).and (hslope.pull hsnd)).mono ?_).enlarge ?_
  · rintro p ⟨⟨hg, hu, hl⟩, hs⟩
    refine ⟨hg, fun y hy => ⟨(hsite y hy).trans (by linarith), ?_⟩⟩
    exact localize (hp m) hh hg hb hH hL hD hD' hbign hR (hsite y hy) hu hl (hs y hy)
  · have hε : 0 ≤ ε := by unfold ε; positivity
    have hmul : ((J.card : ℝ)+1) * ε = δ/2 := mul_div_cancel₀ _ (by positivity)
    linarith

end StationaryB
end TetrominoDeposition.Goe
