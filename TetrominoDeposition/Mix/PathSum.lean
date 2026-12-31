/-
Le Chen. Proof of `PathSum` (L:mix-a3, E:mix-4). On fixed clocks the noise along one word has
the exponential moments of one site over the whole interval, a word of k steps is a path with
the Poisson probability of k, and there are 3^k words. No constant sees the fraction.
-/
module

public import TetrominoDeposition.Mix.PathSumRead
public import TetrominoDeposition.Mix.PathSumNoise

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {v r u z U : ℝ} {n : Counts} {w : Noise}
  {a s t : Time} {x y : ℤ} {l : List ℤ} {e : Bool} {q : ℝ}

/-- At an age without a ring and without a jump the output may be read just before. -/
lemma route_open (hq : ∀ i, ¬ ring n i t) (hl : ∀ i, leftLim (w i) t = w i t) :
    NoiseRoute r n w a true t y l x q ↔ NoiseRoute r n w a false t y l x q := by
  have ht (f : Time → ℝ) (h : leftLim f t = f t) : topValue true f t = topValue false f t := by
    simp [topValue, h]
  have hw {i : ℤ} {b : Time} (hb : b ∈ Ioc a t) (hr : ring n i b) : b ∈ Ioo a t :=
    ⟨hb.1,lt_of_le_of_ne hb.2 fun he => hq i (he ▸ hr)⟩
  constructor
  · intro h
    cases h with
    | stop no =>
      rw [ht _ (hl _)]
      exact .stop fun b hb hr => no b (by
        rw [window_true]; rw [window_false] at hb; exact Ioo_subset_Ioc_self hb) hr
    | step hu hr hm hc tail =>
      rw [ht _ (hl _)]
      rw [window_true] at hu
      refine .step (by rw [window_false]; exact hw hu hr) hr (fun b hb hr' => hm b ?_ hr') hc tail
      rw [window_true]; rw [window_false] at hb; exact Ioo_subset_Ioc_self hb
  · intro h
    cases h with
    | stop no =>
      rw [← ht _ (hl _)]
      exact .stop fun b hb hr => no b (by
        rw [window_false]; rw [window_true] at hb; exact hw hb hr) hr
    | step hu hr hm hc tail =>
      rw [← ht _ (hl _)]
      rw [window_false] at hu
      refine .step (by rw [window_true]; exact Ioo_subset_Ioc_self hu) hr
        (fun b hb hr' => hm b ?_ hr') hc tail
      rw [window_false]; rw [window_true] at hb; exact hw hb hr'

lemma walked_word {p : Counts × Time} (h : p ∈ walked a t l y) : l ∈ moveWords l.length := by
  induction l generalizing y p with
  | nil => simp [moveWords]
  | cons c l ih =>
    exact moveWords_cons.mpr ⟨by simpa [letters] using h.2.1,ih h.2.2⟩

lemma word_reach (h : l ∈ moveWords l.length) : |(l.sum : ℝ)| ≤ l.length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    obtain ⟨hc,hl⟩ := moveWords_cons.mp h
    have hc : c = -1 ∨ c = 0 ∨ c = 1 := by simpa [letters] using hc
    have hc : |(c : ℝ)| ≤ 1 := by rcases hc with rfl | rfl | rfl <;> simp
    rw [List.sum_cons, List.length_cons, Int.cast_add, Nat.cast_add, Nat.cast_one]
    linarith [abs_add_le (c : ℝ) l.sum, ih hl]

/-- One word is a path with the Poisson probability of its length. -/
lemma word_mass (h : RateOne P N) (hat : a ≤ t) (y : ℤ) {k : ℕ} (hl : l ∈ moveWords k) :
    P {ω | (N ω,t) ∈ walked a t l y} =
      ENNReal.ofReal ((poissonMeasure (t-a)).real {k}) := by
  have hm := finished_mass (plain_clocks h) hat y k l
  rw [show fraction 1 = 1 from rfl, one_mul] at hm
  rw [← hm, ofReal_measureReal]
  refine measure_congr ?_
  filter_upwards [regular_ae h, ae_all_iff.mpr fun i => quiet_at h i t] with ω hn hq
  refine Iff.trans ?_ (word_in_sticky hn allSticky hl y a t)
  have h1 : (N ω,t) ∈ walked a t l y ↔
      ∃ x q, NoiseRoute 0 (N ω) (fun _ _ => 0) a true t y l x q := by
    have ho {x : ℤ} {q : ℝ} := route_open (r := 0) (w := fun _ _ => (0 : ℝ)) (a := a) (y := y)
      (l := l) (x := x) (q := q) hq fun i =>
        (continuous_const (y := (0 : ℝ))).continuousWithinAt.leftLim_eq
    exact ⟨fun h => ⟨_,_,ho.mpr (walked_route 0 _ hn le_rfl h)⟩,
      fun ⟨x,q,h⟩ => route_walked hn le_rfl (ho.mp h)⟩
  rw [h1, ← route_words, window_true]
  unfold stickyPaths
  rw [plain_stream]
  constructor
  · rintro ⟨x,q,h⟩
    have hv := route_value h
    rw [← hv]
    exact h
  · exact fun h => ⟨_,_,h⟩

/-- The weight of a word that collects the noise q. -/
def wordWeight (r u z : ℝ) (l : List ℤ) (q : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (z * (l.length + |q + r * l.count 0 + u * l.sum|)))

lemma wordWeight_cont (r u z : ℝ) (l : List ℤ) : Continuous (wordWeight r u z l) := by
  unfold wordWeight
  exact ENNReal.continuous_ofReal.comp (by fun_prop)

/-- The same weight as a measurable function of clocks and noise. -/
def wordCost (r u z : ℝ) (a t : Time) (l : List ℤ) (y : ℤ) (p : Counts × Noise) : ℝ≥0∞ :=
  liminf (fun m => wordWeight r u z l (collect (lower m) (upper m) a t l y p.1 p.2 t)) atTop

lemma wordCost_meas (r u z : ℝ) (a t : Time) (l : List ℤ) (y : ℤ) :
    Measurable (wordCost r u z a t l y) :=
  Measurable.liminf fun m => (wordWeight_cont r u z l).measurable.comp
    ((collect_meas m a t l y).comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))

lemma wordCost_eq (hw : ∀ i, IsCadlag (w i)) :
    wordCost r u z a t l y (n,w) =
      wordWeight r u z l (collect leftLim readAt a t l y n w t) :=
  (((wordWeight_cont r u z l).tendsto _).comp (collect_tendsto hw a t l y n t)).liminf_eq

omit [IsProbabilityMeasure P] in
lemma collect_left (h : CentredNoise v P N W) (n : Counts) (l : List ℤ) (x : ℤ) (s : Time) :
    ∀ᵐ ω ∂P, collect leftLim readAt a t l x n (W ω) s =
      collect readAt readAt a t l x n (W ω) s := by
  induction l generalizing x s with
  | nil =>
    filter_upwards [noise_left h x s] with ω hω
    simp only [collect, readAt, hω]
  | cons c l ih =>
    filter_upwards [noise_left h x s, ih (x+c) (lastRing a t x (n,s))] with ω hω hi
    simp only [collect]
    rw [hω, hi]
    rfl

/-- The reward and the slope cost at most (1+U) for each step. -/
lemma wordWeight_le (hr : 0 ≤ r) (hr' : r ≤ 1) (hU : 0 ≤ U) (hu : |u| ≤ U) (hz : 0 < z)
    (hl : l ∈ moveWords l.length) (q : ℝ) :
    wordWeight r u z l q ≤ ENNReal.ofReal (Real.exp ((2+U)*z) ^ l.length) *
      (ENNReal.ofReal (Real.exp (z*q)) + ENNReal.ofReal (Real.exp (-z*q))) := by
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : |u * l.sum| ≤ U * l.length := by
    rw [abs_mul]; exact mul_le_mul hu (word_reach hl) (abs_nonneg _) hU
  have h2 : |r * (l.count 0 : ℝ)| ≤ l.length := by
    rw [abs_of_nonneg (by positivity)]
    have : (l.count 0 : ℝ) ≤ l.length := by exact_mod_cast List.count_le_length
    nlinarith [Nat.cast_nonneg (α := ℝ) (l.count 0)]
  have h3 : |q + r * l.count 0 + u * l.sum| ≤ |q| + (1+U) * l.length := by
    linarith [abs_add_le (q + r * l.count 0) (u * l.sum), abs_add_le q (r * l.count 0)]
  have h4 : Real.exp (z*|q|) ≤ Real.exp (z*q) + Real.exp (-z*q) := by
    rcases abs_cases q with ⟨h,-⟩ | ⟨h,-⟩ <;> rw [h]
    · linarith [Real.exp_pos (-z*q)]
    · rw [mul_neg, ← neg_mul]; linarith [Real.exp_pos (z*q)]
  calc _ ≤ Real.exp (l.length * ((2+U)*z) + z*|q|) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left h3 hz.le]
    _ = Real.exp ((2+U)*z) ^ l.length * Real.exp (z*|q|) := by
        rw [Real.exp_add, Real.exp_natCast_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

omit [IsProbabilityMeasure P] in
/-- One word on fixed clocks. -/
lemma word_noise (h : CentredNoise v P N W) (hn : regular n) (hat : a ≤ t)
    (hl : (n,t) ∈ walked a t l y) (hr : 0 ≤ r) (hr' : r ≤ 1) (hU : 0 ≤ U) (hu : |u| ≤ U)
    (hz : 0 < z) :
    ∫⁻ ω, wordCost r u z a t l y (n,W ω) ∂P ≤ ENNReal.ofReal
      (Real.exp ((2+U)*z) ^ l.length *
        (2 * Real.exp (((t : ℝ) - a) * (z^2 * Real.exp z / 2)))) := by
  obtain ⟨K,τ,i,hτ,h0,hK,hw⟩ := collect_tiles hn hat le_rfl hl
  let Q : Ω → ℝ := fun ω => ∑ m ∈ Finset.range K, (W ω (i m) (τ (m+1)) - W ω (i m) (τ m))
  have hQ : Measurable Q := Finset.measurable_sum _ fun m _ =>
    (noise_value h.toStickyNoise _ _).sub (noise_value h.toStickyNoise _ _)
  have hb (θ : ℝ) (hθ : |θ| = z) : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Q ω)) ∂P ≤
      ENNReal.ofReal (Real.exp (((t : ℝ) - a) * (z^2 * Real.exp z / 2))) := by
    have := noise_tiles h hτ i K θ
    rwa [h0, hK, hθ, ← sq_abs, hθ] at this
  have hle : ∀ᵐ ω ∂P, wordCost r u z a t l y (n,W ω) ≤
      ENNReal.ofReal (Real.exp ((2+U)*z) ^ l.length) *
        (ENNReal.ofReal (Real.exp (z * Q ω)) + ENNReal.ofReal (Real.exp (-z * Q ω))) := by
    filter_upwards [h.cadlag, collect_left (a := a) (t := t) h n l y t] with ω hc he
    rw [wordCost_eq hc, he, hw]
    exact wordWeight_le hr hr' hU hu hz (walked_word hl) _
  refine (lintegral_mono_ae hle).trans ?_
  have hm (θ : ℝ) : Measurable fun ω => ENNReal.ofReal (Real.exp (θ * Q ω)) := by fun_prop
  have hm2 : Measurable fun ω =>
      ENNReal.ofReal (Real.exp (z * Q ω)) + ENNReal.ofReal (Real.exp (-z * Q ω)) :=
    (hm z).add (hm (-z))
  rw [lintegral_const_mul _ hm2, lintegral_add_left (hm z),
    ENNReal.ofReal_mul (by positivity), two_mul,
    ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  gcongr
  · exact hb z (abs_of_pos hz)
  · exact hb (-z) (by rw [abs_neg, abs_of_pos hz])

/-- One word: its probability times the bound on fixed clocks. -/
lemma word_term (h : CentredNoise v P N W) (hat : a ≤ t) (l : List ℤ) (y : ℤ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hU : 0 ≤ U) (hu : |u| ≤ U) (hz : 0 < z) :
    let H := {p : Counts × Noise | (p.1,t) ∈ walked a t l y}.indicator (wordCost r u z a t l y)
    Measurable H ∧ ∫⁻ ω, H (N ω,W ω) ∂P ≤ P {ω | (N ω,t) ∈ walked a t l y} * ENNReal.ofReal
      (Real.exp ((2+U)*z) ^ l.length *
        (2 * Real.exp (((t : ℝ) - a) * (z^2 * Real.exp z / 2)))) := by
  intro H
  have mN : Measurable N := h.clocks.1
  have hE : MeasurableSet {n : Counts | (n,t) ∈ walked a t l y} :=
    (measurable_id.prodMk measurable_const) (walked_meas a t l y)
  have hH : Measurable H :=
    (wordCost_meas r u z a t l y).indicator (measurable_fst hE)
  refine ⟨hH,?_⟩
  have : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff mN.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map W) :=
    (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr inferInstance
  rw [← lintegral_map hH (mN.prodMk h.measurable),
    (indepFun_iff_map_prod_eq_prod_map_map mN.aemeasurable h.measurable.aemeasurable).mp h.indep,
    lintegral_prod _ hH.aemeasurable, lintegral_map hH.lintegral_prod_right' mN]
  have hle : ∀ᵐ ω ∂P, ∫⁻ w, H (N ω,w) ∂(P.map W) ≤
      {ω | (N ω,t) ∈ walked a t l y}.indicator (fun _ => ENNReal.ofReal
        (Real.exp ((2+U)*z) ^ l.length *
          (2 * Real.exp (((t : ℝ) - a) * (z^2 * Real.exp z / 2))))) ω := by
    filter_upwards [regular_ae h.clocks] with ω hn
    have hw : Measurable fun w => H (N ω,w) := hH.comp measurable_prodMk_left
    rw [lintegral_map hw h.measurable]
    by_cases hl : (N ω,t) ∈ walked a t l y
    · rw [indicator_of_mem (show ω ∈ {ω | (N ω,t) ∈ walked a t l y} from hl)]
      refine (lintegral_congr fun ω' => ?_).trans_le
        (word_noise h hn hat hl hr hr' hU hu hz)
      exact indicator_of_mem (show (N ω,W ω') ∈ {p : Counts × Noise | _} from hl) _
    · rw [indicator_of_notMem (show ω ∉ {ω | (N ω,t) ∈ walked a t l y} from hl)]
      refine (lintegral_congr fun ω' => ?_).trans_le lintegral_zero.le
      exact indicator_of_notMem (show (N ω,W ω') ∉ {p : Counts × Noise | _} from hl) _
  refine (lintegral_mono_ae hle).trans_eq ?_
  have hE' : MeasurableSet {ω | (N ω,t) ∈ walked a t l y} := mN hE
  rw [lintegral_indicator hE', lintegral_const, Measure.restrict_apply_univ, mul_comm]

/-- The sum over the paths is the sum over the words. -/
lemma sum_words (hn : regular n) (hq : ∀ i, ¬ ring n i t) (hc : ∀ i, IsCadlag (w i))
    (hl : ∀ i, leftLim (w i) t = w i t) (r u z : ℝ) (a : Time) (y : ℤ) :
    ∑' p : noiseRoutes r n w a t y, ENNReal.ofReal (pathWeight y u z p) =
      ∑' l, {p : Counts × Noise | (p.1,t) ∈ walked a t l y}.indicator
        (wordCost r u z a t l y) (n,w) := by
  let A : Set (List ℤ) := {l | (n,t) ∈ walked a t l y}
  let φ : List ℤ → List ℤ × ℤ × ℝ := fun l =>
    (l,y + l.sum,collect leftLim readAt a t l y n w t + r * l.count 0)
  have hR : noiseRoutes r n w a t y = φ '' A := by
    ext ⟨l,x,q⟩
    constructor
    · intro h
      have h := (route_open hq hl).mp h
      have hA := route_walked hn le_rfl h
      obtain ⟨hx,hr⟩ := route_unique h (walked_route r w hn le_rfl hA)
      exact ⟨l,hA,Prod.ext rfl (Prod.ext hx.symm hr.symm)⟩
    · rintro ⟨l',hA,he⟩
      obtain ⟨rfl,rfl,rfl⟩ : l' = l ∧ y + l'.sum = x ∧ _ = q := by simpa [φ] using he
      exact (route_open hq hl).mpr (walked_route r w hn le_rfl hA)
  have hi : InjOn φ A := fun l _ l' _ he => congrArg Prod.fst he
  rw [hR, tsum_image (fun p => ENNReal.ofReal (pathWeight y u z p)) hi,
    tsum_subtype A fun l => ENNReal.ofReal (pathWeight y u z (φ l))]
  refine tsum_congr fun l => ?_
  by_cases hA : l ∈ A
  · rw [indicator_of_mem hA,
      indicator_of_mem (show (n,w) ∈ {p : Counts × Noise | (p.1,t) ∈ walked a t l y} from hA),
      wordCost_eq hc]
    simp [pathWeight, wordWeight, φ]
  · rw [indicator_of_notMem hA,
      indicator_of_notMem (show (n,w) ∉ {p : Counts × Noise | (p.1,t) ∈ walked a t l y} from hA)]

lemma poisson_sum (T : ℝ≥0) (b : ℝ) :
    HasSum (fun k => (poissonMeasure T).real {k} * b ^ k) (Real.exp (T * (b - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((T : ℝ) * b)).mul_left (Real.exp (-(T : ℝ)))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  convert h using 1
  · funext k
    rw [poissonMeasure_real_singleton, mul_pow]
    ring
  · congr 1
    ring

/-- A cost that depends on the length only: 3^k words of length k. -/
lemma words_sum (f : List ℤ → ℝ≥0∞) (g : ℕ → ℝ≥0∞) (h0 : ∀ l ∉ moveWords l.length, f l = 0)
    (h : ∀ l ∈ moveWords l.length, f l ≤ g l.length) : ∑' l, f l ≤ ∑' k, 3 ^ k * g k := by
  classical
  calc ∑' l, f l ≤ ∑' l, ∑' k, if l ∈ moveWords k then g k else 0 := by
        refine tsum_le_tsum fun l => ?_
        by_cases hl : l ∈ moveWords l.length
        · refine (h l hl).trans (le_trans ?_ (le_tsum _ l.length))
          rw [ite_eq_left hl]
        · rw [h0 l hl]; exact bot_le
    _ = ∑' k, ∑' l, if l ∈ moveWords k then g k else 0 := tsum_comm
    _ = ∑' k, 3 ^ k * g k := by
        refine tsum_congr fun k => ?_
        rw [tsum_eq_sum (s := moveWords k) fun l hl => ite_eq_right hl,
          Finset.sum_congr rfl fun l hl => ite_eq_left hl, Finset.sum_const, moveWords_card,
          nsmul_eq_mul]
        push_cast
        rfl

/-- **L:mix-a3 with E:mix-4.** -/
theorem pathSum : PathSum.{v} := by
  intro Ω _ P _ v r N W h hr hr' a t hat y T R
  obtain ⟨h1,h2⟩ := path_count h.clocks W r hat y
  refine ⟨h1,h2,fun U u z hU hu hz => ?_⟩
  intro S
  let H : List ℤ → Counts × Noise → ℝ≥0∞ := fun l =>
    {p : Counts × Noise | (p.1,t) ∈ walked a t l y}.indicator (wordCost r u z a t l y)
  let A : ℝ := Real.exp ((2+U)*z)
  let D : ℝ := 2 * Real.exp (T * (z^2 * Real.exp z / 2))
  have hH (l : List ℤ) := word_term h hat l y hr hr' hU hu hz
  have hS : S =ᵐ[P] fun ω => ∑' l, H l (N ω,W ω) := by
    filter_upwards [regular_ae h.clocks, ae_all_iff.mpr fun i => quiet_at h.clocks i t,
      h.cadlag, ae_all_iff.mpr fun i => noise_left h i t] with ω hn hq hc hl
    exact sum_words hn hq hc hl r u z a y
  have hm (l : List ℤ) : Measurable fun ω => H l (N ω,W ω) :=
    (hH l).1.comp (h.clocks.1.prodMk h.measurable)
  refine ⟨(Measurable.tsum hm).aemeasurable.congr hS.symm,?_⟩
  rw [lintegral_congr_ae hS, lintegral_tsum fun l => (hm l).aemeasurable]
  let π : ℕ → ℝ := fun k => (poissonMeasure (t-a)).real {k}
  have hπ (k : ℕ) : 0 ≤ π k := measureReal_nonneg
  have hA : 0 < A := Real.exp_pos _
  have hD : 0 < D := by positivity
  refine (words_sum _ (fun k => ENNReal.ofReal (π k * (A ^ k * D))) (fun l hl => ?_)
    fun l hl => ?_).trans ?_
  · have hz : {ω | (N ω,t) ∈ walked a t l y} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω => hl (walked_word hω)
    have := (hH l).2
    rw [hz, measure_empty, zero_mul] at this
    exact le_antisymm this bot_le
  · refine (hH l).2.trans_eq ?_
    rw [word_mass h.clocks hat y hl, ← ENNReal.ofReal_mul (hπ _)]
  · have hs := (poisson_sum (t-a) (3*A)).mul_left D
    have he (k : ℕ) : (3 : ℝ≥0∞) ^ k * ENNReal.ofReal (π k * (A ^ k * D)) =
        ENNReal.ofReal (D * (π k * (3*A) ^ k)) := by
      rw [show (3 : ℝ≥0∞) ^ k = ENNReal.ofReal (3 ^ k) by
        rw [ENNReal.ofReal_pow (by norm_num)]; norm_num, ← ENNReal.ofReal_mul (by positivity),
        mul_pow]
      congr 1; ring
    simp only [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by have := hπ k; positivity) hs.summable,
      hs.tsum_eq, NNReal.coe_sub hat]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show D = 2 * Real.exp (T * (z^2 * Real.exp z / 2)) from rfl, mul_assoc, ← Real.exp_add]
    congr 2
    ring

/-- A path of k steps ends within k sites of its output. -/
lemma route_reach (h : NoiseRoute r n w a e t y l x q) : |(x : ℝ) - y| ≤ l.length := by
  induction h with
  | stop _ => simp
  | @step _ _ y _ c l x _ _ _ _ hc _ ih =>
    have hc : |(c : ℝ)| ≤ 1 := by rcases hc with rfl | rfl | rfl <;> simp
    rw [List.length_cons]
    push_cast at ih ⊢
    have := abs_add_le ((x : ℝ) - (y + c)) c
    rw [show (x : ℝ) - (y + c) + c = x - y by ring] at this
    linarith

/-- All slopes at once: slope zero at the exponent (1+U)z bounds every slope in the band. So
`pathSum` at (0,(1+U)z) is one majorant for all |u| ≤ U, with the same factor 2. -/
theorem slope_weight (hU : 0 ≤ U) (hu : |u| ≤ U) (hz : 0 < z) {p : List ℤ × ℤ × ℝ}
    (hp : p ∈ noiseRoutes r n w a t y) : pathWeight y u z p ≤ pathWeight y 0 ((1+U)*z) p := by
  have h1 : |u * ((p.2.1 : ℝ) - y)| ≤ U * p.1.length := by
    rw [abs_mul]; exact mul_le_mul hu (route_reach hp) (abs_nonneg _) hU
  have h2 := abs_add_le p.2.2 (u * ((p.2.1 : ℝ) - y))
  have h3 := mul_nonneg hU (abs_nonneg p.2.2)
  apply Real.exp_le_exp.mpr
  rw [zero_mul, add_zero, mul_comm (1+U) z, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hz.le
  linarith

end TetrominoDeposition.Mix
