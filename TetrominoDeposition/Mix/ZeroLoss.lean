/-
Le Chen. Gradient lost in the limit costs height. From the line the mean gradient is zero at
every age. Under a local limit it can be a, when the gradient carries mass at large values. If
the neighbour of a site is higher by D, one ring at the site lifts it by D up to the noise. So
the lost mass adds at least (1 - exp(-t)) |a| to the mean gain, and the mean gain under the
limit is at most t g(v) - (1 - exp(-t)) |a|. Neither convexity nor `NotInteriorAffine` is
used. Book, Chapter 14, proof of L:power-invariant, step (d).
-/
module

public import TetrominoDeposition.Mix.ZeroGain
public import TetrominoDeposition.Mix.ZeroAverage
import TetrominoDeposition.Mix.RedrawRoute
import TetrominoDeposition.Mix.NoiseValue

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroRays

open Graphical Cell Speed Ages ZeroScore

/-- The site i rings by time t. -/
def rung (i : ℤ) (t : Time) : Set (Counts × Noise) := {x | x.1 i t - x.1 i 0 ≠ 0}

/-- The noise at j stays within b of its start up to time t. -/
def calm (j : ℤ) (t : Time) (b : ℝ) : Set (Counts × Noise) :=
  {x | ∀ m : ℕ, |x.2 j (min (TopologicalSpace.denseSeq Time m) t) - x.2 j 0| ≤ b}

/-- The site i rings, and the noise there and at the neighbour i + c is calm. -/
def lift (i c : ℤ) (t : Time) (b : ℕ) : Set (Counts × Noise) :=
  rung i t ∩ (calm i t b ∩ calm (i+c) t b)

section Path

variable {n : Counts} {w : Noise}

lemma calm_all (hw : ∀ i, Continuous (w i)) {j : ℤ} {t : Time} {b : ℝ}
    (h : (n,w) ∈ calm j t b) {u : Time} (hu : u ≤ t) : |w j u - w j 0| ≤ b := by
  have cl : IsClosed {r : Time | |w j (min r t) - w j 0| ≤ b} :=
    isClosed_le (((hw j).comp (continuous_id.min continuous_const)).sub continuous_const).abs
      continuous_const
  have all : closure (range (TopologicalSpace.denseSeq Time)) ⊆
      {r : Time | |w j (min r t) - w j 0| ≤ b} :=
    closure_minimal (range_subset_iff.2 h) cl
  have := all ((TopologicalSpace.denseRange_denseSeq Time) u)
  simpa only [mem_ofPred_eq, min_eq_left hu] using this

/-- One ring lifts a site to its neighbour, up to the noise. -/
lemma reader_lift (h : Regular n w) (hw : ∀ i, Continuous (w i)) (f : Profile ℝ) {i c : ℤ}
    (hc : c = -1 ∨ c = 1) {t : Time} {b : ℕ} (e : (n,w) ∈ lift i c t b) :
    f (i+c) - 3 * b ≤ reader (n,w,f) i t := by
  obtain ⟨r,c₁,c₂⟩ := e
  have hne : n i 0 ≠ n i t := fun e => r (by simp only [e, Nat.sub_self])
  rcases last_or_none (w := window true 0 t) (t := t) h.1.1 (marks allSticky) i
    (fun _ h => h.2) with no | ⟨u,a,k,l⟩
  · exact absurd (quiet_count h.1.1 (zero_le : (0 : Time) ≤ t) fun u hu hr =>
      no u hu (cover_iff.mpr hr)) hne
  · have hr := cover_iff.mp l.covers
    have hu : u ≤ t := l.mem.2
    obtain ⟨m,q,p⟩ := stay_path h.1.1 w 0 (i+c) false u
    obtain ⟨-,rfl⟩ := still_reward p hw fun i hi => List.eq_of_mem_replicate hi
    have route := NoiseRoute.step (r := 0) l.mem hr
      (fun v hv hg => l.maximal v hv (cover_iff.mpr hg))
      (show c = -1 ∨ c = 0 ∨ c = 1 by tauto) p
    have top := (reader_top h f t i).2 ⟨(_,_,_),route,rfl⟩
    simp only [top_closed, ite_self, add_zero] at top
    have a₁ := abs_le.1 (calm_all hw c₁ hu)
    have a₂ := abs_le.1 (calm_all hw c₁ le_rfl)
    have a₃ := abs_le.1 (calm_all hw c₂ hu)
    linarith [a₁.2,a₂.1,a₃.1]

lemma rise_lift (h : Regular n w) (hw : ∀ i, Continuous (w i)) (v : ℝ) (p : Profile ℝ) {i c : ℤ}
    (hc : c = -1 ∨ c = 1) {t : Time} {b : ℕ} (e : (n,w) ∈ lift i c t b) :
    p (i+c) - p i - (3 * b + |v|) ≤ riseAt v t i (p,(n,w)) := by
  have r := reader_lift h hw (fun j => p j + v * j) hc e
  have hv : -|v| ≤ v * (c : ℝ) := by
    rcases hc with rfl | rfl
    · push_cast; linarith [le_abs_self v]
    · push_cast; linarith [neg_abs_le v]
  simp only [riseAt, stepAt]
  push_cast at r
  linarith

end Path

section Real

lemma trim_le_abs {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |trim M x| ≤ |x| := by
  rw [abs_le]
  exact ⟨trim_lower hM (abs_nonneg x) (neg_abs_le x),
    max_le (by linarith [abs_nonneg x]) ((min_le_left _ _).trans (le_abs_self x))⟩

lemma min_le_trim (M x : ℝ) : min x M ≤ trim M x := le_max_right _ _

/-- The gain above the level M contains the gradient above the level B + M. -/
lemma trim_lift {R D B M L d : ℝ} (hM : 0 ≤ M) (hd : -d ≤ R) (hD : D - B ≤ R) :
    trim M R + min (max (D - (B + M)) 0) L ≤ R + max (d - M) 0 := by
  have low : min (max (D - (B + M)) 0) L ≤ max (D - (B + M)) 0 := min_le_left _ _
  rcases le_total (D - (B + M)) 0 with h | h
  · have e := max_eq_right h
    linarith [trim_upper (M := M) hd]
  · have e := max_eq_left h
    have pos := le_max_right (d - M) 0
    have up : trim M R ≤ M + max (d - M) 0 :=
      max_le (by linarith) ((min_le_right _ _).trans (by linarith))
    linarith

/-- The mean of a cut integrable function tends to its mean. -/
lemma trim_mean {Z : Type*} [MeasurableSpace Z] {κ : Measure Z} {φ : Z → ℝ}
    (hφ : Integrable φ κ) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun M : ℕ => ∫ z, trim (a + M) (φ z) ∂κ) atTop (𝓝 (∫ z, φ z ∂κ)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => |φ z|)
    (fun M => (trim_continuous _).comp_aestronglyMeasurable hφ.aestronglyMeasurable) hφ.abs
    (fun M => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · rw [Real.norm_eq_abs]
    exact trim_le_abs (by positivity) _
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop ⌈|φ z|⌉₊] with M hM
    exact trim_eq ((Nat.ceil_le.1 hM).trans (by linarith))

end Real

section Event

lemma rung_measurable (i : ℤ) (t : Time) : MeasurableSet (rung i t) :=
  (((clock_read i t).sub (clock_read i 0)) (measurableSet_singleton 0)).compl

lemma calm_measurable (j : ℤ) (t : Time) (b : ℝ) : MeasurableSet (calm j t b) := by
  simp only [calm, ofPred_forall]
  exact MeasurableSet.iInter fun m => measurableSet_le
    (continuous_abs.measurable.comp ((noise_read j _).sub (noise_read j 0))) measurable_const

lemma lift_measurable (i c : ℤ) (t : Time) (b : ℕ) : MeasurableSet (lift i c t b) :=
  (rung_measurable i t).inter ((calm_measurable i t b).inter (calm_measurable (i+c) t b))

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {W : S → Noise}

/-- The probability of `lift`. -/
def liftProb (P : Measure S) (N : S → Counts) (W : S → Noise) (i c : ℤ) (t : Time) (b : ℕ) : ℝ :=
  P.real ((fun ω => (N ω,W ω)) ⁻¹' lift i c t b)

lemma rung_prob (h : BrownianClocks P N W) (i : ℤ) (t : Time) :
    P.real ((fun ω => (N ω,W ω)) ⁻¹' rung i t) = 1 - Real.exp (-t) := by
  have law := h.1.2.2.2.2 i 0 t (zero_le : (0 : Time) ≤ t)
  have m : Measurable fun ω => N ω i t - N ω i 0 :=
    ((clock_read i t).sub (clock_read i 0)).comp (pair_measurable h)
  have e : (fun ω => (N ω,W ω)) ⁻¹' rung i t = ((fun ω => N ω i t - N ω i 0) ⁻¹' {0})ᶜ := rfl
  rw [e,probReal_compl_eq_one_sub (m (measurableSet_singleton 0)),
    ← map_measureReal_apply m (measurableSet_singleton 0),law.map_eq,
    poissonMeasure_real_singleton]
  simp

lemma lift_tendsto (h : BrownianClocks P N W) (i c : ℤ) (t : Time) :
    Tendsto (liftProb P N W i c t) atTop (𝓝 (1 - Real.exp (-t))) := by
  let E : ℕ → Set S := fun b => (fun ω => (N ω,W ω)) ⁻¹' lift i c t b
  have mono : Monotone E := by
    intro a b hab ω hω
    have hab' : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    exact ⟨hω.1,fun m => (hω.2.1 m).trans hab',fun m => (hω.2.2 m).trans hab'⟩
  have lim := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (tendsto_measure_iUnion_atTop (μ := P) mono)
  have e : P.real (⋃ b, E b) = 1 - Real.exp (-t) := by
    rw [← rung_prob h i t]
    refine measureReal_congr ?_
    filter_upwards [noise_continuous h] with ω hw
    refine ⟨fun hω => ?_,fun hω => ?_⟩
    · obtain ⟨b,hb⟩ := mem_iUnion.1 hω
      exact hb.1
    · have bound (j : ℤ) : ∃ B : ℝ, ∀ u ∈ Icc 0 t, |W ω j u - W ω j 0| ≤ B := by
        obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : Time) t)
          (f := fun u => W ω j u - W ω j 0) ((hw j).sub continuous_const).continuousOn
        exact ⟨B,fun u hu => by simpa only [Real.norm_eq_abs] using hB u hu⟩
      obtain ⟨B₁,h₁⟩ := bound i
      obtain ⟨B₂,h₂⟩ := bound (i+c)
      refine mem_iUnion.2 ⟨⌈max B₁ B₂⌉₊,hω,fun m => ?_,fun m => ?_⟩
      · exact (h₁ _ ⟨zero_le,min_le_right _ _⟩).trans ((le_max_left _ _).trans (Nat.le_ceil _))
      · exact (h₂ _ ⟨zero_le,min_le_right _ _⟩).trans ((le_max_right _ _).trans (Nat.le_ceil _))
  rw [← e]
  exact lim

end Event

section Mean

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {W : S → Noise} {v : ℝ} {μ : Measure (Profile ℝ)} {g : ℝ → ℝ}

/-- The mean height from the line is the same at every site. -/
lemma heightMean_site (h : BrownianClocks P N W) (v : ℝ) (i : ℤ) (s : ℝ) :
    heightMean P N W v i s = Frac.mixMean 0 v s.toNNReal := by
  have h' := clocks_shift h i
  rw [← Frac.mean_eq (Frac.brownian_mix h') v s.toNNReal]
  refine integral_congr_ae ?_
  filter_upwards [regular_clocks h,line_value_ae h' v s 0] with ω hω e
  rw [← e,evolveAt_step hω,evolveAt_step (hω.shift i)]
  have c := reader_const (hω.shift i) (Graphical.shift i fun j : ℤ =>
    (0 : Profile ℝ) j + v * j) (-(v * i)) 0 s.toNNReal
  rw [reader_shift hω] at c
  have a : (fun j : ℤ => Graphical.shift i (fun j : ℤ => (0 : Profile ℝ) j + v * j) j +
      -(v * i)) = fun j : ℤ => (0 : Profile ℝ) j + v * j := by
    funext j
    simp only [Graphical.shift, Pi.zero_apply]
    push_cast
    ring
  rw [a,zero_add] at c
  simp only [stepAt]
  rw [c]
  push_cast
  ring

lemma line_measurable (h : BrownianClocks P N W) (v s : ℝ) :
    AEMeasurable (lineProfile N W v s) P :=
  ((lineAt_measurable v s.toNNReal).comp (pair_measurable h)).aemeasurable.congr
    (EventuallyEq.symm (lineProfile_ae h v s))

/-- The difference of two heights from the line has mean zero. -/
lemma line_step (h : BrownianClocks P N W) (v s : ℝ) (i j : ℤ) :
    Integrable (fun ω => lineProfile N W v s ω j - lineProfile N W v s ω i) P ∧
      ∫ ω, (lineProfile N W v s ω j - lineProfile N W v s ω i) ∂P = 0 := by
  have e (ω : S) : lineProfile N W v s ω j - lineProfile N W v s ω i =
      evolveAt (N ω) (W ω) v s 0 j - evolveAt (N ω) (W ω) v s 0 i := by
    simp only [lineProfile, repin]
    ring
  have a := line_integrable h v s j
  have b := line_integrable h v s i
  simp only [e]
  refine ⟨a.sub b,?_⟩
  rw [integral_sub a b]
  exact sub_eq_zero.2 ((heightMean_site h v j s).trans (heightMean_site h v i s).symm)

/-- The excess of the noise on the later inputs. -/
lemma excess_later (h : BrownianClocks P N W) (t s : Time) (i : ℤ) {M : ℝ} (hM : 0 ≤ M) :
    Integrable (fun ω => max (dropAt t i (later s (N ω,W ω)) - M) 0) P ∧
      ∫ ω, max (dropAt t i (later s (N ω,W ω)) - M) 0 ∂P = excess P N W t i M := by
  have mx : Measurable fun x : Counts × Noise => max (dropAt t i x - M) 0 :=
    ((drop_measurable t i).sub_const _).max measurable_const
  have pos (x : Counts × Noise) : 0 ≤ dropAt t i x := abs_nonneg _
  have ix : Integrable (fun ω => max (dropAt t i (N ω,W ω) - M) 0) P := by
    refine (drop_integrable h t i).mono' (mx.comp (pair_measurable h)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (pos _)
  have ml : Measurable fun ω => later s (N ω,W ω) :=
    (later_measurable _).comp (pair_measurable h)
  have law := later_law h s
  constructor
  · have a := (integrable_map_measure (f := fun ω => (N ω,W ω)) (μ := P)
      (g := fun x => max (dropAt t i x - M) 0) mx.aestronglyMeasurable
      (pair_measurable h).aemeasurable).2 ix
    rw [← law] at a
    exact (integrable_map_measure mx.aestronglyMeasurable ml.aemeasurable).1 a
  · rw [excess,← integral_map (f := fun x => max (dropAt t i x - M) 0) ml.aemeasurable
      mx.aestronglyMeasurable,law,integral_map (pair_measurable h).aemeasurable
      mx.aestronglyMeasurable]

/-- A bounded test whose mean from the line is at most an increase of the mean height plus X has
mean at most t g(v) + X under every local limit. -/
lemma limit_bound (h : BrownianClocks P N W) (hg : IsSpeed 0 g) (hl : SlopeLimit P N W v μ)
    (t : Time) (i : ℤ) {K : Profile ℝ → ℝ} (Kc : Continuous K) {B : ℝ} (KM : ∀ p, |K p| ≤ B)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (cut : ∀ k p, |K p - K (cutTo k p)| ≤ δ k) {X : ℝ}
    (hX : ∀ s : ℝ, 0 ≤ s → ∫ ω, K (lineProfile N W v s ω) ∂P ≤
      heightMean P N W v i (s+t) - heightMean P N W v i s + X) :
    ∫ p, K p ∂μ ≤ t * g v + X := by
  have hμ := hl.1
  obtain ⟨T,hT,hTt,lim⟩ := hl.2.2
  let m := heightMean P N W v i
  have g0 : 0 ≤ g v := by
    have := (heightMean_nonneg h v i 1).trans (heightMean_le h hg v i zero_le_one)
    linarith
  have t0 : (0 : ℝ) ≤ t := t.coe_nonneg
  have one (k : ℕ) : ∫ p, K p ∂μ ≤ t * g v + X + 2 * δ k := by
    have cc : Continuous fun p => K (cutTo k p) := Kc.comp (cutTo_continuous k)
    obtain ⟨int,conv⟩ := lim _ cc ⟨B,fun p => KM _⟩ ⟨Finset.Icc (-(k:ℤ)) k,fun p q e => by
      simp only [cutTo_local k p q e]⟩
    have near : ∫ p, K p ∂μ ≤ ∫ p, K (cutTo k p) ∂μ + δ k := by
      have := (abs_le.1 (mean_close (bounded_integrable Kc.measurable.aemeasurable KM)
        (bounded_integrable (κ := μ) cc.measurable.aemeasurable fun p => KM _) (cut k))).2
      linarith
    have each (s : ℝ) (hs : 0 ≤ s) : ∫ ω, K (cutTo k (lineProfile N W v s ω)) ∂P ≤
        m (s+t) - m s + (X + δ k) := by
      have a := (abs_le.1 (mean_close
        (bounded_integrable (Kc.measurable.comp_aemeasurable (line_measurable h v s))
          fun _ => KM _)
        (bounded_integrable (cc.measurable.comp_aemeasurable (line_measurable h v s))
          fun _ => KM _)
        fun ω => cut k (lineProfile N W v s ω))).1
      have b := hX s hs
      simp only [Function.comp_apply] at a
      linarith
    have avg (j : ℕ) : (∫ s in Icc 0 (T j), ∫ ω, K (cutTo k (lineProfile N W v s ω)) ∂P) / T j ≤
        t * g v + X + δ k + t * (t * g v) / T j := by
      have pT := hT j
      obtain ⟨mv,le⟩ := window_move pT.le t0 (heightMean_nonneg h v i) g0
        (fun s hs => heightMean_le h hg v i hs) (heightMean_integrable h hg v i (T j + t))
      have hm := heightMean_integrable h hg v i (T j)
      have c : IntegrableOn (fun _ : ℝ => X + δ k) (Icc 0 (T j)) := integrableOn_const (by simp)
      have a : ∫ s in Icc 0 (T j), ∫ ω, K (cutTo k (lineProfile N W v s ω)) ∂P ≤
          ∫ s in Icc 0 (T j), (m (s+t) - m s + (X + δ k)) :=
        setIntegral_mono_on (int j) ((mv.sub hm).add c) measurableSet_Icc fun s hs => each s hs.1
      have i₃ : IntegrableOn (fun s => m (s+t) - m s) (Icc 0 (T j)) := mv.sub hm
      rw [integral_add i₃ c,integral_sub mv hm] at a
      have k₁ : ∫ _ in Icc 0 (T j), (X + δ k) = T j * (X + δ k) := by simp [pT.le]
      rw [k₁] at a
      rw [div_le_iff₀ pT]
      have e : (t * g v + X + δ k + t * (t * g v) / T j) * T j =
          t * ((T j + t) * g v) + T j * (X + δ k) := by
        field_simp
        ring
      rw [e]
      linarith
    have top : Tendsto (fun j => t * g v + X + δ k + t * (t * g v) / T j) atTop
        (𝓝 (t * g v + X + δ k + 0)) := tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hTt)
    have := le_of_tendsto_of_tendsto' conv top avg
    linarith
  have fin : Tendsto (fun k => t * g v + X + 2 * δ k) atTop (𝓝 (t * g v + X + 2 * 0)) :=
    tendsto_const_nhds.add (hδ.const_mul 2)
  have := ge_of_tendsto' fin one
  rwa [mul_zero,add_zero] at this

/-- From the line, the cut gain together with the part of the gradient above the level k. -/
lemma line_lift (h : BrownianClocks P N W) (v : ℝ) (t : Time) {i c : ℤ} (hc : c = -1 ∨ c = 1)
    (b : ℕ) {M : ℝ} (hM : 0 ≤ M) {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, (meanRise P N W v t i M (lineProfile N W v s ω) - liftProb P N W i c t b *
        trim (3 * b + |v| + M) (lineProfile N W v s ω (i+c) - lineProfile N W v s ω i)) ∂P ≤
      heightMean P N W v i (s+t) - heightMean P N W v i s + excess P N W t i M := by
  classical
  set k : ℝ := 3 * b + |v| + M
  have k0 : 0 ≤ k := by positivity
  set π := liftProb P N W i c t b
  have π0 : 0 ≤ π := measureReal_nonneg
  let Q := lineProfile N W v s
  let D : S → ℝ := fun ω => Q ω (i+c) - Q ω i
  obtain ⟨iD,mD⟩ : Integrable D P ∧ ∫ ω, D ω ∂P = 0 := line_step h v s i (i+c)
  have Kc := meanRise_continuous h v t i hM
  have KM (p : Profile ℝ) : |meanRise P N W v t i M p| ≤ M :=
    mean_bound (Eventually.of_forall fun _ => trim_abs hM _)
  have iK : Integrable (fun ω => meanRise P N W v t i M (Q ω)) P :=
    bounded_integrable (Kc.measurable.comp_aemeasurable (line_measurable h v s)) fun _ => KM _
  set X := heightMean P N W v i (s+t) - heightMean P N W v i s + excess P N W t i M
  have ml : Measurable fun ω => later s.toNNReal (N ω,W ω) :=
    (later_measurable _).comp (pair_measurable h)
  have mE := lift_measurable i c t b
  -- the bound with the gradient cut at the level L
  have cutL (L : ℕ) : ∫ ω, meanRise P N W v t i M (Q ω) ∂P +
      π * ∫ ω, min (max (D ω - k) 0) L ∂P ≤ X := by
    let J : Profile ℝ → ℝ := fun p => min (max (p (i+c) - p i - k) 0) L
    have mJ : Measurable J := by
      have : Continuous J := (((continuous_apply (i+c)).sub (continuous_apply i)).sub
        continuous_const |>.max continuous_const).min continuous_const
      exact this.measurable
    have J0 (p) : 0 ≤ J p := le_min (le_max_right _ _) L.cast_nonneg
    have JL (p) : |J p| ≤ L := by rw [abs_of_nonneg (J0 p)]; exact min_le_right _ _
    let G : Counts × Noise → ℝ := (lift i c t b).indicator fun _ => 1
    have mG : Measurable G := measurable_const.indicator mE
    have G1 (x) : |G x| ≤ 1 := by
      by_cases hx : x ∈ lift i c t b <;> simp [G, hx]
    let F : Profile ℝ × (Counts × Noise) → ℝ := fun z => trim M (riseAt v t i z) + G z.2 * J z.1
    have mF : Measurable F :=
      (trim_rise v t i M).add ((mG.comp measurable_snd).mul (mJ.comp measurable_fst))
    have bF (z) : |F z| ≤ M + L := by
      refine (abs_add_le _ _).trans (add_le_add (trim_abs hM _) ?_)
      rw [abs_mul]
      exact (mul_le_mul (G1 _) (JL _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have r := restart_mean h v s.toNNReal mF bF
    have πe : ∫ ω, G (N ω,W ω) ∂P = π := by
      have : (fun ω => G (N ω,W ω)) =
          ((fun ω => (N ω,W ω)) ⁻¹' lift i c t b).indicator fun _ => (1 : ℝ) := rfl
      rw [this]
      exact integral_indicator_one (pair_measurable h mE)
    have inner (p : Profile ℝ) : ∫ ω, F (p,(N ω,W ω)) ∂P = meanRise P N W v t i M p + π * J p := by
      have a : Integrable (fun ω => trim M (riseAt v t i (p,(N ω,W ω)))) P :=
        bounded_integrable ((trim_rise v t i M).comp
          (measurable_const.prodMk (pair_measurable h))).aemeasurable fun _ => trim_abs hM _
      have b : Integrable (fun ω => G (N ω,W ω)) P :=
        bounded_integrable (mG.comp (pair_measurable h)).aemeasurable fun _ => G1 _
      change ∫ ω, (trim M (riseAt v t i (p,(N ω,W ω))) + G (N ω,W ω) * J p) ∂P = _
      rw [integral_add a (b.mul_const _),integral_mul_const,πe]
      rfl
    have iJ : Integrable (fun ω => J (Q ω)) P :=
      bounded_integrable (mJ.comp_aemeasurable (line_measurable h v s)) fun _ => JL _
    obtain ⟨il,ex⟩ := excess_later h t s.toNNReal i hM
    have i₁ := line_integrable h v (s+t) i
    have i₂ := line_integrable h v s i
    have i₃ : Integrable (fun ω => evolveAt (N ω) (W ω) v (s+t) 0 i -
      evolveAt (N ω) (W ω) v s 0 i) P := i₁.sub i₂
    calc _ = ∫ ω, (meanRise P N W v t i M (Q ω) + π * J (Q ω)) ∂P := by
          rw [integral_add iK (iJ.const_mul π),integral_const_mul]
      _ = ∫ ω, ∫ ω', F (lineAt v s.toNNReal (N ω,W ω),(N ω',W ω')) ∂P ∂P :=
          integral_congr_ae ((lineProfile_ae h v s).mono fun ω e => by
            simp only [inner, Q]
            rw [e])
      _ = _ := r.symm
      _ ≤ ∫ ω, (evolveAt (N ω) (W ω) v (s+t) 0 i - evolveAt (N ω) (W ω) v s 0 i +
            max (dropAt t i (later s.toNNReal (N ω,W ω)) - M) 0) ∂P := by
          refine integral_mono_ae (bounded_integrable (mF.comp
            (((lineAt_measurable v s.toNNReal).comp (pair_measurable h)).prodMk ml)).aemeasurable
              fun _ => bF _) (i₃.add il) ?_
          filter_upwards [regular_clocks h,noise_continuous h] with ω hω hw
          have cw (j : ℤ) : Continuous ((later s.toNNReal (N ω,W ω)).2 j) :=
            ((hw j).comp (continuous_const.add continuous_id)).sub continuous_const
          have reg := hω.later s.toNNReal
          have low := rise_drop reg cw v t i (lineAt v s.toNNReal (N ω,W ω))
          have e : riseAt v t i (lineAt v s.toNNReal (N ω,W ω),later s.toNNReal (N ω,W ω)) =
              evolveAt (N ω) (W ω) v (s+t) 0 i - evolveAt (N ω) (W ω) v s 0 i := by
            rw [rise_restart hω,evolveAt_step hω,evolveAt_step hω,
              Real.toNNReal_add hs t.coe_nonneg,Real.toNNReal_coe]
          rw [← e]
          by_cases hx : later s.toNNReal (N ω,W ω) ∈ lift i c t b
          · have up := trim_lift (M := M) (L := L) hM low
              (rise_lift reg cw v (lineAt v s.toNNReal (N ω,W ω)) hc hx)
            have g₁ : G (later s.toNNReal (N ω,W ω)) = 1 := indicator_of_mem hx _
            simp only [F, g₁, one_mul]
            exact up
          · have g₀ : G (later s.toNNReal (N ω,W ω)) = 0 := indicator_of_notMem hx _
            simp only [F, g₀, zero_mul, add_zero]
            exact trim_upper low
      _ = X := by
          rw [integral_add i₃ il,integral_sub i₁ i₂,ex]
          rfl
  -- all of the gradient above the level k
  have iU : Integrable (fun ω => max (D ω - k) 0) P := (iD.sub (integrable_const k)).pos_part
  have full : ∫ ω, meanRise P N W v t i M (Q ω) ∂P + π * ∫ ω, max (D ω - k) 0 ∂P ≤ X := by
    have conv : Tendsto (fun L : ℕ => ∫ ω, min (max (D ω - k) 0) (L : ℝ) ∂P) atTop
        (𝓝 (∫ ω, max (D ω - k) 0 ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω => max (D ω - k) 0)
        (fun L => (iU.aestronglyMeasurable.inf aestronglyMeasurable_const)) iU
        (fun L => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
      · rw [Real.norm_eq_abs,abs_of_nonneg (le_min (le_max_right _ _) L.cast_nonneg)]
        exact min_le_left _ _
      · refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [eventually_ge_atTop ⌈max (D ω - k) 0⌉₊] with L hL
        exact min_eq_left (Nat.ceil_le.1 hL)
    exact le_of_tendsto' (tendsto_const_nhds.add (conv.const_mul π)) cutL
  -- the mean gradient from the line is zero
  have iT : Integrable (fun ω => trim k (D ω)) P := bounded_integrable
    ((trim_continuous k).measurable.comp_aemeasurable iD.aemeasurable) fun _ => trim_abs k0 _
  have lost : -∫ ω, trim k (D ω) ∂P ≤ ∫ ω, max (D ω - k) 0 ∂P := by
    have : ∫ ω, D ω ∂P ≤ ∫ ω, (trim k (D ω) + max (D ω - k) 0) ∂P := by
      refine integral_mono iD (iT.add iU) fun ω => ?_
      have a := min_le_trim k (D ω)
      rcases le_total (D ω) k with q | q
      · rw [min_eq_left q] at a
        exact a.trans (le_add_of_nonneg_right (le_max_right _ _))
      · rw [min_eq_right q] at a
        have := le_max_left (D ω - k) 0
        simp only
        linarith
    rw [mD,integral_add iT iU] at this
    linarith
  calc _ = ∫ ω, meanRise P N W v t i M (Q ω) ∂P - π * ∫ ω, trim k (D ω) ∂P := by
        rw [← integral_const_mul,← integral_sub iK (iT.const_mul π)]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left lost π0]

/-- **The loss of gradient.** The gain at i under a local limit, with the mean gradient toward
the neighbour i + c. -/
theorem limit_loss (h : BrownianClocks P N W) (hg : IsSpeed 0 g) (hl : SlopeLimit P N W v μ)
    {t : ℝ} (ht : 0 ≤ t) {i c : ℤ} (hc : c = -1 ∨ c = 1) :
    (∫ z, (evolveAt (N z.2) (W z.2) v t z.1 i - z.1 i) ∂μ.prod P) -
      (1 - Real.exp (-t)) * ∫ p, (p (i+c) - p i) ∂μ ≤ t * g v := by
  classical
  have hμ := hl.1
  let u := t.toNNReal
  have hu : (u : ℝ) = t := Real.coe_toNNReal t ht
  let Y : Profile ℝ × S → ℝ := fun z => riseAt v u i (z.1,(N z.2,W z.2))
  have mY : Measurable Y := (rise_measurable v u i).comp
    (measurable_fst.prodMk ((pair_measurable h).comp measurable_snd))
  have same : Y =ᵐ[μ.prod P] fun z => evolveAt (N z.2) (W z.2) v t z.1 i - z.1 i := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_clocks h)] with z hz
    simp only [Y, riseAt]
    rw [evolveAt_step hz]
  have iY : Integrable Y (μ.prod P) := (limit_gain h hg hl ht i).1.congr same.symm
  have iD : Integrable (fun p : Profile ℝ => p (i+c) - p i) μ :=
    (limit_coord h hg hl (i+c)).sub (limit_coord h hg hl i)
  -- one level
  have level (b M : ℕ) : (∫ z, trim (0 + M) (Y z) ∂μ.prod P) - liftProb P N W i c u b *
      ∫ p, trim (3 * b + |v| + M) (p (i+c) - p i) ∂μ ≤ t * g v + excess P N W u i M := by
    have M0 : (0 : ℝ) ≤ M := M.cast_nonneg
    set k : ℝ := 3 * b + |v| + M
    have k0 : 0 ≤ k := by positivity
    set π := liftProb P N W i c u b
    have π0 : 0 ≤ π := measureReal_nonneg
    let K₁ := meanRise P N W v u i M
    let K₂ : Profile ℝ → ℝ := fun p => trim k (p (i+c) - p i)
    have c₁ : Continuous K₁ := meanRise_continuous h v u i M0
    have c₂ : Continuous K₂ :=
      (trim_continuous k).comp ((continuous_apply (i+c)).sub (continuous_apply i))
    have b₁ (p) : |K₁ p| ≤ M := mean_bound (Eventually.of_forall fun _ => trim_abs M0 _)
    have b₂ (p) : |K₂ p| ≤ k := trim_abs k0 _
    obtain ⟨δ,hδ,cut⟩ := meanRise_cut h v u i M0
    let ε : ℕ → ℝ := fun j => if i.natAbs + 1 ≤ j then 0 else 2 * k
    have hε : Tendsto ε atTop (𝓝 0) := tendsto_nhds_of_eventually_eq (by
      filter_upwards [eventually_ge_atTop (i.natAbs + 1)] with j hj
      exact ite_eq_left hj)
    have cut₂ (j p) : |K₂ p - K₂ (cutTo j p)| ≤ ε j := by
      by_cases hj : i.natAbs + 1 ≤ j
      · have near (y : ℤ) (hy : y = i ∨ y = i + c) : cutTo j p y = p y := by
          refine ite_eq_left ?_
          rw [Finset.mem_Icc]
          rcases hc with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
        simp only [K₂, ε]
        rw [near i (Or.inl rfl),near (i+c) (Or.inr rfl),sub_self,abs_zero,ite_eq_left hj]
      · have e : ε j = 2 * k := ite_eq_right hj
        rw [e]
        have x := abs_le.1 (b₂ p)
        have y := abs_le.1 (b₂ (cutTo j p))
        rw [abs_le]
        constructor <;> linarith [x.1,x.2,y.1,y.2]
    have main := limit_bound h hg hl u i (K := fun p => K₁ p - π * K₂ p)
      (c₁.sub (continuous_const.mul c₂)) (B := M + π * k)
      (fun p => (abs_sub _ _).trans (add_le_add (b₁ p) (by
        rw [abs_mul,abs_of_nonneg π0]
        exact mul_le_mul_of_nonneg_left (b₂ p) π0)))
      (δ := fun j => δ j + π * ε j) (by simpa using hδ.add (hε.const_mul π))
      (fun j p => by
        have e : K₁ p - π * K₂ p - (K₁ (cutTo j p) - π * K₂ (cutTo j p)) =
          (K₁ p - K₁ (cutTo j p)) - π * (K₂ p - K₂ (cutTo j p)) := by ring
        rw [e]
        refine (abs_sub _ _).trans (add_le_add (cut j p) ?_)
        rw [abs_mul,abs_of_nonneg π0]
        exact mul_le_mul_of_nonneg_left (cut₂ j p) π0)
      (X := excess P N W u i M) (fun s hs => line_lift h v u hc b M0 hs)
    rw [hu,integral_sub (bounded_integrable c₁.measurable.aemeasurable b₁)
      ((bounded_integrable c₂.measurable.aemeasurable b₂).const_mul π),integral_const_mul] at main
    have int : Integrable (fun z => trim (0 + (M : ℝ)) (Y z)) (μ.prod P) :=
      bounded_integrable ((trim_continuous _).measurable.comp mY).aemeasurable
        fun _ => trim_abs (by positivity) _
    rw [integral_prod _ int]
    simp only [zero_add]
    exact main
  -- first the level of the cut, then the bound on the noise
  have noise (b : ℕ) : (∫ z, Y z ∂μ.prod P) - liftProb P N W i c u b *
      ∫ p, (p (i+c) - p i) ∂μ ≤ t * g v := by
    have l := (trim_mean iY le_rfl).sub ((trim_mean iD (a := 3 * b + |v|)
      (by positivity)).const_mul (liftProb P N W i c u b))
    have r : Tendsto (fun M : ℕ => t * g v + excess P N W u i M) atTop (𝓝 (t * g v + 0)) :=
      tendsto_const_nhds.add (excess_tendsto h u i)
    rw [add_zero] at r
    exact le_of_tendsto_of_tendsto' l r (level b)
  have fin := le_of_tendsto' (tendsto_const_nhds.sub ((lift_tendsto h i c u).mul_const
    (∫ p, (p (i+c) - p i) ∂μ))) noise
  rw [hu] at fin
  rw [← integral_congr_ae same]
  exact fin

/-- **The mean gain and the mean gradient.** -/
theorem limit_gain_loss (h : BrownianClocks P N W) (hg : IsSpeed 0 g)
    (hl : SlopeLimit P N W v μ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ z, (evolveAt (N z.2) (W z.2) v t z.1 0 - z.1 0) ∂μ.prod P) +
      (1 - Real.exp (-t)) * |∫ p, grad p 0 ∂μ| ≤ t * g v := by
  have a := limit_loss h hg hl ht (i := 0) (c := 1) (Or.inr rfl)
  have b := limit_loss h hg hl ht (i := 0) (c := -1) (Or.inl rfl)
  have e₁ : ∫ p : Profile ℝ, (p (0+1) - p 0) ∂μ = ∫ p, grad p 0 ∂μ := rfl
  have e₂ : ∫ p : Profile ℝ, (p (0+-1) - p 0) ∂μ = -∫ p, grad p 0 ∂μ := by
    have q := integral_comp_preserving (limit_preserving h hl (-1))
      (F := fun p : Profile ℝ => grad p 0) (limit_gradient h hg hl 0).1.aestronglyMeasurable
    rw [← q,← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [grad, repin, Graphical.shift]
    norm_num
  rw [e₁] at a
  rw [e₂] at b
  rcases abs_cases (∫ p, grad p 0 ∂μ) with ⟨e,-⟩ | ⟨e,-⟩ <;> rw [e] <;> linarith

end Mean

end TetrominoDeposition.Mix.ZeroRays
