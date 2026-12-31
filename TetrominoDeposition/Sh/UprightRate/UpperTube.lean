/-
Le Chen. I5, Chapter 20. Port of SQ1 Q6e, Chapter 20, with moves of reward 3/4. Adapts
Cell/PowerRate{Segments,Round,Boost,Pigeon}.
-/
module

public import TetrominoDeposition.Cell.PowerRateClosure
public import TetrominoDeposition.Sh.UprightRate.DisjointBasic
public import TetrominoDeposition.Sh.UprightRate.UpperWord

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Gain

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

namespace Upper

open Cell Cell.Competition Cell.Extra Function BarTest

variable (d : ℤ) (L : ℕ)

def segSites : List (Letter × ℕ) → Profile ℝ → ℤ → ℕ → List (ℤ × ℕ)
  | [], _, y, J => (List.range (J + 1)).map fun j => (y, j)
  | zj :: W, h, y, J =>
      (((List.range (J + 1)).filter fun j => decide (zj.2 ≤ j)).map fun j => (y, j)) ++
        segSites W h (pathBelow zj.1 ((W.map Prod.fst).foldr readRow h) y) zj.2

/-- A time of a box of the region of the path is at a site of the path in its
segment. -/
lemma tube_segs (k : ℕ) (Q : List (Letter × Time)) (h : Profile ℝ) (y : ℤ) (u₀ : Time) :
    ∀ o ∈ tubeL Q h y u₀, ∀ u : Time, o.2.1 < u → u ≤ o.2.2 →
      (o.1.1, seg k u) ∈ segSites (Q.map fun q => (q.1, seg k q.2)) h y (seg k u₀) := by
  induction Q generalizing y u₀ with
  | nil =>
    intro o ho u _ h2
    simp only [tubeL, cols, List.mem_cons, List.not_mem_nil, or_false] at ho
    simp only [List.map_nil, segSites, List.mem_map, List.mem_range]
    rcases ho with rfl | rfl <;> exact ⟨seg k u, Nat.lt_succ_of_le (seg_mono k h2), rfl⟩
  | cons q Q ih =>
    intro o ho u h1 h2
    have e : (Q.map fun q : Letter × Time => (q.1, seg k q.2)).map Prod.fst = Q.map Prod.fst := by
      rw [List.map_map]
      rfl
    simp only [tubeL, List.mem_append] at ho
    simp only [List.map_cons, segSites, List.mem_append, e]
    rcases ho with ho | ho
    · left
      simp only [cols, List.mem_cons, List.not_mem_nil, or_false] at ho
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      rcases ho with rfl | rfl <;>
        exact ⟨seg k u, ⟨Nat.lt_succ_of_le (seg_mono k h2), seg_mono k h1.le⟩, rfl⟩
    · right
      exact ih _ q.2 o ho u h1 h2

lemma tubeOf_covered {x : ClockField} (hx : Clean x) {k m w : ℕ} (hk : 0 < k) (s : ℕ → ℤ)
    (g : Profile ℝ) (y : ℤ)
    (inside : ∀ p ∈ segSites (wordSeg d L ((m * k : ℕ) : Time) k x) g y
      (seg k ((m * k : ℕ) : Time)), p.1 ∈ Finset.Icc (s p.2 - w) (s p.2 + w)) :
    Covered (tubeOf k m w s) (region d L ((m * k : ℕ) : Time) x g y) := by
  classical
  have gx := keys_timed d L hx ((m * k : ℕ) : Time)
  intro o' ho' u h1 h2
  have ho := List.mem_toFinset.mp ho'
  have hu : 0 < u := lt_of_le_of_lt zero_le h1
  obtain ⟨lo, up⟩ := seg_spec hk hu
  have top : u ≤ ((m * k : ℕ) : Time) :=
    h2.trans (tube_le gx.1 g y (fun q hq => ((gx.2 q).mp hq).2.1.2) o' ho).2
  have hj : seg k u < m := by
    have t' : (u : ℝ) ≤ ((m * k : ℕ) : ℝ) := by exact_mod_cast top
    have : ((seg k u * k : ℕ) : ℝ) < ((m * k : ℕ) : ℝ) := lt_of_lt_of_le lo t'
    exact Nat.lt_of_mul_lt_mul_right (Nat.cast_lt.mp this)
  have hs := inside _ (tube_segs k _ g y _ o' ho u h1 h2)
  refine ⟨(o'.1, ((seg k u * k : ℕ) : Time), (((seg k u + 1) * k : ℕ) : Time)),
    mem_tubeOf.mpr ⟨seg k u, hj, hs, rfl, rfl⟩, rfl, ?_, ?_⟩
  · exact_mod_cast lo
  · exact_mod_cast up

section

variable {W : List (Letter × ℕ)} {J : ℕ}

lemma segSites_top (h : Profile ℝ) (y : ℤ) (hJ : ∀ a ∈ W, a.2 ≤ J) :
    (y, J) ∈ segSites W h y J := by
  cases W with
  | nil => simp [segSites]
  | cons zj W =>
    simp only [segSites, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    exact Or.inl ⟨J, ⟨Nat.lt_succ_self J, hJ zj (by simp)⟩, rfl⟩

lemma segSites_le (sorted : W.Pairwise fun a b => b.2 ≤ a.2) (h : Profile ℝ) (y : ℤ)
    (hJ : ∀ a ∈ W, a.2 ≤ J) : ∀ p ∈ segSites W h y J, p.2 ≤ J := by
  induction W generalizing y J with
  | nil =>
    intro p hp
    simp only [segSites, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    exact Nat.lt_succ_iff.mp hj
  | cons zj W ih =>
    intro p hp
    rw [List.pairwise_cons] at sorted
    simp only [segSites, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hp
    rcases hp with ⟨j, ⟨hj, -⟩, rfl⟩ | hp
    · exact Nat.lt_succ_iff.mp hj
    · exact (ih sorted.2 _ sorted.1 p hp).trans (hJ zj (by simp))

lemma segSites_cov (sorted : W.Pairwise fun a b => b.2 ≤ a.2) (h : Profile ℝ) (y : ℤ) :
    ∀ j ≤ J, ∃ i, (i, j) ∈ segSites W h y J := by
  induction W generalizing y J with
  | nil =>
    intro j hj
    exact ⟨y, by simpa [segSites] using hj⟩
  | cons zj W ih =>
    intro j hj
    rw [List.pairwise_cons] at sorted
    simp only [segSites, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    by_cases c : zj.2 ≤ j
    · exact ⟨y, Or.inl ⟨j, ⟨Nat.lt_succ_of_le hj, c⟩, rfl⟩⟩
    · obtain ⟨i, hi⟩ := ih sorted.2 (J := zj.2) _ j (not_le.mp c).le
      exact ⟨i, Or.inr hi⟩

lemma segSites_adj (h : Profile ℝ) (y : ℤ) :
    ∀ j, 1 ≤ j → j ≤ J → ∃ i i', (i, j) ∈ segSites W h y J ∧ (i', j - 1) ∈ segSites W h y J ∧
      |i - i'| ≤ 1 := by
  induction W generalizing y J with
  | nil =>
    intro j _ hj
    refine ⟨y, y, ?_, ?_, by simp⟩
    · simpa [segSites] using hj
    · simp only [segSites, List.mem_map, List.mem_range]
      exact ⟨j - 1, by omega, rfl⟩
  | cons zj W ih =>
    intro j h1 hj
    simp only [segSites, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    by_cases c : zj.2 < j
    · exact ⟨y, y, Or.inl ⟨j, ⟨Nat.lt_succ_of_le hj, c.le⟩, rfl⟩,
        Or.inl ⟨j - 1, ⟨by omega, by omega⟩, rfl⟩, by simp⟩
    · obtain ⟨i, i', a, b, e⟩ := ih (J := zj.2) _ j h1 (not_lt.mp c)
      exact ⟨i, i', Or.inr a, Or.inr b, e⟩

end

section

def scoreSet (T : Time) (g : Profile ℝ) (y : ℤ) (c : ℝ) : Set ClockField :=
  {x | c ≤ (wordAt d L T x).foldr readRow g y}

lemma scoreSet_meas (T : Time) (g : Profile ℝ) (y : ℤ) (c : ℝ) :
    MeasurableSet (scoreSet d L T g y c) :=
  wordAt_meas d L T (t := {W | c ≤ W.foldr readRow g y}) MeasurableSpace.measurableSet_top

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {N' : Ω' → Counts} {B' : Ω' → Bits}

/-- Adding launches in a region raises the score by lam T/2 with the Poisson
probability, on a measurable set of fields that score c₀ along a path whose
region the boxes cover. -/
theorem boost (h : MarkedClocks α P N B) (h' : MarkedClocks α P' N' B') (lam T : Time)
    {O : Finset Observation} (hO : Proper O) (g : Profile ℝ) (y : ℤ) (c₀ : ℝ)
    {𝒢 : Set ClockField} (h𝒢 : MeasurableSet 𝒢)
    (good : ∀ x ∈ 𝒢, Clean x → c₀ ≤ (wordAt d L T x).foldr readRow g y ∧
      (∀ i ∈ pathSites (wordAt d L T x) g y, i ∈ Finset.Ico d (d + L)) ∧
      Covered O (region d L T x g y)) :
    P {ω | clocksOf N B ω ∈ 𝒢} * (1 - ENNReal.ofReal (Real.exp (-((lam : ℝ) * T / 8)))) ≤
      (P.prod P') {z | fieldOf (N z.1) (B z.1) + added lam O (fieldOf (N' z.2) (B' z.2)) ∈
        scoreSet d L T g y (c₀ + lam * T / 2)} := by
  set ε := ENNReal.ofReal (Real.exp (-((lam : ℝ) * T / 8)))
  let G : Set Ω := {ω | clocksOf N B ω ∈ 𝒢}
  have hG : MeasurableSet G := clocks_meas h h𝒢
  have mZ : Measurable (fun z : Ω × Ω' => clocksOf N B z.1 + added lam O (clocksOf N' B' z.2)) :=
    ((clocks_meas h).comp measurable_fst).add
      ((added_meas lam O).comp ((clocks_meas h').comp measurable_snd))
  let U : Set (Ω × Ω') := {z | fieldOf (N z.1) (B z.1) +
    added lam O (fieldOf (N' z.2) (B' z.2)) ∈ scoreSet d L T g y (c₀ + lam * T / 2)}
  have hU : MeasurableSet U := mZ (scoreSet_meas d L T g y (c₀ + lam * T / 2))
  have mer := Measure.ae_ae_of_ae_prod (added_merged h h' lam hO)
  have key : ∀ᵐ ω ∂P, G.indicator (fun _ => 1 - ε) ω ≤ P' (Prod.mk ω ⁻¹' U) := by
    filter_upwards [mer, regular_ae h.1] with ω hm hn
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω]
      have cx : Clean (clocksOf N B ω) := clean_field hn (B ω)
      obtain ⟨c1, hin, cov⟩ := good _ hω cx
      let S : Set Ω' := {ω' | (count (region d L T (clocksOf N B ω) g y)
        (added lam O (clocksOf N' B' ω')) : ℝ) ≤ lam * T / 2}
      have low : P' S ≤ ε := path_count_low d L h' lam cx T g y hO cov
      have big : 1 - ε ≤ P' Sᶜ := by
        have t := measure_univ_le_add_compl (μ := P') S
        rw [measure_univ] at t
        refine tsub_le_iff_left.mpr (t.trans ?_)
        gcongr
      refine big.trans (measure_mono_ae (hm.mono fun ω' hM hS => ?_))
      obtain ⟨-, ca0, cs0, ap0⟩ := hM
      have ca : Clean (added lam O (clocksOf N' B' ω')) := ca0
      have cs : Clean (clocksOf N B ω + added lam O (clocksOf N' B' ω')) := cs0
      have ap : ∀ p q v, leftLim (clocksOf N B ω p) v < clocksOf N B ω p v →
          ¬ leftLim (added lam O (clocksOf N' B' ω') q) v <
            added lam O (clocksOf N' B' ω') q v := ap0
      have xm : ∀ p, Monotone (clocksOf N B ω p) := fun p => (cx.2 p.2 p.1).2.1
      have am : ∀ p, Monotone (added lam O (clocksOf N' B' ω') p) :=
        fun p => (ca.2 p.2 p.1).2.1
      have pg := path_gain d L cx ca cs ap T g y hin
      have fe := fold_extras (Competition.marked d L T (clocksOf N B ω)
        (clocksOf N B ω + added lam O (clocksOf N' B' ω'))) g y
      rw [marked_all, marked_kept d L cx cs T fun i e v r => (ring_sum xm am i e v).mpr (Or.inl r)]
        at fe
      have pg' : (count (region d L T (clocksOf N B ω) g y)
          (added lam O (clocksOf N' B' ω')) : ℝ) ≤
          extras (Competition.marked d L T (clocksOf N B ω)
            (clocksOf N B ω + added lam O (clocksOf N' B' ω'))) g y := by
        exact_mod_cast pg
      have hS' : (lam : ℝ) * T / 2 < count (region d L T (clocksOf N B ω) g y)
          (added lam O (clocksOf N' B' ω')) := not_le.mp hS
      show c₀ + lam * T / 2 ≤ (wordAt d L T (clocksOf N B ω +
        added lam O (clocksOf N' B' ω'))).foldr readRow g y
      linarith only [pg', hS', c1, fe]
    · rw [Set.indicator_of_notMem hω]
      exact zero_le
  calc P G * (1 - ε) = ∫⁻ ω, G.indicator (fun _ => 1 - ε) ω ∂P := by
        rw [lintegral_indicator_const hG, mul_comm]
    _ ≤ ∫⁻ ω, P' (Prod.mk ω ⁻¹' U) ∂P := lintegral_mono_ae key
    _ = (P.prod P') U := (Measure.prod_apply hU).symm

/-- With the second moment of the density: the high score has at least this
probability under the old law. -/
theorem boost_sq (h : MarkedClocks α P N B) (h' : MarkedClocks α P' N' B') (lam T : Time)
    {O : Finset Observation} (hO : Proper O) (g : Profile ℝ) (y : ℤ) (c₀ : ℝ)
    {𝒢 : Set ClockField} (h𝒢 : MeasurableSet 𝒢)
    (good : ∀ x ∈ 𝒢, Clean x → c₀ ≤ (wordAt d L T x).foldr readRow g y ∧
      (∀ i ∈ pathSites (wordAt d L T x) g y, i ∈ Finset.Ico d (d + L)) ∧
      Covered O (region d L T x g y)) :
    (P {ω | clocksOf N B ω ∈ 𝒢} *
        (1 - ENNReal.ofReal (Real.exp (-((lam : ℝ) * T / 8))))) ^ 2 ≤
      P {ω | fieldOf (N ω) (B ω) ∈ scoreSet d L T g y (c₀ + lam * T / 2)} *
        ENNReal.ofReal (Real.exp ((lam : ℝ) ^ 2 * size α O)) :=
  (pow_le_pow_left (boost d L h h' lam T hO g y c₀ h𝒢 good) 2).trans
    (added_event h h' lam hO (scoreSet_meas d L T g y (c₀ + lam * T / 2)))

end

def pairs (k m : ℕ) (g : Profile ℝ) (y : ℤ) (x : ClockField) : List (ℤ × ℕ) :=
  segSites (wordSeg d L (horizon k m) k x) g y (seg k (horizon k m))

/-- The fields whose path scores c₀, stays in the box, and moves at most w₀
inside each segment. -/
def confSet (k m w₀ : ℕ) (g : Profile ℝ) (y : ℤ) (c₀ : ℝ) : Set ClockField :=
  {x | c₀ ≤ (wordAt d L (horizon k m) x).foldr readRow g y ∧
    (∀ i ∈ pathSites (wordAt d L (horizon k m) x) g y, i ∈ Finset.Ico d (d + L)) ∧
    ∀ p ∈ pairs d L k m g y x, ∀ p' ∈ pairs d L k m g y x, p.2 = p'.2 → |p.1 - p'.1| ≤ w₀}

/-- The fields whose path scores c₀, stays in the box, and stays within w of
the site s j in each segment j. -/
def tubeSet (k m w : ℕ) (g : Profile ℝ) (y : ℤ) (c₀ : ℝ) (s : ℕ → ℤ) : Set ClockField :=
  {x | c₀ ≤ (wordAt d L (horizon k m) x).foldr readRow g y ∧
    (∀ i ∈ pathSites (wordAt d L (horizon k m) x) g y, i ∈ Finset.Ico d (d + L)) ∧
    ∀ p ∈ pairs d L k m g y x, p.1 ∈ Finset.Icc (s p.2 - w) (s p.2 + w)}

lemma tubeSet_meas (k m w : ℕ) (g : Profile ℝ) (y : ℤ) (c₀ : ℝ) (s : ℕ → ℤ) :
    MeasurableSet (tubeSet d L k m w g y c₀ s) := by
  have e : tubeSet d L k m w g y c₀ s = wordSeg d L (horizon k m) k ⁻¹'
      {W | c₀ ≤ (W.map Prod.fst).foldr readRow g y ∧
        (∀ i ∈ pathSites (W.map Prod.fst) g y, i ∈ Finset.Ico d (d + L)) ∧
        ∀ p ∈ segSites W g y (seg k (horizon k m)), p.1 ∈ Finset.Icc (s p.2 - w) (s p.2 + w)} := by
    ext x
    constructor <;> intro hx <;>
      simpa only [tubeSet, pairs, Set.mem_ofPred_eq, Set.mem_preimage, wordSeg_fst] using hx
  rw [e]
  exact wordSeg_meas d L (horizon k m) k MeasurableSpace.measurableSet_top

/-- A clean field of the first set lies in one of the coded tube sets. -/
lemma conf_sub {x : ClockField} (hx : Clean x) {k m w₀ : ℕ} (hw : 1 ≤ w₀) {g : Profile ℝ}
    {y : ℤ} {c₀ : ℝ} (hx' : x ∈ confSet d L k m w₀ g y c₀) :
    ∃ f : Fin (seg k (horizon k m) + 1) → Fin 9,
      x ∈ tubeSet d L k m (2 * w₀) g y c₀ (decode y w₀ f) := by
  have gx := keys_timed d L hx (horizon k m)
  have sorted : (wordSeg d L (horizon k m) k x).Pairwise fun a b => b.2 ≤ a.2 :=
    List.pairwise_map.mpr (gx.1.imp fun h => seg_mono k h.le)
  have hJ : ∀ a ∈ wordSeg d L (horizon k m) k x, a.2 ≤ seg k (horizon k m) := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact seg_mono k ((gx.2 q).mp hq).2.1.2
  obtain ⟨f, hf⟩ := round_exists hw y (segSites_top g y hJ) (segSites_cov sorted g y)
    (segSites_adj g y) hx'.2.2 (segSites_le sorted g y hJ)
  exact ⟨f, hx'.1, hx'.2.1, hf⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {N' : Ω' → Counts} {B' : Ω' → Bits}

/-- The boost for the confined fields: launches added in the best of the 9^m
tubes raise the score by lam T/2. -/
theorem tube_boost (h : MarkedClocks α P N B) (h' : MarkedClocks α P' N' B') (lam : Time)
    {k m w₀ : ℕ} (hk : 0 < k) (hm : 0 < m) (hw : 1 ≤ w₀) (g : Profile ℝ) (y : ℤ) (c₀ : ℝ) :
    (P {ω | clocksOf N B ω ∈ confSet d L k m w₀ g y c₀} *
        (1 - ENNReal.ofReal (Real.exp (-((lam : ℝ) * horizon k m / 8))))) ^ 2 ≤
      (9 ^ m) ^ 2 * (P {ω | fieldOf (N ω) (B ω) ∈
          scoreSet d L (horizon k m) g y (c₀ + lam * horizon k m / 2)} *
        ENNReal.ofReal (Real.exp ((lam : ℝ) ^ 2 *
          (m * ((2 * ((2 * w₀ : ℕ) : ℝ) + 1) * k))))) := by
  let A : (Fin (seg k (horizon k m) + 1) → Fin 9) → Set Ω := fun f =>
    {ω | clocksOf N B ω ∈ tubeSet d L k m (2 * w₀) g y c₀ (decode y w₀ f)}
  have each : ∀ f, (P (A f) *
      (1 - ENNReal.ofReal (Real.exp (-((lam : ℝ) * horizon k m / 8))))) ^ 2 ≤
      P {ω | fieldOf (N ω) (B ω) ∈
          scoreSet d L (horizon k m) g y (c₀ + lam * horizon k m / 2)} *
        ENNReal.ofReal (Real.exp ((lam : ℝ) ^ 2 *
          (m * ((2 * ((2 * w₀ : ℕ) : ℝ) + 1) * k)))) := by
    intro f
    have key := boost_sq d L h h' lam (horizon k m)
      (tubeOf_proper k m (2 * w₀) (decode y w₀ f)) g y c₀
      (tubeSet_meas d L k m (2 * w₀) g y c₀ (decode y w₀ f))
      (fun x hx cx => ⟨hx.1, hx.2.1, tubeOf_covered d L cx hk _ g y hx.2.2⟩)
    rw [tubeOf_size α hk] at key
    exact key
  have sub : ∀ᵐ ω ∂P, clocksOf N B ω ∈ confSet d L k m w₀ g y c₀ → ω ∈ ⋃ f, A f := by
    filter_upwards [regular_ae h.1] with ω hn hω
    obtain ⟨f, hf⟩ := conf_sub d L (clean_field hn (B ω)) hw hω
    exact Set.mem_iUnion.mpr ⟨f, hf⟩
  have le1 : P {ω | clocksOf N B ω ∈ confSet d L k m w₀ g y c₀} ≤ ∑ f, P (A f) :=
    (measure_mono_ae (μ := P) (s := {ω | clocksOf N B ω ∈ confSet d L k m w₀ g y c₀})
      (t := ⋃ f, A f) sub).trans (measure_iUnion_fintype_le P A)
  obtain ⟨f₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun f => P (A f))
    Finset.univ_nonempty
  have le2 : ∑ f, P (A f) ≤ 9 ^ m * P (A f₀) := by
    calc ∑ f, P (A f) ≤ ∑ _f : Fin (seg k (horizon k m) + 1) → Fin 9, P (A f₀) :=
          Finset.sum_le_sum fun f hf => hmax f hf
      _ = 9 ^ m * P (A f₀) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, seg_mul hk hm, nsmul_eq_mul]
        push_cast
        rfl
  calc (P {ω | clocksOf N B ω ∈ confSet d L k m w₀ g y c₀} *
        (1 - ENNReal.ofReal (Real.exp (-((lam : ℝ) * horizon k m / 8))))) ^ 2
      ≤ (9 ^ m * P (A f₀) *
        (1 - ENNReal.ofReal (Real.exp (-((lam : ℝ) * horizon k m / 8))))) ^ 2 := by
        gcongr
        exact le1.trans le2
    _ = (9 ^ m) ^ 2 * (P (A f₀) *
        (1 - ENNReal.ofReal (Real.exp (-((lam : ℝ) * horizon k m / 8))))) ^ 2 := by
        rw [mul_assoc, mul_pow]
    _ ≤ _ := by
        gcongr
        exact each f₀

/-- Under the law of the clocks the score of the box is at most the height. -/

lemma score_le_flow (h : Clocks P N) (T : Time) (g : Profile ℝ) (y : ℤ) (c : ℝ) :
    P {ω | fieldOf (N ω) full ∈ scoreSet d L T g y c} ≤
      P {ω | c ≤ Sh.run (3/4) (N ω) full 0 g T y} := by
  have sub : ∀ᵐ ω ∂P, fieldOf (N ω) full ∈ scoreSet d L T g y c →
      c ≤ Sh.run (3/4) (N ω) full 0 g T y := by
    filter_upwards [search_event h] with ω hω hs
    have hs' : c ≤ (wordAt d L T (fieldOf (N ω) full)).foldr readRow g y := hs
    rw [wordAt_field d L hω.1.1 full T] at hs'
    obtain ⟨k,hk⟩ := hω.1.2 0 T bot_le y
    let Λ := Finset.Ico d (d+L) ∪ Finset.Icc (y - 4*((k+1:ℕ):ℤ)) (y + 4*((k+1:ℕ):ℤ))
    obtain ⟨J,hJ,_⟩ := schedule_exists hω.1.1 0 T Λ
    rw [readRow_eq] at hs'
    rw [paid_word hω.1 (s:=0) zero_le hJ Finset.subset_union_right hk]
    exact hs'.trans (BK.paid_sub ((boxSched_spec d L hω.1.1 0 T).subword hJ
      Finset.subset_union_left full) g y)
  exact measure_mono_ae (μ := P) (s := {ω | fieldOf (N ω) full ∈ scoreSet d L T g y c})
    (t := {ω | c ≤ Sh.run (3/4) (N ω) full 0 g T y}) sub

end Upper

end TetrominoDeposition.Sh.Upright.Gain
