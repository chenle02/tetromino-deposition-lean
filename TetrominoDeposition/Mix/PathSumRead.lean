/-
Le Chen. Proof of `PathSum`, step 3: for one word, the set of clocks on which it is a path, and
the noise it collects, as a limit of measurable functions of clocks, noise and age.
On fixed clocks the pieces of the path form a partition of the time interval.
-/
module

public import TetrominoDeposition.Mix.PathSumCount
public import TetrominoDeposition.Graphical.Arrivals
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical

variable {n : Counts} {w : Noise} {r : ℝ} {a s t : Time} {x : ℤ} {l : List ℤ}

/-- Clocks n and age s with a ring at x between a and s. The horizon t indexes the rings. -/
def hasRing (a t : Time) (x : ℤ) : Set (Counts × Time) :=
  {p | ∃ i, i < p.1 x t ∧ a < arrival p.1 x t i ∧ arrival p.1 x t i < p.2}

/-- The last of these rings. -/
def lastRing (a t : Time) (x : ℤ) (p : Counts × Time) : Time :=
  open Classical in
  ⨆ i, if i < p.1 x t ∧ a < arrival p.1 x t i ∧ arrival p.1 x t i < p.2
    then arrival p.1 x t i else 0

lemma index_meas (a t : Time) (x : ℤ) (i : ℕ) : MeasurableSet
    {p : Counts × Time | i < p.1 x t ∧ a < arrival p.1 x t i ∧ arrival p.1 x t i < p.2} := by
  have h1 : Measurable fun p : Counts × Time => p.1 x t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply x).comp measurable_fst)
  have h2 : Measurable fun p : Counts × Time => arrival p.1 x t i :=
    (measurable_arrival x t i).comp measurable_fst
  exact (measurableSet_lt measurable_const h1).inter
    ((measurableSet_lt measurable_const h2).inter (measurableSet_lt h2 measurable_snd))

lemma hasRing_meas (a t : Time) (x : ℤ) : MeasurableSet (hasRing a t x) := by
  have : hasRing a t x = ⋃ i, {p : Counts × Time |
      i < p.1 x t ∧ a < arrival p.1 x t i ∧ arrival p.1 x t i < p.2} := by
    ext p; simp [hasRing]
  rw [this]
  exact MeasurableSet.iUnion fun i => index_meas a t x i

lemma lastRing_meas (a t : Time) (x : ℤ) : Measurable (lastRing a t x) := by
  classical
  unfold lastRing
  exact Measurable.iSup fun i => Measurable.ite (index_meas a t x i)
    ((measurable_arrival x t i).comp measurable_fst) measurable_const

lemma hasRing_iff (hn : regular n) (hs : s ≤ t) :
    (n,s) ∈ hasRing a t x ↔ ∃ u ∈ Ioo a s, ring n x u := by
  constructor
  · rintro ⟨i,hi,h1,h2⟩
    exact ⟨_,⟨h1,h2⟩,(arrival_spec hn hi).1⟩
  · rintro ⟨u,hu,hr⟩
    obtain ⟨hi,he⟩ := arrival_of_ring hn hr (hu.2.le.trans hs)
    exact ⟨_,hi,by rw [he]; exact hu.1,by rw [he]; exact hu.2⟩

lemma lastRing_eq (hn : regular n) (hs : s ≤ t) {u : Time} (hu : u ∈ Ioo a s)
    (hr : ring n x u) (hm : ∀ v ∈ Ioo a s, ring n x v → v ≤ u) : lastRing a t x (n,s) = u := by
  classical
  have hle (i : ℕ) : (if i < n x t ∧ a < arrival n x t i ∧ arrival n x t i < s
      then arrival n x t i else 0) ≤ u := by
    split
    · rename_i h
      exact hm _ h.2 (arrival_spec hn h.1).1
    · exact bot_le
  refine le_antisymm (ciSup_le hle) ?_
  obtain ⟨hi,he⟩ := arrival_of_ring hn hr (hu.2.le.trans hs)
  refine le_trans ?_ (le_ciSup (f := fun i => if i < n x t ∧ a < arrival n x t i ∧
    arrival n x t i < s then arrival n x t i else 0) ⟨u,forall_mem_range.mpr hle⟩
    (leftLim (n x) u))
  simp only [he]
  rw [ite_eq_left ⟨hi,hu⟩]

lemma lastRing_spec (hn : regular n) (hs : s ≤ t) (h : (n,s) ∈ hasRing a t x) :
    lastRing a t x (n,s) ∈ Ioo a s ∧ ring n x (lastRing a t x (n,s)) ∧
      ∀ v ∈ Ioo a s, ring n x v → v ≤ lastRing a t x (n,s) := by
  obtain ⟨u₀,hu₀,hr₀⟩ := (hasRing_iff hn hs).mp h
  have hf : {v | v ∈ Ioo a s ∧ ring n x v}.Finite :=
    ((hn x).2.2.2.1 t).subset fun v hv => ⟨hv.1.2.le.trans hs,hv.2⟩
  obtain ⟨u,⟨hu,hr⟩,hm⟩ := exists_max_image _ id hf ⟨u₀,hu₀,hr₀⟩
  rw [lastRing_eq hn hs hu hr fun v hv hr' => hm v ⟨hv,hr'⟩]
  exact ⟨hu,hr,fun v hv hr' => hm v ⟨hv,hr'⟩⟩

/-- Clocks and age from which the word l is a path down to a. -/
def walked (a t : Time) : List ℤ → ℤ → Set (Counts × Time)
  | [], x => (hasRing a t x)ᶜ
  | c :: l, x => {p | p ∈ hasRing a t x ∧ (c = -1 ∨ c = 0 ∨ c = 1) ∧
      (p.1,lastRing a t x p) ∈ walked a t l (x+c)}

lemma walked_meas (a t : Time) (l : List ℤ) (x : ℤ) : MeasurableSet (walked a t l x) := by
  induction l generalizing x with
  | nil => exact (hasRing_meas a t x).compl
  | cons c l ih =>
    exact (hasRing_meas a t x).inter ((MeasurableSet.const _).inter
      ((measurable_fst.prodMk (lastRing_meas a t x)) (ih (x+c))))

/-- The noise along the word, with f read at the upper end and g at the ring below. -/
def collect (f g : (Time → ℝ) → Time → ℝ) (a t : Time) :
    List ℤ → ℤ → Counts → Noise → Time → ℝ
  | [], x, _, w, s => f (w x) s - w x a
  | c :: l, x, n, w, s => f (w x) s - g (w x) (lastRing a t x (n,s)) +
      collect f g a t l (x+c) n w (lastRing a t x (n,s))

/-- Read the path itself. -/
def readAt (f : Time → ℝ) (s : Time) : ℝ := f s

lemma walked_route (r : ℝ) (w : Noise) (hn : regular n) (hs : s ≤ t)
    (h : (n,s) ∈ walked a t l x) :
    NoiseRoute r n w a false s x l (x + l.sum)
      (collect leftLim readAt a t l x n w s + r * l.count 0) := by
  induction l generalizing x s with
  | nil =>
    have := NoiseRoute.stop (r := r) (w := w) (e := false) (t := s) (x := x) (a := a) (n := n)
      fun v hv hr => h ((hasRing_iff hn hs).mpr ⟨v,by simpa [window] using hv,hr⟩)
    simpa [collect, topValue] using this
  | cons c l ih =>
    obtain ⟨h1,hc,h2⟩ := h
    obtain ⟨hu,hr,hm⟩ := lastRing_spec hn hs h1
    have := NoiseRoute.step (r := r) (w := w) (e := false) (by rwa [window_false]) hr
      (by rwa [window_false]) hc (ih (hu.2.le.trans hs) h2)
    convert this using 1
    · rw [List.sum_cons]; ring
    · simp only [collect, readAt, topValue, Bool.false_eq_true, ite_false, List.count_cons]
      by_cases hz : c = 0
      · simp [hz]; ring
      · simp [hz]; ring

lemma route_walked {y : ℤ} {q : ℝ} (hn : regular n) (hs : s ≤ t)
    (h : NoiseRoute r n w a false s x l y q) : (n,s) ∈ walked a t l x := by
  induction l generalizing x s q with
  | nil =>
    cases h with
    | stop no =>
      intro h
      obtain ⟨u,hu,hr⟩ := (hasRing_iff hn hs).mp h
      exact no u (by rwa [window_false]) hr
  | cons c l ih =>
    cases h with
    | step hu hr hm hc tail =>
      rw [window_false] at hu hm
      refine ⟨(hasRing_iff hn hs).mpr ⟨_,hu,hr⟩,hc,?_⟩
      change (n,lastRing a t x (n,s)) ∈ _
      rw [lastRing_eq hn hs hu hr hm]
      exact ih (hu.2.le.trans hs) tail

/-- On fixed clocks the pieces are the steps of one partition of (a,s], one site per step. -/
lemma collect_tiles (hn : regular n) (has : a ≤ s) (hs : s ≤ t) (h : (n,s) ∈ walked a t l x) :
    ∃ (K : ℕ) (τ : ℕ → Time) (i : ℕ → ℤ), Monotone τ ∧ τ 0 = a ∧ τ K = s ∧
      ∀ w : Noise, collect readAt readAt a t l x n w s =
        ∑ m ∈ Finset.range K, (w (i m) (τ (m+1)) - w (i m) (τ m)) := by
  induction l generalizing x s with
  | nil =>
    refine ⟨1,fun m => if m = 0 then a else s,fun _ => x,?_,by simp,by simp,fun w => ?_⟩
    · refine monotone_nat_of_le_succ fun m => ?_
      by_cases hm : m = 0 <;> simp [hm, has]
    · simp [collect, readAt]
  | cons c l ih =>
    obtain ⟨h1,-,h2⟩ := h
    obtain ⟨hu,-,-⟩ := lastRing_spec hn hs h1
    obtain ⟨K,τ,i,hτ,h0,hK,hw⟩ := ih hu.1.le (hu.2.le.trans hs) h2
    refine ⟨K+1,fun m => if m ≤ K then τ m else s,fun m => if m < K then i m else x,
      ?_,by simp [h0],by simp,fun w => ?_⟩
    · refine monotone_nat_of_le_succ fun m => ?_
      rcases lt_trichotomy m K with hm | rfl | hm
      · simpa [hm.le, Nat.succ_le_of_lt hm] using hτ m.le_succ
      · simpa [hK] using hu.2.le
      · simp [hm.not_ge, (hm.trans m.lt_succ_self).not_ge]
    · rw [Finset.sum_range_succ, collect]
      dsimp only at hw ⊢
      rw [hw w, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hm := Finset.mem_range.mp hm
        simp [hm, hm.le, Nat.succ_le_of_lt hm]
      · simp [readAt, hK]

/-- The grid point of mesh 1/(m+1) just below s, and the one just above. -/
def gridDown (m : ℕ) (s : Time) : Time := ((⌈((m : ℝ≥0)+1) * s⌉₊ - 1 : ℕ) : ℝ≥0) / (m+1)
def gridUp (m : ℕ) (s : Time) : Time := ((⌊((m : ℝ≥0)+1) * s⌋₊ + 1 : ℕ) : ℝ≥0) / (m+1)

lemma mesh_tendsto : Tendsto (fun m : ℕ => 1 / ((m : ℝ)+1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma gridDown_tendsto (hs : 0 < s) : Tendsto (fun m => gridDown m s) atTop (𝓝[<] s) := by
  have key (m : ℕ) : (gridDown m s : ℝ) < s ∧ (s : ℝ) - 1 / ((m : ℝ)+1) ≤ gridDown m s := by
    have hm : (0 : ℝ) < (m : ℝ)+1 := by positivity
    have hp : 0 < ((m : ℝ≥0)+1) * s := by positivity
    have h1 := Nat.ceil_lt_add_one hp.le
    have h2 := Nat.le_ceil (((m : ℝ≥0)+1) * s)
    have h3 : 1 ≤ ⌈((m : ℝ≥0)+1) * s⌉₊ := Nat.one_le_ceil_iff.mpr hp
    have h1 : ((⌈((m : ℝ≥0)+1) * s⌉₊ : ℕ) : ℝ) < ((m : ℝ)+1) * s + 1 := by exact_mod_cast h1
    have h2 : ((m : ℝ)+1) * s ≤ ((⌈((m : ℝ≥0)+1) * s⌉₊ : ℕ) : ℝ) := by exact_mod_cast h2
    have he : (gridDown m s : ℝ) = (((⌈((m : ℝ≥0)+1) * s⌉₊ : ℕ) : ℝ) - 1) / ((m : ℝ)+1) := by
      rw [gridDown, NNReal.coe_div, NNReal.coe_natCast, Nat.cast_sub h3]
      push_cast
      rfl
    rw [he]
    constructor
    · rw [div_lt_iff₀ hm]; linarith
    · rw [le_div_iff₀ hm, sub_mul, one_div_mul_cancel hm.ne']; linarith
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun m => (key m).1⟩
  rw [← NNReal.tendsto_coe]
  have h := (tendsto_const_nhds (x := (s : ℝ))).sub mesh_tendsto
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun m => (key m).2) fun m => (key m).1.le

lemma gridUp_tendsto (s : Time) : Tendsto (fun m => gridUp m s) atTop (𝓝[>] s) := by
  have key (m : ℕ) : (s : ℝ) < gridUp m s ∧ (gridUp m s : ℝ) ≤ s + 1 / ((m : ℝ)+1) := by
    have hm : (0 : ℝ) < (m : ℝ)+1 := by positivity
    have h1 := Nat.lt_floor_add_one (((m : ℝ≥0)+1) * s)
    have h2 := Nat.floor_le (bot_le : 0 ≤ ((m : ℝ≥0)+1) * s)
    have h1 : ((m : ℝ)+1) * s < ((⌊((m : ℝ≥0)+1) * s⌋₊ : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    have h2 : ((⌊((m : ℝ≥0)+1) * s⌋₊ : ℕ) : ℝ) ≤ ((m : ℝ)+1) * s := by exact_mod_cast h2
    have he : (gridUp m s : ℝ) = (((⌊((m : ℝ≥0)+1) * s⌋₊ : ℕ) : ℝ) + 1) / ((m : ℝ)+1) := by
      rw [gridUp, NNReal.coe_div, NNReal.coe_natCast]
      push_cast
      rfl
    rw [he]
    constructor
    · rw [lt_div_iff₀ hm]; linarith
    · rw [div_le_iff₀ hm, add_mul (s : ℝ), one_div_mul_cancel hm.ne']; linarith
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun m => (key m).1⟩
  rw [← NNReal.tendsto_coe]
  have h := (tendsto_const_nhds (x := (s : ℝ))).add mesh_tendsto
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun m => (key m).1.le) fun m => (key m).2

def lower (m : ℕ) (f : Time → ℝ) (s : Time) : ℝ := f (gridDown m s)
def upper (m : ℕ) (f : Time → ℝ) (s : Time) : ℝ := f (gridUp m s)

lemma lower_tendsto {f : Time → ℝ} (hf : IsCadlag f) (s : Time) :
    Tendsto (fun m => lower m f s) atTop (𝓝 (leftLim f s)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [leftLim_eq_of_isBot (f := f) (a := (0 : Time)) fun _ => bot_le]
    have : (fun m => lower m f 0) = fun _ => f 0 := by funext m; simp [lower, gridDown]
    rw [this]
    exact tendsto_const_nhds
  · exact (hf.tendsto_nhdsLT_leftLim s).comp (gridDown_tendsto (pos_iff_ne_zero.mpr hs))

lemma upper_tendsto {f : Time → ℝ} (hf : IsCadlag f) (s : Time) :
    Tendsto (fun m => upper m f s) atTop (𝓝 (readAt f s)) :=
  (hf.isRightContinuous s).tendsto.comp (gridUp_tendsto s)

lemma collect_tendsto (hw : ∀ i, IsCadlag (w i)) (a t : Time) (l : List ℤ) (x : ℤ)
    (n : Counts) (s : Time) :
    Tendsto (fun m => collect (lower m) (upper m) a t l x n w s) atTop
      (𝓝 (collect leftLim readAt a t l x n w s)) := by
  induction l generalizing x s with
  | nil => exact (lower_tendsto (hw x) s).sub_const _
  | cons c l ih =>
    exact ((lower_tendsto (hw x) s).sub (upper_tendsto (hw x) _)).add (ih (x+c) _)

/-- A noise read at a time that takes countably many values. -/
lemma grid_read (m : ℕ) {κ : Time → ℕ} (hκ : Measurable κ) (x : ℤ) :
    Measurable fun p : Noise × Time => p.1 x ((κ p.2 : ℝ≥0) / (m+1)) := by
  have h : Measurable fun q : Noise × ℕ => q.1 x ((q.2 : ℝ≥0) / (m+1)) :=
    measurable_from_prod_countable_left fun k => by
      change Measurable fun f : Noise => f x ((k : ℝ≥0) / (m+1))
      exact (measurable_pi_apply ((k : ℝ≥0) / (m+1))).comp (measurable_pi_apply x)
  exact h.comp (measurable_fst.prodMk (hκ.comp measurable_snd))

lemma lower_meas (m : ℕ) (x : ℤ) : Measurable fun p : Noise × Time => lower m (p.1 x) p.2 :=
  grid_read m (κ := fun s => ⌈((m : ℝ≥0)+1) * s⌉₊ - 1)
    ((measurable_of_countable fun k : ℕ => k - 1).comp
      (Nat.measurable_ceil.comp (measurable_id.const_mul _))) x

lemma upper_meas (m : ℕ) (x : ℤ) : Measurable fun p : Noise × Time => upper m (p.1 x) p.2 :=
  grid_read m (κ := fun s => ⌊((m : ℝ≥0)+1) * s⌋₊ + 1)
    ((measurable_of_countable fun k : ℕ => k + 1).comp
      (Nat.measurable_floor.comp (measurable_id.const_mul _))) x

lemma collect_meas (m : ℕ) (a t : Time) (l : List ℤ) (x : ℤ) :
    Measurable fun p : Counts × Noise × Time =>
      collect (lower m) (upper m) a t l x p.1 p.2.1 p.2.2 := by
  have h1 (x : ℤ) : Measurable fun p : Counts × Noise × Time => lower m (p.2.1 x) p.2.2 :=
    (lower_meas m x).comp measurable_snd
  induction l generalizing x with
  | nil =>
    exact (h1 x).sub ((measurable_pi_apply a).comp ((measurable_pi_apply x).comp
      (measurable_fst.comp measurable_snd)))
  | cons c l ih =>
    have hu : Measurable fun p : Counts × Noise × Time => lastRing a t x (p.1,p.2.2) :=
      (lastRing_meas a t x).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have h2 : Measurable fun p : Counts × Noise × Time =>
        upper m (p.2.1 x) (lastRing a t x (p.1,p.2.2)) :=
      (upper_meas m x).comp ((measurable_fst.comp measurable_snd).prodMk hu)
    exact ((h1 x).sub h2).add ((ih (x+c)).comp
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hu)))

end TetrominoDeposition.Mix
