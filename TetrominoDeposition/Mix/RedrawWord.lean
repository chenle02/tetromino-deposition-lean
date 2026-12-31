/-
Le Chen. Proof of L:mix-redraw, fourth part: on the event that d is the
word of a full path, the clocks alone give the position of the path at each grid age. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RedrawGrid

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell

variable {n : Counts} {w : Noise} {q : ℝ} {a A B s t v : Time} {x y : ℤ} {c d : List ℤ}

lemma trace_prefix (d c : List ℤ) (x : ℤ) {i : ℕ} (hi : i ≤ d.length) :
    tracedSites (d ++ c) x i = tracedSites d x i := by
  induction d generalizing x i with
  | nil =>
    obtain rfl := Nat.le_zero.mp hi
    cases c <;> rfl
  | cons b d ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ (Nat.le_of_succ_le_succ hi)

lemma trace_end (d : List ℤ) (x : ℤ) : tracedSites d x d.length = x + d.sum := by
  induction d generalizing x with
  | nil => simp [tracedSites]
  | cons b d ih => rw [List.length_cons, tracedSites, ih, List.sum_cons, add_assoc]

lemma stair_congr {X X' : ClockField} (hX : ∀ i, X (i,true) = X' (i,true)) {k : ℕ}
    {f f' : ℕ → ℤ} (hf : ∀ i < k, f i = f' i) : stair X s k f t ↔ stair X' s k f' t := by
  induction k generalizing f f' t with
  | zero => simp [stair]
  | succ k ih =>
    simp only [stair]
    refine exists_congr fun q => and_congr (ih fun i hi => hf _ (Nat.succ_lt_succ hi)) ?_
    rw [hf 0 k.succ_pos, hX]

/-- The clocks, read as the sticky stream. -/
def both (n : Counts) : ClockField := fun p => n p.1

lemma both_meas : Measurable both := by unfold both; fun_prop

lemma stair_set (s : Time) (k : ℕ) (f : ℕ → ℤ) (t : Time) :
    MeasurableSet {n | stair (both n) s k f t} := both_meas (stair_meas s k f t)

/-- Every word from x that a path cut at A follows to its end. -/
def fullWord (A B : Time) (x : ℤ) (d : List ℤ) : Set Counts :=
  {n | stair (both n) A d.length (tracedSites d x) B} \
    {n | stair (both n) A (d.length+1) (tracedSites d x) B}

lemma fullWord_meas (A B : Time) (x : ℤ) (d : List ℤ) : MeasurableSet (fullWord A B x d) :=
  (stair_set _ _ _ _).diff (stair_set _ _ _ _)

lemma NoiseRoute.full (hn : regular n) (h : NoiseRoute 0 n w A true B x d y q) :
    n ∈ fullWord A B x d := by
  obtain ⟨-, h1, h2⟩ := (noise_iff_visit hn).mp ⟨y, q, h⟩
  exact ⟨(visit_stair (X := both n) hn d x A B).mp h1,
    fun h3 => h2 ((visit_stop (X := both n) hn d x A B).mpr h3)⟩

open scoped Classical in
/-- The number of steps made by the path with word d down to the age s. -/
def stepsAt (B : Time) (x : ℤ) (d : List ℤ) (n : Counts) (s : Time) : ℕ :=
  ∑ j ∈ Finset.range d.length, if stair (both n) s (j+1) (tracedSites d x) B then 1 else 0

lemma stepsAt_meas (B : Time) (x : ℤ) (d : List ℤ) (s : Time) :
    Measurable fun n => stepsAt B x d n s := by
  classical
  exact Finset.measurable_fun_sum _ fun j _ =>
    Measurable.ite (stair_set _ _ _ _) measurable_const measurable_const

lemma stair_le {X : ClockField} {f : ℕ → ℤ} {k l : ℕ} (hkl : k ≤ l) (h : stair X s l f t) :
    stair X s k f t := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l _ ih => exact ih (stair_drop h)

lemma steps_eq (hn : regular n) (h : NoiseRoute 0 n w s true B x c y q) (hp : c <+: d) :
    stepsAt B x d n s = c.length ∧ tracedSites d x c.length = y := by
  classical
  obtain ⟨r, rfl⟩ := hp
  obtain ⟨h1, h2⟩ := h.full hn
  refine ⟨?_, by rw [trace_prefix _ _ _ le_rfl, trace_end, h.site]⟩
  have key : ∀ j ∈ Finset.range (c ++ r).length,
      (if stair (both n) s (j+1) (tracedSites (c ++ r) x) B then 1 else 0) =
        if j < c.length then 1 else 0 := by
    intro j _
    refine if_congr ⟨fun h => ?_, fun hj => ?_⟩ rfl rfl
    · by_contra hj
      exact h2 ((stair_congr (fun _ => rfl) fun i hi =>
        trace_prefix c r x (Nat.le_of_lt_succ hi)).mp (stair_le (by omega) h))
    · exact (stair_congr (fun _ => rfl) fun i hi => trace_prefix c r x (by omega)).mpr
        (stair_le hj h1)
  rw [stepsAt, Finset.sum_congr rfl key, Finset.sum_boole, Nat.cast_id]
  have : (Finset.range (c ++ r).length).filter (· < c.length) = Finset.range c.length := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, List.length_append]; omega
  rw [this, Finset.card_range]

/-- Along the grid the clocks track every path whose word starts d. -/
lemma tracks_path (hn : regular n) (h : NoiseRoute 0 n w v true B x c y q) (hp : c <+: d)
    (g : ℕ → Time) {i : ℕ} (hi : v ≤ g i) :
    tracks n w true B x c g (fun i => stepsAt B x d n (g i))
      (fun i => tracedSites d x (stepsAt B x d n (g i))) 0 i := by
  obtain ⟨c', y', q', h', hp'⟩ := h.restrict hi
  obtain ⟨h1, h2⟩ := steps_eq hn h' (hp'.trans hp)
  exact ⟨c', y', q', h', hp', by simpa using h1, by simpa only [h1] using h2⟩

/-- Every path is the start of a full path. -/
lemma NoiseRoute.extend (hn : regular n) (hAv : A ≤ v) (hvB : v ≤ B)
    (h : NoiseRoute 0 n w v true B x c y q) :
    ∃ d y' q', NoiseRoute 0 n w A true B x d y' q' ∧ c <+: d := by
  obtain ⟨m, q', h'⟩ := stay_path hn w A y true v
  exact ⟨_, _, _, h.join (show v ≤ B from hvB) hAv h', List.prefix_append _ _⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma fullWord_mass (h : RateOne P N) (hAB : A ≤ B) (x : ℤ) (d : List ℤ) :
    P (N ⁻¹' fullWord A B x d) = poissonMeasure (B - A) {d.length} := by
  have h1 := finished_mass (all_marked h) hAB x d.length d
  have h2 : N ⁻¹' fullWord A B x d =ᵐ[P]
      finished N (fun _ => allSticky) A B x d.length d := by
    filter_upwards [regular_ae h] with ω hn
    have hX (i : ℤ) : both (N ω) (i,true) = clocksOf N (fun _ => allSticky) ω (i,true) :=
      (congrFun (stream_all hn) i).symm
    exact and_congr (stair_congr hX fun _ _ => rfl)
      (not_congr (stair_congr hX fun _ _ => rfl))
  have h3 : fraction 1 * (B - A) = B - A := by
    rw [show fraction 1 = 1 from rfl, one_mul]
  rw [measure_congr h2, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [h3] at h1
  exact h1

end TetrominoDeposition.Mix
