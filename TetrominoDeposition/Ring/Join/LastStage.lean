/-
Le Chen. Joins, stage J2 step 5: the last stage. Book, Chapter 16 ("Walk towards the endpoint
at successive E opportunities and stay on arrival. The probability of failure is at most
Ce^{-ch} by the Poisson count, and the cost is at most vh on success").

The greedy route (`greedy_route`, `stair_greedy_top`) starts at
time zero; the last stage starts at the deterministic time a = s. It is moved there
by restarting the clock field at a (`freshRegions`: same law) and the routes by
`resume_routes`.
-/
module

public import TetrominoDeposition.Ring.Join.OnePair
public import TetrominoDeposition.Ages.NoiseRoute
public import TetrominoDeposition.Cell.OutwardLaw
public import TetrominoDeposition.Cell.FreshClosure
public import TetrominoDeposition.Cell.MovedRoute
public import TetrominoDeposition.Cell.StreamsClosure
public import TetrominoDeposition.Cell.TrialEquality
public import TetrominoDeposition.Cell.ElapsedRings

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat

universe w

namespace TetrominoDeposition.Ring.Join

/-- The Poisson lower tail by the exponential moment at θ = −1:
Po(r){n ≤ k} ≤ e^{k − r(1 − 1/e)}. -/
lemma poisson_lower_exp (r : ℝ≥0) (k : ℕ) :
    (poissonMeasure r).real {n | n ≤ k} ≤ exp (k - r * (1 - exp (-1))) := by
  have hset : {n : ℕ | n ≤ k} = ↑(Finset.range (k + 1)) := by
    ext n; simp
  rw [hset, ← sum_measureReal_singleton]
  simp only [poissonMeasure_real_singleton]
  have he : 0 < exp (-1 : ℝ) := exp_pos _
  -- each term gains the factor e^{k − n} ≥ 1
  have hterm : ∀ n ∈ Finset.range (k + 1), exp (-(r:ℝ)) * (r:ℝ) ^ n / n ! ≤
      exp k * exp (-(r:ℝ)) * ((r:ℝ) * exp (-1)) ^ n / n ! := by
    intro n hn
    have hnk : (n:ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have h1 : 1 ≤ exp (k:ℝ) * exp (-1) ^ n := by
      rw [← exp_natCast_mul, ← exp_add]; exact one_le_exp (by linarith)
    rw [mul_pow, div_le_div_iff_of_pos_right (by positivity)]
    calc exp (-(r:ℝ)) * (r:ℝ) ^ n = exp (-(r:ℝ)) * (r:ℝ) ^ n * 1 := (mul_one _).symm
      _ ≤ exp (-(r:ℝ)) * (r:ℝ) ^ n * (exp (k:ℝ) * exp (-1) ^ n) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  have hs := Real.sum_le_exp_of_nonneg (by positivity : (0:ℝ) ≤ r * exp (-1)) (k + 1)
  calc ∑ n ∈ Finset.range (k + 1), exp k * exp (-(r:ℝ)) * ((r:ℝ) * exp (-1)) ^ n / n !
      = exp k * exp (-(r:ℝ)) * ∑ n ∈ Finset.range (k + 1), ((r:ℝ) * exp (-1)) ^ n / n ! := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ exp k * exp (-(r:ℝ)) * exp (r * exp (-1)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = exp (k - r * (1 - exp (-1))) := by rw [← exp_add, ← exp_add]; ring_nf

/-- The Poisson lower tail at half the mean: Po(r){n ≤ k} ≤ e^{−r/8} for k ≤ r/2
(1/2 − 1/e ≥ 1/8). -/
lemma poisson_lower (r : ℝ≥0) (k : ℕ) (hk : (k:ℝ) ≤ r / 2) :
    (poissonMeasure r).real {n | n ≤ k} ≤ exp (-(r / 8)) := by
  refine (poisson_lower_exp r k).trans (exp_le_exp.mpr ?_)
  have he : exp (-1 : ℝ) ≤ 3 / 8 := by
    have h4 := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h4
    rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]; linarith
  have hr : (0:ℝ) ≤ r := r.coe_nonneg
  nlinarith

/-- Union over the start sites of the last stage. The walk ends the stages at a site
X within ρ of the target y; whatever the law of X, the event that the last stage
then fails from X has measure at most (2ρ + 1) times the largest failure measure
from a fixed site. Outer-measure subadditivity only (point 3). -/
lemma sites_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℤ)
    (A : ℤ → Set Ω) (y : ℤ) {ρ : ℝ} (hρ : 0 ≤ ρ) (ε : ℝ≥0∞)
    (hA : ∀ z : ℤ, |(z:ℝ) - y| ≤ ρ → μ (A z) ≤ ε) :
    μ {ω | |(X ω : ℝ) - y| ≤ ρ ∧ ω ∈ A (X ω)} ≤ ENNReal.ofReal (2 * ρ + 1) * ε := by
  set S := Finset.Icc (y - ⌊ρ⌋) (y + ⌊ρ⌋)
  have hmem : ∀ z : ℤ, |(z:ℝ) - y| ≤ ρ → z ∈ S := by
    intro z hz
    rw [abs_le] at hz
    simp only [S, Finset.mem_Icc]
    constructor
    · have : ((y - z : ℤ) : ℝ) ≤ ρ := by push_cast; linarith
      have := Int.le_floor.mpr this; linarith
    · have : ((z - y : ℤ) : ℝ) ≤ ρ := by push_cast; linarith
      have := Int.le_floor.mpr this; linarith
  have hsub : {ω | |(X ω : ℝ) - y| ≤ ρ ∧ ω ∈ A (X ω)} ⊆ ⋃ z ∈ S.filter
      (fun z : ℤ => |(z:ℝ) - y| ≤ ρ), A z := by
    intro ω ⟨h1, h2⟩
    exact mem_biUnion (Finset.mem_filter.mpr ⟨hmem _ h1, h1⟩) h2
  calc _ ≤ ∑ z ∈ S.filter (fun z : ℤ => |(z:ℝ) - y| ≤ ρ), μ (A z) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _z ∈ S.filter (fun z : ℤ => |(z:ℝ) - y| ≤ ρ), ε :=
        Finset.sum_le_sum fun z hz => hA z (Finset.mem_filter.mp hz).2
    _ ≤ ∑ _z ∈ S, ε := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = (S.card : ℝ≥0∞) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (2 * ρ + 1) * ε := by
        gcongr
        have hc : (S.card : ℝ) = 2 * ⌊ρ⌋ + 1 := by
          simp only [S, Int.card_Icc]
          have h0 : 0 ≤ ⌊ρ⌋ := Int.floor_nonneg.mpr hρ
          rw [show y + ⌊ρ⌋ + 1 - (y - ⌊ρ⌋) = 2 * ⌊ρ⌋ + 1 by ring, ← Int.cast_natCast,
            Int.toNat_of_nonneg (by omega)]
          push_cast; ring
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (by rw [hc]; linarith [Int.floor_le ρ])

section Restart

open Graphical Cell Ages.Noise

/-- The bits read after the cut a: arrival k of site i after a is arrival
n i a + k overall. With `elapsed a n` they form the record restarted at a. -/
def resumeBits (a : Time) (n : Counts) (b : Bits) : Bits := fun p => b (p.1, n p.1 a + p.2)

lemma hits_add (g : ℕ → Bool) (l k m : ℕ) : hits g l (k + m) = hits g l k + hits g (l + k) m := by
  induction m with
  | zero => simp [hits]
  | succ m ih =>
    unfold hits at ih ⊢
    rw [← add_assoc, Finset.range_add_one, Finset.range_add_one, Finset.filter_insert,
      Finset.filter_insert]
    by_cases hc : g (l + (k + m)) = true
    · have hc' : g (l + k + m) = true := by rwa [add_assoc]
      simp only [hc, hc', ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp), ih]
      ring
    · have hc' : ¬ g (l + k + m) = true := by rwa [add_assoc]
      simp only [hc, hc', Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- The sticky stream of the restarted record is the restarted sticky stream. -/
lemma stream_resume {n : Counts} (b : Bits) {a : Time} {i : ℤ} (hm : Monotone (n i)) (t : Time) :
    stream true (elapsed a n) (resumeBits a n b) i t = stream true n b i (a + t) - stream true n b i a := by
  simp only [stream, ite_true, splitAt, splitCount, elapsed, resumeBits]
  have hle : n i a ≤ n i (a + t) := hm le_self_add
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, Nat.add_sub_cancel_left, hits_add, Nat.add_sub_cancel_left]
  simp [hits, zero_add]

lemma field_resume {n : Counts} (b : Bits) (a : Time) (hn : regular n) (j : ℤ) :
    restart (fun _ => a) (fieldOf n b) (j, true) = stream true (elapsed a n) (resumeBits a n b) j := by
  funext t
  rw [stream_resume b (hn j).2.1 t]
  rfl

/-- The last stage from a fixed site, deterministic part. A staircase of sticky
arrivals of the clocks restarted at a, along the path f from the output f 0 at a + h
to the input f m, gives a route over (a, a+h] of weight ≥ 0, i.e. cost ≤ v h. -/
lemma last_route {n : Counts} {b : Bits} (hn : good n) {a h : Time} (hh : 0 < h)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {f : ℕ → ℤ} (hf : ∀ j, f (j+1) = f j + σ) {m : ℕ}
    (hs : stair (restart (fun _ => a) (fieldOf n b)) 0 m f h) (hq : ¬ ring n (f 0) (a + h)) :
    ∃ cs q, Route n (marks b) a (f 0) (Ioc a (a + h)) cs (f m) q ∧ 0 ≤ q := by
  have hreg : regular n := hn.1
  set n' := elapsed a n
  set b' := resumeBits a n b
  have hreg' : regular n' := elapsed_regular hreg a
  have hd := decomposition n' hreg' b'
  have he : regular (stream true n' b') := (hd.2 true).1
  have hq' : ¬ ring (stream true n' b') (f 0) h := by
    rw [(hd.2 true).2, elapsed_ring hreg hh]
    exact fun h' => hq h'.1
  have htop := stair_greedy_top (x := restart (fun _ => a) (fieldOf n b))
    (fun j => field_resume b a hreg j) he hh hq' hs
  obtain ⟨cs, q, hR, hq0⟩ := greedy_route (b := b') hreg' hσ m f h (Ioc 0 h) hf htop le_rfl
    subset_rfl (fun t ht => fun u hu => ⟨hu.1, hu.2.le.trans ht.2⟩) Ioo_subset_Ioc_self
  have hRR := ((resume_routes hn a (marks b)).2 ⟨(0, h), zero_le⟩ (f 0) cs (f m) q).mp hR
  simp only [add_zero] at hRR
  exact ⟨cs, q, hRR, le_trans (Nat.cast_nonneg _) hq0⟩

/-- The path from the output x to the input y, one site per move. -/
def stepTo (x y : ℤ) : ℕ → ℤ := fun j => x + (if x ≤ y then 1 else -1) * j

lemma stepTo_succ (x y : ℤ) (j : ℕ) :
    stepTo x y (j+1) = stepTo x y j + (if x ≤ y then 1 else -1) := by
  simp only [stepTo, Nat.cast_add, Nat.cast_one]; ring

lemma stepTo_end (x y : ℤ) : stepTo x y (y - x).natAbs = y := by
  unfold stepTo
  split_ifs with h
  · rw [one_mul, Int.natCast_natAbs, abs_of_nonneg (by omega)]; ring
  · rw [Int.natCast_natAbs, abs_of_neg (by omega)]; ring

/-- J2 step 5, one fixed pair. Over a deterministic interval (a, a+h], from the
output x at a + h to the input y at a with |y − x| ≤ fraction α · h / 2: except with
probability ≤ e^{−fraction α · h / 8}, there is a route of weight ≥ 0 (cost ≤ v h).
Walk at successive E opportunities (`last_route`); the staircase has the mass of the
Poisson outward reach (`stair_mass`, `reaches_right_ae`, `outward_law`), also for
the clocks restarted at a (`freshRegions`). -/
lemma last_fail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} (h : MarkedClocks α P N M)
    (a : Time) {hh : Time} (hh0 : 0 < hh) (x y : ℤ)
    (hd : |(y : ℝ) - x| ≤ (fraction α * hh : ℝ≥0) / 2) :
    P {ω | ¬ ∃ cs q, Route (N ω) (marks (M ω)) a x (Ioc a (a + hh)) cs y q ∧ 0 ≤ q} ≤
      ENNReal.ofReal (exp (-((fraction α * hh : ℝ≥0) / 8))) := by
  set m := (y - x).natAbs
  set f := stepTo x y
  set X := clocksOf N M
  set S := {z : ClockField | stair z 0 m f hh}
  have hS : MeasurableSet S := stair_meas 0 m f hh
  -- almost surely the failure event lies outside the restarted staircase
  have hquiet := (independentStreams.2 α Ω P N M h).2.2.2.2.2 (a + hh)
  have hsub : {ω | ¬ ∃ cs q, Route (N ω) (marks (M ω)) a x (Ioc a (a + hh)) cs y q ∧ 0 ≤ q}
      ≤ᵐ[P] (restart (fun _ => a) ∘ X) ⁻¹' Sᶜ := by
    filter_upwards [search_event h.1, hquiet] with ω hg hq hfail hst
    apply hfail
    obtain ⟨cs, q, hR1, hR2⟩ := last_route (b := M ω) hg.1 hh0 (σ := if x ≤ y then 1 else -1)
      (by split_ifs <;> simp) (stepTo_succ x y) hst (by simpa [f, stepTo] using (hq x).1)
    have he : stepTo x y m = y := stepTo_end x y
    have h0 : stepTo x y 0 = x := by simp [stepTo]
    rw [he, h0] at hR1
    exact ⟨cs, q, hR1, hR2⟩
  -- the restarted field has the law of the field
  have hfr := (freshRegions α Ω P N M h).2.2 (fun _ => a)
  have hlaw : P ((restart (fun _ => a) ∘ X) ⁻¹' Sᶜ) = P (X ⁻¹' Sᶜ) := hfr.2.2.2.measure_mem_eq hS.compl
  -- the staircase along f has the mass of the staircase along the straight path right
  have hmass : P (X ⁻¹' Sᶜ) = P (orderEvent N M 0 m (fun j => x + j) hh)ᶜ := by
    rw [show X ⁻¹' Sᶜ = (orderEvent N M 0 m f hh)ᶜ from rfl,
      prob_compl_eq_one_sub (orderEvent_meas h _ _ _ _),
      prob_compl_eq_one_sub (orderEvent_meas h _ _ _ _), stair_mass h 0 hh m f]
  have hreach : P (orderEvent N M 0 m (fun j => x + j) hh)ᶜ =
      P ((fun ω => outward true (N ω) (M ω) 0 hh x) ⁻¹' Iio m) := by
    rw [← measure_congr (reaches_right_ae h (zero_le (a := hh)) m x).compl]
    congr 1
    ext ω; simp
  have hO := outward_law h (zero_le (a := hh)) x true
  rw [tsub_zero] at hO
  have hpo : P ((fun ω => outward true (N ω) (M ω) 0 hh x) ⁻¹' Iio m) =
      poissonMeasure (fraction α * hh) (Iio m) := by
    rw [← hO.map_eq, Measure.map_apply_of_aemeasurable hO.aemeasurable measurableSet_Iio]
  have htail : poissonMeasure (fraction α * hh) (Iio m) ≤
      ENNReal.ofReal (exp (-((fraction α * hh : ℝ≥0) / 8))) := by
    have hm : (m : ℝ) ≤ (fraction α * hh : ℝ≥0) / 2 := by
      have : (m : ℝ) = |(y : ℝ) - x| := by
        simp only [m, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
      linarith
    calc poissonMeasure (fraction α * hh) (Iio m)
        ≤ poissonMeasure (fraction α * hh) {n | n ≤ m} :=
          measure_mono fun n hn => le_of_lt (Set.mem_Iio.mp hn)
      _ = ENNReal.ofReal ((poissonMeasure (fraction α * hh)).real {n | n ≤ m}) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (poisson_lower _ m hm)
  calc _ ≤ P ((restart (fun _ => a) ∘ X) ⁻¹' Sᶜ) := measure_mono_ae hsub
    _ = _ := by rw [hlaw, hmass, hreach, hpo]
    _ ≤ _ := htail

/-- J2 step 5. The stages end at the deterministic time a + h at a site X (any
function on Ω × coins, e.g. the staged walk at step K_J) within ρ ≤ fraction α · h / 2
of the target y. Except with (P × coins)-probability ≤ (2ρ + 1) e^{−fraction α · h / 8},
a route of weight ≥ 0 (cost ≤ v h) joins X at a + h to y at a. The routes use the
clocks only; `sites_union` takes the union over the possible X, `clock_event` moves
each fixed-site bound `last_fail` to Ω × coins. -/
lemma stage_last {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} (h : MarkedClocks α P N M)
    (a : Time) {hh : Time} (hh0 : 0 < hh) (X : Ω × (ℕ → ℝ) → ℤ) (y : ℤ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρh : ρ ≤ (fraction α * hh : ℝ≥0) / 2) :
    (P.prod coins) {q | |(X q : ℝ) - y| ≤ ρ ∧ ¬ ∃ cs r, Route (N q.1) (marks (M q.1)) a (X q)
        (Ioc a (a + hh)) cs y r ∧ 0 ≤ r} ≤
      ENNReal.ofReal (2 * ρ + 1) * ENNReal.ofReal (exp (-((fraction α * hh : ℝ≥0) / 8))) := by
  refine sites_union (P.prod coins) X (fun z => Prod.fst ⁻¹' {ω | ¬ ∃ cs r, Route (N ω)
    (marks (M ω)) a z (Ioc a (a + hh)) cs y r ∧ 0 ≤ r}) y hρ _ fun z hz => ?_
  rw [clock_event]
  exact last_fail h a hh0 z y (by rw [abs_sub_comm]; linarith)

/-- J2 steps 4 and 5 joined for one pair. The staged walk of `stages_bound` from x at
time top, then the last stage over (s, s + h_J] (s + t = top) from the walk's site at
step K_J to y. When D B(h_J)² ≤ fraction α · h_J / 2, except with (P × coins)-probability
≤ Cst e^{−u} + (2ρ + 1) e^{−fraction α · h_J / 8} (ρ = D B(h_J)²): the walk ends within ρ
of y at cost ≤ K₂ B(t) u^{1/(2a)}, and a route of weight ≥ 0 joins its end site at
s + h_J to y at s. The constants are those of `stages_bound`. -/
lemma one_pair {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} (h : MarkedClocks α P N M)
    {v : ℝ} {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {c C t₁ : ℝ}
    {F : Time → Bool → Cell.Catalogue × ℝ → ℤ × ℤ} (hc : 0 < c) (hC : 0 < C)
    (hS : Selector.{w} α v B c C t₁ F) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C₁ K₂ Cst : ℝ, 1 ≤ C₁ ∧ 0 ≤ K₂ ∧ 0 ≤ Cst ∧
      ∀ (u t : ℝ) (top s : Time) (J : ℕ) (x y : ℤ) (hm : ∀ j, 1 ≤ stageCount C₁ (2 * a)⁻¹ u j),
        1 ≤ u → t₀ ≤ t → t ≤ (top : ℝ) → (s : ℝ) + t = top →
        (∀ j < J, max t₀ t₁ ≤ stepLen t C₁ (2 * a)⁻¹ u j) → |(y : ℝ) - x| ≤ D * B t ^ 2 →
        D * B (stageLen t J) ^ 2 ≤ (fraction α * Real.toNNReal (stageLen t J) : ℝ≥0) / 2 →
        (P.prod coins) {q | ¬ ((|(y : ℝ) - (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
            (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
            (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
            (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1| ≤ D * B (stageLen t J) ^ 2 ∧
            (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
            (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
            (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
            (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2 ≤ K₂ * B t * u ^ (2 * a)⁻¹) ∧
            ∃ cs r, Route (N q.1) (Cell.marks (M q.1)) s (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
            (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
            (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
            (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1
              (Ioc s (s + Real.toNNReal (stageLen t J))) cs y r ∧ 0 ≤ r)} ≤
          ENNReal.ofReal (Cst * exp (-u)) + ENNReal.ofReal (2 * (D * B (stageLen t J) ^ 2) + 1) *
            ENNReal.ofReal (exp (-((fraction α * Real.toNNReal (stageLen t J) : ℝ≥0) / 8))) := by
  obtain ⟨C₁, K₂, Cst, hC₁, hK₂, hCst, hst⟩ := stages_bound h hR hc hC hS hD
  refine ⟨C₁, K₂, Cst, hC₁, hK₂, hCst, ?_⟩
  intro u t top s J x y hm hu ht htop hs hJ hxy hρ
  have hh0 : 0 < Real.toNNReal (stageLen t J) :=
    Real.toNNReal_pos.mpr (div_pos (by linarith [hR.1]) (by positivity))
  have hlast := stage_last h s hh0 (fun q => (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
            (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
            (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
            (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1) y (by positivity) hρ
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add (hst u t top J x y hm hu ht htop hJ hxy) hlast))
  intro q hq
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hq ⊢
  by_cases hg : |(y : ℝ) - (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
            (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
            (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
            (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1| ≤ D * B (stageLen t J) ^ 2 ∧
      (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
            (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
            (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
            (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2 ≤ K₂ * B t * u ^ (2 * a)⁻¹
  · exact Or.inr ⟨by rw [abs_sub_comm]; exact hg.1, fun hr => hq ⟨hg, hr⟩⟩
  · exact Or.inl hg

/-- E:tt-R makes the last stage's displacement small against its E count: for h past
some H (fixed before u and t), D B(h)² ≤ fraction α · h / 2 (B(h) ≤ R B(t₀) (h/t₀)^b,
2b < 1). -/
lemma last_scale {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {κ D : ℝ} (hκ : 0 < κ)
    (hD : 0 ≤ D) : ∃ H : ℝ, t₀ ≤ H ∧ ∀ h : ℝ, H ≤ h → D * B h ^ 2 ≤ κ * h / 2 := by
  have hb0 : 0 ≤ b := by linarith [hR.2.1, hR.2.2.1]
  obtain ⟨ht0, -, -, hb2, hR1, hpos, -, hrat⟩ := hR
  set B₀ := B t₀
  have hB₀ : 0 < B₀ := hpos t₀ le_rfl
  set A := D * R ^ 2 * B₀ ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set ε := κ * t₀ / (2 * (A + 1))
  have hε : 0 < ε := by positivity
  have hlim := tendsto_rpow_neg_atTop (show 0 < 1 - 2 * b by linarith)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨t₀ * max 1 X₀, le_mul_of_one_le_right (by linarith) (le_max_left _ _), fun h hh => ?_⟩
  set x := h / t₀
  have ht0p : 0 < t₀ := by linarith
  have hx1 : 1 ≤ x := by
    rw [le_div_iff₀ ht0p]; nlinarith [le_max_left 1 X₀]
  have hxX : X₀ ≤ x := by
    rw [le_div_iff₀ ht0p]; nlinarith [le_max_right 1 X₀]
  have hx0 : 0 < x := by linarith
  have hht : t₀ ≤ h := by
    have := (le_div_iff₀ ht0p).mp hx1; linarith
  have hBh : 0 < B h := hpos h hht
  -- B(h) ≤ R B₀ x^b
  have hup : B h ≤ R * B₀ * x ^ b := by
    have := (hrat t₀ h le_rfl hht).2.1
    rw [div_le_iff₀ hB₀] at this; linarith
  have hsq : B h ^ 2 ≤ R ^ 2 * B₀ ^ 2 * x ^ (2 * b) := by
    have h2 : (x ^ b) ^ 2 = x ^ (2 * b) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; ring_nf
    calc B h ^ 2 ≤ (R * B₀ * x ^ b) ^ 2 := pow_le_pow_left₀ hBh.le hup 2
      _ = R ^ 2 * B₀ ^ 2 * x ^ (2 * b) := by rw [mul_pow, mul_pow, h2]
  -- x^{2b} = x · x^{−(1−2b)} ≤ ε x
  have hxe : x ^ (2 * b) ≤ ε * x := by
    have e1 : x ^ (2 * b) = x * x ^ (-(1 - 2 * b)) := by
      have e2 : x ^ (1 + (-(1 - 2 * b))) = x * x ^ (-(1 - 2 * b)) := by
        rw [Real.rpow_add hx0, Real.rpow_one]
      rw [← e2]; ring_nf
    rw [e1, mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hX₀ x hxX).le hx0.le
  have hh' : h = t₀ * x := by simp only [x]; field_simp
  calc D * B h ^ 2 ≤ D * (R ^ 2 * B₀ ^ 2 * x ^ (2 * b)) := mul_le_mul_of_nonneg_left hsq hD
    _ = A * x ^ (2 * b) := by ring
    _ ≤ A * (ε * x) := mul_le_mul_of_nonneg_left hxe hA0
    _ ≤ κ * h / 2 := by
        rw [hh']
        simp only [ε]
        rw [show A * (κ * t₀ / (2 * (A + 1)) * x) = κ * (t₀ * x) / 2 * (A / (A + 1)) by
          field_simp]
        have : A / (A + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have : 0 ≤ κ * (t₀ * x) / 2 := by positivity
        nlinarith

/-- (y + 1) e^{−y/8} ≤ 16 e^{−y/16}: the polynomial count of start sites is absorbed. -/
lemma exp_absorb (y : ℝ) : (y + 1) * exp (-(y / 8)) ≤ 16 * exp (-(y / 16)) := by
  have h1 : y + 1 ≤ 16 * exp (y / 16) := by
    have := Real.add_one_le_exp (y / 16); linarith
  calc (y + 1) * exp (-(y / 8)) ≤ 16 * exp (y / 16) * exp (-(y / 8)) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = 16 * exp (-(y / 16)) := by rw [mul_assoc, ← exp_add]; ring_nf

/-- The last stage is long: if every stage before J has steps ≥ ts and t ≥ u ts, then
h_J ≥ u ts (h_J = m_{J−1} l_{J−1} ≥ m_{J−1} ts with m_{J−1} ≥ u; or h_0 = t). -/
lemma stage_len_low {C₁ k₁ u t ts : ℝ} (hC₁ : 1 ≤ C₁) (hk₁ : 1 ≤ k₁) (hu : 1 ≤ u)
    (hts : 0 ≤ ts) (ht : u * ts ≤ t) {J : ℕ} (hJ : ∀ j < J, ts ≤ stepLen t C₁ k₁ u j) :
    u * ts ≤ stageLen t J := by
  cases J with
  | zero => simpa [stageLen] using ht
  | succ j =>
    have hk0 : (0 : ℝ) ≤ k₁ := by linarith
    have hfill := stage_fill hC₁ hk0 hu t j
    have hstep := hJ j (Nat.lt_succ_self j)
    have hm : u ≤ (stageCount C₁ k₁ u j : ℝ) := by
      have h1 : u ≤ (u + j) ^ k₁ := by
        calc u = u ^ (1:ℝ) := (Real.rpow_one u).symm
          _ ≤ (u + j) ^ (1:ℝ) := by
              rw [Real.rpow_one, Real.rpow_one]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
          _ ≤ (u + j) ^ k₁ := Real.rpow_le_rpow_of_exponent_le
              (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) hk₁
      calc u ≤ (u + j) ^ k₁ := h1
        _ ≤ C₁ * (u + j) ^ k₁ := le_mul_of_one_le_left (by linarith) hC₁
        _ ≤ _ := Nat.le_ceil _
    have hlen : stageLen t (j + 1) = stageCount C₁ k₁ u j * stepLen t C₁ k₁ u j := by
      rw [hfill]; simp only [stageLen, pow_succ]; ring
    rw [hlen]
    calc u * ts ≤ (stageCount C₁ k₁ u j : ℝ) * ts := mul_le_mul_of_nonneg_right hm hts
      _ ≤ _ := mul_le_mul_of_nonneg_left hstep (by positivity)

/-- The walk's last cut is at s + h_J: the steps of the stages before J use
Σ_j m_j l_j = Σ_j h_j/2 = t − h_J of the time below top = s + t. -/
lemma last_cut {C₁ k₁ u t : ℝ} (hC₁ : 1 ≤ C₁) (hk0 : 0 ≤ k₁) (hu : 1 ≤ u) (ht : 0 ≤ t)
    (hm : ∀ j, 1 ≤ stageCount C₁ k₁ u j) {top s : Time} (hs : (s : ℝ) + t = top) {J : ℕ}
    (hJ : 1 ≤ J) :
    ((cut top (fun k => Real.toNNReal (stepLen t C₁ k₁ u (stageOf hm k)))
      (cumul (stageCount C₁ k₁ u) J - 1) : Time) : ℝ) = s + stageLen t J := by
  have hstep : ∀ j, 0 ≤ stepLen t C₁ k₁ u j := fun j => by
    unfold stepLen stageLen; positivity
  have hK : 1 ≤ cumul (stageCount C₁ k₁ u) J := hJ.trans (le_cumul hm J)
  have hsum : ∑ i ∈ Finset.range (cumul (stageCount C₁ k₁ u) J),
      ((Real.toNNReal (stepLen t C₁ k₁ u (stageOf hm i)) : Time) : ℝ) = t - stageLen t J := by
    simp only [Real.coe_toNNReal _ (hstep _)]
    rw [sum_stages hm (fun j => stepLen t C₁ k₁ u j) J, ← stages_used t J]
    exact Finset.sum_congr rfl fun j _ => stage_fill hC₁ hk0 hu t j
  have hJ0 : 0 ≤ stageLen t J := by unfold stageLen; positivity
  unfold cut
  rw [Nat.sub_add_cancel hK, NNReal.coe_sub, NNReal.coe_sum, hsum]
  · linarith [s.coe_nonneg]
  · rw [← NNReal.coe_le_coe, NNReal.coe_sum, hsum]; linarith [s.coe_nonneg]

/-- J2 steps 4 and 5 for one pair, with the last stage chosen. Constants C₁, K₂, Cst, ts
before u, t, the sites and the data; α > 0. For u ≥ 1, t ≥ u ts, top = s + t and
|y − x| ≤ D B(t)² there is a J (`last_stage` at ts) with steps ≥ max t₀ t₁ before J,
h_J < 2 m_J ts, the walk's last
cut at s + h_J, and, except with (P × coins)-probability ≤ (Cst + 16) e^{−u}: the walk ends
within D B(h_J)² of y at cost ≤ K₂ B(t) u^{1/(2a)} and a route of weight ≥ 0 joins its
end at s + h_J to y at s. ts = max(t₀, t₁, H, 16/α) with H from `last_scale`. -/
lemma one_pair_last {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} (hα : 0 < (α : ℝ)) {N : Ω → Counts} {M : Ω → Cell.Bits}
    (h : MarkedClocks α P N M)
    {v : ℝ} {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {c C t₁ : ℝ}
    {F : Time → Bool → Cell.Catalogue × ℝ → ℤ × ℤ} (hc : 0 < c) (hC : 0 < C)
    (hS : Selector.{w} α v B c C t₁ F) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C₁ K₂ Cst ts : ℝ, 1 ≤ C₁ ∧ 0 ≤ K₂ ∧ 0 ≤ Cst ∧ 0 < ts ∧
      ∀ (u t : ℝ) (top s : Time) (x y : ℤ) (hm : ∀ j, 1 ≤ stageCount C₁ (2 * a)⁻¹ u j),
        1 ≤ u → u * ts ≤ t → t ≤ (top : ℝ) → (s : ℝ) + t = top → |(y : ℝ) - x| ≤ D * B t ^ 2 →
        ∃ J : ℕ, (∀ j < J, max t₀ t₁ ≤ stepLen t C₁ (2 * a)⁻¹ u j) ∧
          stageLen t J < 2 * stageCount C₁ (2 * a)⁻¹ u J * ts ∧
          (1 ≤ J → ((cut top (fun k => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u (stageOf hm k)))
            (cumul (stageCount C₁ (2 * a)⁻¹ u) J - 1) : Time) : ℝ) = s + stageLen t J) ∧
          (P.prod coins) {q | ¬ ((|(y : ℝ) - (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
              (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
              (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
              (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1| ≤ D * B (stageLen t J) ^ 2 ∧
              (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
              (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
              (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
              (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2 ≤ K₂ * B t * u ^ (2 * a)⁻¹) ∧
              ∃ cs r, Route (N q.1) (Cell.marks (M q.1)) s (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
              (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
              (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
              (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1
                (Ioc s (s + Real.toNNReal (stageLen t J))) cs y r ∧ 0 ≤ r)} ≤
            ENNReal.ofReal ((Cst + 16) * exp (-u)) := by
  obtain ⟨C₁, K₂, Cst, hC₁, hK₂, hCst, hone⟩ := one_pair h hR hc hC hS hD
  have ht0 : 1 ≤ t₀ := hR.1
  have hk₁ : 1 ≤ (2 * a)⁻¹ := (one_le_inv₀ (by linarith [hR.2.1])).mpr
    (by linarith [hR.2.2.1, hR.2.2.2.1])
  have hk0 : (0 : ℝ) ≤ (2 * a)⁻¹ := by linarith
  set κ : ℝ := (fraction α : ℝ) with hκdef
  have hκ : 0 < κ := hα
  obtain ⟨H, hH0, hH⟩ := last_scale hR hκ (D := D) (by linarith)
  set ts := max (max t₀ t₁) (max H (16 / κ))
  have hts : 0 < ts := lt_of_lt_of_le (by linarith) ((le_max_left t₀ t₁).trans (le_max_left _ _))
  refine ⟨C₁, K₂, Cst, ts, hC₁, hK₂, hCst, hts, ?_⟩
  intro u t top s x y hm hu ht htop hs hxy
  have htsu : ts ≤ u * ts := le_mul_of_one_le_left hts.le hu
  have htt : 0 ≤ t := by linarith
  obtain ⟨J, hJ1, -, hJ3⟩ := last_stage hC₁ hk0 hu htt hts
  have hlen := stage_len_low hC₁ hk₁ hu hts.le ht hJ1
  have hJ0 : 0 ≤ stageLen t J := by unfold stageLen; positivity
  have hcoe : ((fraction α * Real.toNNReal (stageLen t J) : ℝ≥0) : ℝ) = κ * stageLen t J := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hJ0]
  have hHJ : H ≤ stageLen t J := ((le_max_left _ _).trans (le_max_right _ _)).trans (htsu.trans hlen)
  have hρ := hH _ hHJ
  have hwalk : ∀ j < J, max t₀ t₁ ≤ stepLen t C₁ (2 * a)⁻¹ u j :=
    fun j hj => (le_max_left _ _).trans (hJ1 j hj)
  have ht₀t : t₀ ≤ t :=
    ((le_max_left t₀ t₁).trans (le_max_left _ (max H (16 / κ)))).trans (htsu.trans ht)
  have hbound := hone u t top s J x y hm hu ht₀t htop hs hwalk hxy (by rw [hcoe]; exact hρ)
  refine ⟨J, hwalk, hJ3, fun hJ => last_cut hC₁ hk0 hu htt hm hs hJ, hbound.trans ?_⟩
  -- the last-stage term is at most 16 e^{−u}
  set yv := κ * stageLen t J
  have hy0 : 0 ≤ yv := by positivity
  have hy16 : 16 * u ≤ yv := by
    have h16 : 16 / κ ≤ ts := (le_max_right _ _).trans (le_max_right _ _)
    have : κ * (u * ts) ≤ yv := mul_le_mul_of_nonneg_left hlen hκ.le
    have : 16 ≤ κ * ts := by rw [div_le_iff₀ hκ] at h16; linarith
    nlinarith
  rw [hcoe]
  have hρ0 : 0 ≤ D * B (stageLen t J) ^ 2 := by positivity
  rw [← ENNReal.ofReal_mul (by linarith)]
  have h2 : (2 * (D * B (stageLen t J) ^ 2) + 1) * exp (-(yv / 8)) ≤ 16 * exp (-u) :=
    calc (2 * (D * B (stageLen t J) ^ 2) + 1) * exp (-(yv / 8))
        ≤ (yv + 1) * exp (-(yv / 8)) :=
          mul_le_mul_of_nonneg_right (by simp only [yv]; linarith) (exp_pos _).le
      _ ≤ 16 * exp (-(yv / 16)) := exp_absorb yv
      _ ≤ 16 * exp (-u) := by gcongr; linarith
  calc ENNReal.ofReal (Cst * exp (-u)) +
        ENNReal.ofReal ((2 * (D * B (stageLen t J) ^ 2) + 1) * exp (-(yv / 8)))
      ≤ ENNReal.ofReal (Cst * exp (-u)) + ENNReal.ofReal (16 * exp (-u)) := by
        gcongr
    _ = ENNReal.ofReal ((Cst + 16) * exp (-u)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end Restart

end TetrominoDeposition.Ring.Join
