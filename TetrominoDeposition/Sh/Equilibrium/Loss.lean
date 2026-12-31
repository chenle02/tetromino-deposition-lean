/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium). A limit of the averaged laws from slope e
can lose mean gradient, and this costs mean gain: the rate plus |e - E A| is at most g(e). A
ring at the origin gains at least the step to either neighbour. So the gain less that step on
the event of a ring is nonnegative. Cut at a level it is a continuous bounded test, and its
mean along the grids is known by telescoping. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Equilibrium.Rate

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Equilibrium

open Graphical Cell Speed Ages

universe u

/-- One if the origin rings by time t. -/
def rung (t : Time) (n : Counts) : ℝ := {n : Counts | 0 < n 0 t}.indicator (fun _ => 1) n

lemma rung_set (t : Time) : MeasurableSet {n : Counts | 0 < n 0 t} :=
  ((measurable_pi_apply t).comp (measurable_pi_apply (0:ℤ)) :
    Measurable fun n : Counts => n 0 t) measurableSet_Ioi

lemma rung_measurable (t : Time) : Measurable (rung t) :=
  measurable_const.indicator (rung_set t)

/-- The gain at the origin less the step to the neighbour c on the event of a ring. -/
def spare (c : ℤ) (t : Time) (z : Profile ℝ × Counts) : ℝ :=
  flowOf z.2 z.1 t 0 - z.1 0 - (z.1 c - z.1 0) * rung t z.2

/-- The same, cut to [0,M]. -/
def spareCut (c : ℤ) (t : Time) (M : ℕ) (z : Profile ℝ × Counts) : ℝ :=
  max 0 (min (spare c t z) M)

lemma spare_nonneg (hp : PathMaxima) {c : ℤ} (hcc : c = 1 ∨ c = -1) {n : Counts} (hn : good n)
    (p : Profile ℝ) (t : Time) : 0 ≤ spare c t (p, n) := by
  by_cases h : 0 < n 0 t
  · have a := gain_le hp hn p h
    have b : p c - p 0 ≤ gain p := by
      have h1 := le_max_left (p (-1) + 1) (p 1 + 1)
      have h2 := le_max_right (p (-1) + 1) (p 1 + 1)
      have h3 := le_max_right (p 0 + 1) (max (p (-1) + 1) (p 1 + 1))
      unfold gain
      rcases hcc with rfl | rfl <;> linarith
    have r : rung t n = 1 := Set.indicator_of_mem (s := {n : Counts | 0 < n 0 t}) h _
    simp only [spare, r, mul_one]
    linarith
  · have a := flow_ge hp hn p t 0
    have r : rung t n = 0 := Set.indicator_of_notMem (s := {n : Counts | 0 < n 0 t}) h _
    simp only [spare, r, mul_zero, sub_zero]
    linarith

lemma cut_abs (c : ℤ) (t : Time) (M : ℕ) (z : Profile ℝ × Counts) : |spareCut c t M z| ≤ M := by
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le (Nat.cast_nonneg _) (min_le_right _ _)

lemma cut_le {c : ℤ} {t : Time} {M : ℕ} {z : Profile ℝ × Counts} (h : 0 ≤ spare c t z) :
    spareCut c t M z ≤ spare c t z := max_le h (min_le_left _ _)

lemma spare_measurable (hp : PathMaxima) (c : ℤ) (t : Time) : Measurable (spare c t) :=
  ((flowAt_measurable hp t 0).sub ((measurable_pi_apply 0).comp measurable_fst)).sub
    ((((measurable_pi_apply c).comp measurable_fst).sub
      ((measurable_pi_apply 0).comp measurable_fst)).mul
        ((rung_measurable t).comp measurable_snd))

lemma cut_measurable (hp : PathMaxima) (c : ℤ) (t : Time) (M : ℕ) :
    Measurable (spareCut c t M) :=
  measurable_const.max ((spare_measurable hp c t).min measurable_const)

lemma spare_repin (hp : PathMaxima) (c : ℤ) (t : Time) {n : Counts} (hn : good n)
    (p : Profile ℝ) : spare c t (repin p, n) = spare c t (p, n) := by
  simp only [spare, rise_repin hp hn p t 0]
  simp only [repin]
  ring

lemma cut_continuous (hp : PathMaxima) (c : ℤ) (t : Time) (M : ℕ) {n : Counts} (hn : good n) :
    Continuous fun p : Profile ℝ => spareCut c t M (p, n) := by
  have h1 : Continuous fun p : Profile ℝ => flowOf n p t 0 :=
    (continuous_apply (0:ℤ)).comp (flow_continuous hp hn t)
  have h0 : Continuous fun p : Profile ℝ => p 0 := continuous_apply 0
  have hc : Continuous fun p : Profile ℝ => p c := continuous_apply c
  have h : Continuous fun p : Profile ℝ => spare c t (p, n) :=
    (h1.sub h0).sub ((hc.sub h0).mul (continuous_const (y := rung t n)))
  exact continuous_const.max (h.min continuous_const)

lemma mesh_tendsto : Tendsto (fun a : ℕ => 1 / (2:ℝ) ^ a) atTop (𝓝 0) := by
  simpa only [one_div, inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)

/-- The sum of increments over j steps, for a sequence below a line. -/
lemma shift_below {b : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (b0 : ∀ k, 0 ≤ b k) (hb : ∀ k, b k ≤ C * k)
    (n j : ℕ) : ∑ k ∈ Finset.range n, b (k + j) - ∑ k ∈ Finset.range n, b k ≤
      j * (C * (n + j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : ∑ k ∈ Finset.range n, b (k + (j + 1)) - ∑ k ∈ Finset.range n, b (k + j) =
        b (n + j) - b j := by
      have h1 := Finset.sum_range_sub (fun k => b (k + j)) n
      rw [Finset.sum_sub_distrib, zero_add] at h1
      rw [← h1]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [show k + (j + 1) = k + 1 + j by ring]
    have h2 := hb (n + j)
    have h3 := b0 j
    push_cast at h2 ⊢
    have h4 : (0:ℝ) ≤ j * C := by positivity
    nlinarith

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma rung_mean (hc : Clocks P N) (t : Time) : ∫ ω, rung t (N ω) ∂P = 1 - Real.exp (-t) := by
  have hset : MeasurableSet {ω | 0 < N ω 0 t} := hc.1 (rung_set t)
  have e : (fun ω => rung t (N ω)) = {ω | 0 < N ω 0 t}.indicator fun _ => (1:ℝ) := by
    funext ω
    rfl
  rw [e, integral_indicator_const _ hset, ring_chance hc, smul_eq_mul, mul_one]

/-- From slope e the mean height at the site d is that at the origin plus ed. -/
lemma height_site (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (hi : ∀ (t : Time) (u : ℝ) (i : ℤ), Integrable (anchorScore N t u i) P)
    (e : ℝ) (t : Time) (d : ℤ) :
    ∫ ω, flowOf (N ω) (line e) t d ∂P = height P N e t + e * d := by
  have hF : Measurable fun n : Counts => flowOf n (line e) t 0 :=
    (flowAt_measurable hp t 0).comp (measurable_const.prodMk measurable_id)
  have k := (((catalogue_input_shift (full_inputs hc) d).comp measurable_fst).comp hF).integral_eq
  have h1 : ∫ ω, (flowOf (N ω) (line e) t d - e * d) ∂P = height P N e t := by
    refine Eq.trans (integral_congr_ae ?_) k
    filter_upwards [search_event hc] with ω hω
    have h2 : flowOf (shift d (N ω)) (line e) t 0 = flowOf (N ω) (line e) t d - e * d := by
      have h3 : shift d (fun x => line e x + -(e * d)) = line e := by
        funext x; simp only [shift, line]; push_cast; ring
      have k := translate_flow reads_one hω.1 (marks full) d 0 (fun x => line e x + -(e * d)) t
      rw [h3] at k
      change flowOf (shift d (N ω)) (line e) t =
        shift d (flowOf (N ω) (fun x => line e x + -(e * d)) t) at k
      rw [flow_add_const hp hω.1] at k
      rw [k]
      simp only [shift, zero_add]
      ring
    exact h2.symm
  rw [integral_sub (height_integrable hs hc hi t e d) (integrable_const _)] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  linarith

/-- The mean cut gain of a profile. -/
def meanCut (P : Measure Ω) (N : Ω → Counts) (c : ℤ) (t : Time) (M : ℕ) (p : Profile ℝ) : ℝ :=
  ∫ ω, spareCut c t M (p, N ω) ∂P

lemma meanCut_bound (c : ℤ) (t : Time) (M : ℕ) (p : Profile ℝ) : |meanCut P N c t M p| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => spareCut c t M (p, N ω))
    (C := M) (Eventually.of_forall fun _ => cut_abs _ _ _ _)
  simpa [meanCut] using h

lemma meanCut_continuous (hp : PathMaxima) (hc : Clocks P N) (c : ℤ) (t : Time) (M : ℕ) :
    Continuous (meanCut P N c t M) := by
  refine continuous_of_dominated (bound := fun _ => (M:ℝ)) (fun p => ?_)
    (fun p => Eventually.of_forall fun ω => cut_abs _ _ _ _) (integrable_const _) ?_
  · exact ((cut_measurable hp c t M).comp
      (measurable_const.prodMk hc.1)).aestronglyMeasurable
  · filter_upwards [search_event hc] with ω hω
    exact cut_continuous hp c t M hω.1

/-- From an age law the mean cut gain is at most the increment of the mean height less the mean
step times the chance of a ring. -/
lemma age_cut (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (hi : ∀ (t : Time) (u : ℝ) (i : ℤ), Integrable (anchorScore N t u i) P)
    {c : ℤ} (hcc : c = 1 ∨ c = -1) (e : ℝ) (s t : Time) (M : ℕ) :
    ∫ p, meanCut P N c t M p ∂(ageLaw hp hc e s : Measure (Profile ℝ)) ≤
      height P N e (s + t) - height P N e s - e * c * (1 - Real.exp (-t)) := by
  have m1 : Measurable fun ω => agePin e s (N ω) := (agePin_measurable hp e s).comp hc.1
  have mz : Measurable fun z : Ω × Ω => (flowOf (N z.1) (line e) s, N z.2) :=
    ((flow_measurable hp hc _ s).comp measurable_fst).prodMk (hc.1.comp measurable_snd)
  have hcut := (cut_law hp hc (line e) s).comp (flowAt_measurable hp t 0)
  have e1 : (fun ω => flowOf (N ω) (line e) (s + t) 0) =ᵐ[P]
      (fun z : Profile ℝ × Counts => flowOf z.2 z.1 t 0) ∘
        (fun ω => (flowOf (N ω) (line e) s, later s (N ω))) := by
    filter_upwards [search_event hc] with ω hω
    rw [flow_cut hp hω.1]
    rfl
  have k (i : ℤ) := height_integrable hs hc hi s e i
  have i1 : Integrable (fun z : Ω × Ω => flowOf (N z.2) (flowOf (N z.1) (line e) s) t 0)
      (P.prod P) := hcut.integrable_iff.1 ((height_integrable hs hc hi (s + t) e 0).congr e1)
  have i2 : Integrable (fun z : Ω × Ω => flowOf (N z.1) (line e) s 0) (P.prod P) := (k 0).comp_fst P
  have ir : Integrable (fun ω => rung t (N ω)) P :=
    (integrable_const (1:ℝ)).indicator (hc.1 (rung_set t))
  have i3 : Integrable (fun z : Ω × Ω => (flowOf (N z.1) (line e) s c -
      flowOf (N z.1) (line e) s 0) * rung t (N z.2)) (P.prod P) :=
    ((k c).sub (k 0)).mul_prod ir
  have h1 : height P N e (s + t) =
      ∫ z : Ω × Ω, flowOf (N z.2) (flowOf (N z.1) (line e) s) t 0 ∂P.prod P :=
    (integral_congr_ae e1).trans hcut.integral_eq
  have h2 : ∫ z : Ω × Ω, flowOf (N z.1) (line e) s 0 ∂P.prod P = height P N e s := by
    rw [integral_fun_fst (fun ω => flowOf (N ω) (line e) s 0)]; simp [height]
  have h3 : ∫ z : Ω × Ω, (flowOf (N z.1) (line e) s c - flowOf (N z.1) (line e) s 0) *
      rung t (N z.2) ∂P.prod P = e * c * (1 - Real.exp (-t)) := by
    rw [integral_prod_mul (fun ω => flowOf (N ω) (line e) s c - flowOf (N ω) (line e) s 0)
      (fun ω => rung t (N ω)), rung_mean hc, integral_sub (k c) (k 0),
      height_site hp hs hc hi]
    simp [height]
  change ∫ p, meanCut P N c t M p ∂P.map (fun ω => agePin e s (N ω)) ≤ _
  rw [integral_map m1.aemeasurable (meanCut_continuous hp hc c t M).aestronglyMeasurable]
  calc ∫ ω, meanCut P N c t M (agePin e s (N ω)) ∂P
      = ∫ ω, ∫ ω', spareCut c t M (flowOf (N ω) (line e) s, N ω') ∂P ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun ω => integral_congr_ae ?_)
        filter_upwards [search_event hc] with ω' hω'
        simp only [spareCut, agePin, spare_repin hp c t hω'.1]
    _ = ∫ z : Ω × Ω, spareCut c t M (flowOf (N z.1) (line e) s, N z.2) ∂P.prod P :=
        (integral_prod _ (Integrable.of_bound
          ((cut_measurable hp c t M).comp mz).aestronglyMeasurable (M:ℝ)
          (Eventually.of_forall fun _ => cut_abs _ _ _ _))).symm
    _ ≤ ∫ z : Ω × Ω, spare c t (flowOf (N z.1) (line e) s, N z.2) ∂P.prod P := by
        refine integral_mono_ae (Integrable.of_bound
          ((cut_measurable hp c t M).comp mz).aestronglyMeasurable (M:ℝ)
          (Eventually.of_forall fun _ => cut_abs _ _ _ _)) ((i1.sub i2).sub i3) ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (search_event hc)] with z hz
        exact cut_le (spare_nonneg hp hcc hz.1 _ t)
    _ = _ := by
        have h4 := integral_sub (i1.sub i2) i3
        have h5 := integral_sub i1 i2
        simp only [Pi.sub_apply] at h4
        rw [← h1, h2] at h5
        rw [h3, h5] at h4
        exact h4

/-- The same along a grid, whose increments telescope. -/
lemma grid_cut (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N) {g : ℝ → ℝ}
    (hg : SpeedIs.{u} g) {c : ℤ} (hcc : c = 1 ∨ c = -1) (e : ℝ) {a m : ℕ} (ham : a ≤ m) (M : ℕ) :
    ∫ p, meanCut P N c (1 / 2 ^ a) M p ∂(gridLaw hp hc e m : Measure (Profile ℝ)) ≤
      1 / 2 ^ a * g e * (1 + 1 / 2 ^ m) - e * c * (1 - Real.exp (-(1 / 2 ^ a))) := by
  obtain ⟨-, hi, up, -, -, -, -, low⟩ := hg Ω P N hc
  have g0 : 0 ≤ g e := by linarith [low e, abs_nonneg e]
  set t : Time := 1 / 2 ^ a with ht
  have htr : (t : ℝ) = 1 / 2 ^ a := by rw [ht]; push_cast; rfl
  set X : ℝ := e * c * (1 - Real.exp (-(1 / 2 ^ a))) with hX
  let b : ℕ → ℝ := fun k => height P N e (k / 2 ^ m)
  have b0 (k : ℕ) : 0 ≤ b k := by
    simp only [b, height_mean hs hc]
    exact mean_nonneg hp hs hc _ _
  have hb (k : ℕ) : b k ≤ g e / 2 ^ m * k := by
    have h := up (k / 2 ^ m) e
    rw [← height_mean hs hc] at h
    push_cast at h
    calc b k ≤ _ := h
      _ = _ := by ring
  have h2 : (2:ℝ) ^ (m - a) = 2 ^ m / 2 ^ a := by
    rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel ham]
  have step (k : ℕ) : ((k:Time) / 2 ^ m + t) = ((k + 2 ^ (m - a) : ℕ) : Time) / 2 ^ m := by
    rw [ht, ← NNReal.coe_inj]
    push_cast
    rw [h2]
    field_simp
  have one (k : ℕ) : ∫ p, meanCut P N c t M p ∂(ageLaw hp hc e (k / 2 ^ m) : Measure (Profile ℝ)) ≤
      b (k + 2 ^ (m - a)) - b k - X := by
    have h := age_cut hp hs hc hi hcc e (k / 2 ^ m) t M
    rw [step k, htr] at h
    exact h
  have ic (k : ℕ) : Integrable (meanCut P N c t M)
      (ageLaw hp hc e (k / 2 ^ m) : Measure (Profile ℝ)) :=
    test_integrable measurable_id (meanCut_continuous hp hc c t M) (meanCut_bound c t M)
  unfold gridLaw
  rw [mean_integral _ _ ic]
  set n : ℕ := 4 ^ m + 1 with hn
  have hn' : ((4 ^ m : ℕ) : ℝ) + 1 = n := by rw [hn]; push_cast; ring
  have n0 : (0:ℝ) < n := by rw [← hn']; positivity
  rw [hn', inv_mul_le_iff₀ n0]
  have total := shift_below (by positivity : 0 ≤ g e / 2 ^ m) b0 hb n (2 ^ (m - a))
  have small : (2:ℝ) ^ (m - a) ≤ n / 2 ^ m := by
    rw [le_div_iff₀ (by positivity), ← hn']
    have h1 : ((2:ℝ) ^ (m - a)) ≤ 2 ^ m := pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
    have h3 : (2:ℝ) ^ m * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
    push_cast
    nlinarith [pow_pos (two_pos (α := ℝ)) m]
  calc _ ≤ ∑ k ∈ Finset.range n, (b (k + 2 ^ (m - a)) - b k - X) :=
        Finset.sum_le_sum fun k _ => one k
    _ = (∑ k ∈ Finset.range n, b (k + 2 ^ (m - a)) - ∑ k ∈ Finset.range n, b k) - n * X := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ ≤ 1 / 2 ^ a * g e * (n + n / 2 ^ m) - n * X := by
        have h4 : ((2 ^ (m - a) : ℕ) : ℝ) * (g e / 2 ^ m * (n + (2 ^ (m - a) : ℕ))) =
            1 / 2 ^ a * g e * (n + 2 ^ (m - a)) := by
          push_cast
          rw [h2]
          field_simp
        rw [h4] at total
        have h5 : 1 / 2 ^ a * g e * (n + 2 ^ (m - a)) ≤ 1 / 2 ^ a * g e * (n + n / 2 ^ m) := by
          gcongr
        linarith
    _ = _ := by ring

variable {ν : ProbabilityMeasure (Profile ℝ)} {B : ℝ≥0}

/-- **The loss of gradient toward one neighbour**, over a dyadic time. -/
theorem limit_loss (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N) {g : ℝ → ℝ}
    (hg : SpeedIs.{u} g) {c : ℤ} (hcc : c = 1 ∨ c = -1) (e : ℝ) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (h : ν ∈ Moderate B) (hl : Tendsto (gridLaw hp hc e ∘ φ) atTop (𝓝 ν)) (a : ℕ) :
    meanRise P N ν (1 / 2 ^ a) 0 -
        (∫ p, (p c - p 0) ∂(ν : Measure (Profile ℝ))) * (1 - Real.exp (-(1 / 2 ^ a))) ≤
      1 / 2 ^ a * g e - e * c * (1 - Real.exp (-(1 / 2 ^ a))) := by
  set t : Time := 1 / 2 ^ a with ht
  have htr : (t : ℝ) = 1 / 2 ^ a := by rw [ht]; push_cast; rfl
  let κ := (ν : Measure (Profile ℝ)).prod P
  have bound (M : ℕ) : ∫ p, meanCut P N c t M p ∂(ν : Measure (Profile ℝ)) ≤
      1 / 2 ^ a * g e - e * c * (1 - Real.exp (-(1 / 2 ^ a))) := by
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hl
      (bddOf _ (meanCut_continuous hp hc c t M) M (meanCut_bound c t M))
    have h2 : Tendsto (fun k => 1 / 2 ^ a * g e * (1 + 1 / (2:ℝ) ^ φ k) -
        e * c * (1 - Real.exp (-(1 / 2 ^ a)))) atTop
        (𝓝 (1 / 2 ^ a * g e * (1 + 0) - e * c * (1 - Real.exp (-(1 / 2 ^ a))))) := by
      exact (((mesh_tendsto.comp hφ.tendsto_atTop).const_add 1).const_mul _).sub_const _
    rw [add_zero, mul_one] at h2
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop a] with k hk
    exact grid_cut hp hs hc hg hcc e hk M
  have mN : Measurable fun z : Profile ℝ × Ω => (z.1, N z.2) :=
    measurable_fst.prodMk (hc.1.comp measurable_snd)
  have i1 := rise_integrable hp hc h t 0
  have ir : Integrable (fun ω => rung t (N ω)) P :=
    (integrable_const (1:ℝ)).indicator (hc.1 (rung_set t))
  have is : Integrable (fun p : Profile ℝ => p c - p 0) (ν : Measure (Profile ℝ)) :=
    (moderate_height h c).sub (moderate_height h 0)
  have i2 : Integrable (fun z : Profile ℝ × Ω => (z.1 c - z.1 0) * rung t (N z.2)) κ :=
    is.mul_prod ir
  have i3 : Integrable (fun z : Profile ℝ × Ω => spare c t (z.1, N z.2)) κ := i1.sub i2
  have pos : ∀ᵐ z ∂κ, 0 ≤ spare c t (z.1, N z.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (search_event hc)] with z hz
    exact spare_nonneg hp hcc hz.1 _ t
  have mean : ∫ z, spare c t (z.1, N z.2) ∂κ = meanRise P N ν t 0 -
      (∫ p, (p c - p 0) ∂(ν : Measure (Profile ℝ))) * (1 - Real.exp (-(1 / 2 ^ a))) := by
    have k1 := integral_sub i1 i2
    rw [integral_prod_mul (fun p : Profile ℝ => p c - p 0) (fun ω => rung t (N ω)),
      rung_mean hc, htr] at k1
    exact k1
  have ic (M : ℕ) : Integrable (fun z : Profile ℝ × Ω => spareCut c t M (z.1, N z.2)) κ :=
    Integrable.of_bound ((cut_measurable hp c t M).comp mN).aestronglyMeasurable
      (M:ℝ) (Eventually.of_forall fun _ => cut_abs _ _ _ _)
  have conv : Tendsto (fun M : ℕ => ∫ z, spareCut c t M (z.1, N z.2) ∂κ) atTop
      (𝓝 (∫ z, spare c t (z.1, N z.2) ∂κ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => spare c t (z.1, N z.2))
      (fun M => (ic M).1) i3 (fun M => pos.mono fun z hz => ?_) (pos.mono fun z hz => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact cut_le hz
    · refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop ⌈spare c t (z.1, N z.2)⌉₊] with M hM
      rw [spareCut, min_eq_left (Nat.ceil_le.1 hM), max_eq_right hz]
  rw [← mean]
  exact le_of_tendsto' conv fun M => (integral_prod _ (ic M)).trans_le (bound M)

/-- **The rate and the lost gradient.** -/
theorem rate_loss (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N) {g : ℝ → ℝ}
    (hg : SpeedIs.{u} g) (e : ℝ) {φ : ℕ → ℕ} (hφ : StrictMono φ) (h : ν ∈ Moderate B)
    (hm : ∀ d, (ν : Measure (Profile ℝ)).map (move d) = ν)
    (hl : Tendsto (gridLaw hp hc e ∘ φ) atTop (𝓝 ν)) :
    meanRise P N ν 1 0 + |∫ p, grad p 0 ∂(ν : Measure (Profile ℝ)) - e| ≤ g e := by
  have inv (t : Time) := limit_invariant hp hc e hφ hl hc t
  set R := meanRise P N ν 1 0
  set w := ∫ p, grad p 0 ∂(ν : Measure (Profile ℝ))
  have e1 : ∫ p : Profile ℝ, (p 1 - p 0) ∂(ν : Measure (Profile ℝ)) = w := by
    simp only [w, grad, zero_add]
  have e2 : ∫ p : Profile ℝ, (p (-1) - p 0) ∂(ν : Measure (Profile ℝ)) = -w := by
    have q := (move_preserving hm (-1)).hasLaw.integral_comp (f := fun p : Profile ℝ => grad p 0)
      (moderate_grad h 0).1
    simp only [w]
    rw [← q, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply, grad, move, repin, shift]
    norm_num
  have one (a : ℕ) : R + |w - e| / (1 + 1 / 2 ^ a) ≤ g e := by
    have r := rise_linear hp hc h inv (1 / 2 ^ a) 0
    have htr : ((1 / 2 ^ a : Time) : ℝ) = 1 / 2 ^ a := by push_cast; rfl
    have x := limit_loss hp hs hc hg (Or.inl rfl) e hφ h hl a
    have y := limit_loss hp hs hc hg (Or.inr rfl) e hφ h hl a
    rw [r, htr] at x y
    rw [e1] at x
    rw [e2] at y
    push_cast at x y
    set t : ℝ := 1 / 2 ^ a
    have t0 : 0 < t := by positivity
    have ex : t / (1 + t) ≤ 1 - Real.exp (-t) := by
      have : Real.exp (-t) ≤ 1 / (1 + t) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp t])
      have e' : t / (1 + t) = 1 - 1 / (1 + t) := by field_simp; ring
      rw [e']
      linarith
    have z := mul_le_mul_of_nonneg_right ex (abs_nonneg (w - e))
    have k : t * R + (1 - Real.exp (-t)) * |w - e| ≤ t * g e := by
      rcases abs_cases (w - e) with ⟨q, -⟩ | ⟨q, -⟩ <;> rw [q] <;> linarith
    refine le_of_mul_le_mul_left ?_ t0
    calc t * (R + |w - e| / (1 + t)) = t * R + t / (1 + t) * |w - e| := by ring
      _ ≤ _ := by linarith
  have lim : Tendsto (fun a : ℕ => R + |w - e| / (1 + 1 / 2 ^ a)) atTop
      (𝓝 (R + |w - e| / (1 + 0))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div (mesh_tendsto.const_add 1) (by norm_num))
  have := le_of_tendsto' lim one
  rwa [add_zero, div_one] at this

end TetrominoDeposition.Sh.Equilibrium
