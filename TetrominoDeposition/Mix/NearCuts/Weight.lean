/-
Le Chen. Regularity of the samples and the crude bound for the total
weight (L:mix-cuts, Step 1, for T_N). With R = N + y the total weight is at most 10^8 R^4 off
an event of probability 300 exp(-2y). Only the proved parts of unit D2 are used. Book, Chapter
19.
-/
module

public import TetrominoDeposition.Mix.NearCuts.Moments
public import TetrominoDeposition.Mix.CutWitness.Paths
public import TetrominoDeposition.Exchange.PriceIdentitiesParam.Closure
public import TetrominoDeposition.Exchange.CommonSiteClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Mix.NearCuts

open Ages (Diagram)
open Exchange Exchange.Weights
open CutWitness (root_pos root_le_one root_sq le_cutRange score_cont)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {hor : ℕ → ℝ} {good : Set S}

/-- The condition on the clocks for one horizon, at every size. -/
lemma good_const (hG : GoodSetP X.law X.N X.B hor good) (n : ℕ) :
    GoodSetP X.law X.N X.B (fun _ => hor n) good :=
  ⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2.1,fun ω hω a _ q => hG.2.2.2.2.2 ω hω a n q⟩

/-- A sample reads the horizon at its own size only. -/
lemma regular (hG : GoodSetP X.law X.N X.B hor good) {n : ℕ} (h0 : 0 ≤ hor n)
    (l : Ordered.Offers) : ((stickyFamily X hor good).sample n l).Regular :=
  D1.regularP (horFn := fun _ => hor n) (W := 0) (g := 0)
    (slackCap := stickySlack X.α hor) (siteCap := stickySites X.α hor) (cell := (X.α : ℝ)⁻¹)
    X.clocks (good_const X hG n) (fun _ => h0) n l

variable {s : Sample S}

lemma sticky_nonneg (hs : s.Regular) (o : Cut) (ω : S) : 0 ≤ stickyWeight X s o ω :=
  add_nonneg (mul_nonneg X.pos.le (hs.price_nonneg o ω)) (hs.meeting_nonneg o ω)

/-- The two weights are positive at the same cuts. -/
lemma sticky_pos (hs : s.Regular) {o : Cut} {ω : S} (h : 0 < stickyWeight X s o ω) :
    0 < s.weight o ω := by
  have h1 := hs.price_nonneg o ω
  have h2 := hs.meeting_nonneg o ω
  have h3 : (X.α : ℝ) ≤ 1 := X.α.2.2
  unfold stickyWeight at h
  unfold Sample.weight
  nlinarith

lemma sticky_meas (hs : s.Regular) : Measurable (Function.uncurry (stickyWeight X s)) :=
  (hs.price.const_mul (X.α : ℝ)).add hs.meeting

lemma mass_meas (hs : s.Regular) (F : PFamily S) (n : ℕ) (E : Set Cut) :
    Measurable (stickyMass X F n s E) := by
  unfold stickyMass PFamily.ν
  exact (sticky_meas X hs).ennreal_ofReal.lintegral_prod_left'

lemma mass_mono (F : PFamily S) (n : ℕ) (s : Sample S) (E : Set Cut) (ω : S) :
    stickyMass X F n s E ω ≤ stickyMass X F n s univ ω := by
  unfold stickyMass
  rw [Measure.restrict_univ]
  exact setLIntegral_le_lintegral _ _

/-- The range of the free continuation when its values are at most 50 R. -/
lemma range_calm {ω : S} (hn : Graphical.good (X.N ω)) {T R N t : ℝ} (hN : X.α * N = T)
    (h : ∀ s ∈ Icc 0 T, ∀ x : ℤ, |(x : ℝ)| ≤ 32 * R + 5 → |X.score 0 s 0 x ω| ≤ 50 * R)
    (h0 : 0 < t) (h1 : t < N) {z : ℤ} (hz : |(z : ℝ)| ≤ 32 * R) :
    cutRange X ω (N - t).toNNReal z ≤ 2 + 100 * R := by
  have hα := X.pos
  have e : X.physical (X.α * (N - t)) = (N - t).toNNReal := by
    rw [Diagram.physical,mul_div_cancel_left₀ _ hα.ne']
  have hs : X.α * (N - t) ∈ Icc 0 T := ⟨mul_nonneg hα.le (by linarith),by nlinarith⟩
  have e' (a b c : ℝ) : X.d * |a - b| = |X.d * a - c - (X.d * b - c)| := by
    rw [show X.d * a - c - (X.d * b - c) = X.d * (a - b) by ring,abs_mul,abs_of_pos (root_pos X)]
  unfold cutRange
  refine add_le_add (by linarith [root_le_one X]) (Finset.sup'_le _ _ fun y hy => ?_)
  rw [Finset.mem_Icc] at hy
  have hyz : |(y : ℝ) - z| ≤ 2 := by
    have a : ((z - 2 : ℤ) : ℝ) ≤ y := by exact_mod_cast hy.1
    have b : (y : ℝ) ≤ ((z + 2 : ℤ) : ℝ) := by exact_mod_cast hy.2
    push_cast at a b
    exact abs_le.2 ⟨by linarith,by linarith⟩
  have hy' : |(y : ℝ)| ≤ 32 * R + 5 := by
    have := abs_sub_abs_le_abs_sub (y : ℝ) z
    linarith
  have a := h _ hs y hy'
  have b := h _ hs z (by linarith)
  rw [score_cont X hn,e] at a b
  change X.d * |cont (X.N ω) (X.B ω) (N - t).toNNReal y -
    cont (X.N ω) (X.B ω) (N - t).toNNReal z| ≤ 100 * R
  rw [e' _ _ (X.drift * (X.α * (N - t)))]
  exact (abs_sub _ _).trans (by linarith)

/-- **The crude bound for T_N.** -/
theorem mass_tail (hG : GoodSetP X.law X.N X.B hor good) {n : ℕ} {l : Ordered.Offers}
    (h1 : 1 ≤ X.α * hor n) (hl : StartsIn (X.α * hor n) l) {y : ℝ} (hy : 0 ≤ y) :
    X.law {ω | ENNReal.ofReal (10 ^ 8 * (X.α * hor n + y) ^ 4) <
      stickyMass X (stickyFamily X hor good) n ((stickyFamily X hor good).sample n l) univ ω} ≤
      ENNReal.ofReal (300 * Real.exp (-2 * y)) := by
  have hα := X.pos
  have hT0 : 0 < X.α * hor n := by linarith
  have hh : 0 < hor n := pos_of_mul_pos_right hT0 hα.le
  have hs := regular X hG hh.le l
  set F := stickyFamily X hor good with hF
  set s := F.sample n l
  set T := X.α * hor n with hT
  set R := T + y with hR
  have hR1 : 1 ≤ R := by linarith
  have hdiv : T / X.α = hor n := by rw [hT,mul_div_cancel_left₀ _ hα.ne']
  have key := CutWitness.cutSizes S X T y hT0.le hy hR1 l hl
  set E := {ω | ¬ (PriceSample.reachVal (X.N ω) (X.B ω) (X.physical T) (T / X.α) l ≤ 31 * (T + y) ∧
          ∀ s ∈ Icc 0 T, ∀ x : ℤ, |(x : ℝ)| ≤ 32 * (T + y) + 5 →
            |X.score 0 s 0 x ω| ≤ 50 * (T + y))}
  have hE : X.law E ≤ ENNReal.ofReal (300 * Real.exp (-2 * y)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top X.law E)]
    refine ENNReal.ofReal_le_ofReal (key.trans ?_)
    have a : 1 + R ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
    calc 300 * (1 + R) * Real.exp (-3 * R) ≤ 300 * Real.exp R * Real.exp (-3 * R) := by gcongr
      _ = 300 * Real.exp (-2 * R) := by rw [mul_assoc,← Real.exp_add]; ring_nf
      _ ≤ _ := by gcongr 300 * Real.exp ?_; linarith
  refine (measure_mono_ae ?_).trans hE
  filter_upwards [hG.2.1,CutWitness.cutPrice S X hor good hG n l fun k => (hl.2 k).1]
    with ω hω hp hbig
  by_contra hno
  obtain ⟨hr,hc⟩ := not_not.1 hno
  refine absurd hbig (not_lt.2 ?_)
  have hn := hG.2.2.1 ω hω
  have hreach : s.reach ω ≤ 31 * R := by
    have e : s.reach ω = PriceSample.reachVal (X.N ω) (X.B ω) (X.physical T) (T / X.α) l := by
      rw [Diagram.physical,hdiv]
      exact ite_eq_left hω
    rw [e]
    exact hr
  unfold stickyMass
  rw [Measure.restrict_univ]
  refine (cuts_bounded (α := F.α) (N := F.N n) (r := 32 * R) (by linarith)
    (c := ENNReal.ofReal (16 * (2 + 100 * R) ^ 2 + 2)) ?_).trans ?_
  · filter_upwards [hp,cuts_range F.α (F.N n)] with o ho ht h0
    obtain ⟨a,b,c⟩ := ho
    have hz : |(o.2 : ℝ)| ≤ 32 * R := by
      have := c (sticky_pos X hs (ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 h0)))
      linarith
    refine ⟨ENNReal.ofReal_le_ofReal (add_le_add (a.trans ?_) b),hz⟩
    have h2 := range_calm X hn rfl hc ht.1 ht.2 hz
    have h3 := (CutWitness.cutRange_pos X ω (hor n - o.1).toNNReal o.2).le
    gcongr
  · have e : ENNReal.ofReal F.α * ENNReal.ofReal (F.N n) = ENNReal.ofReal T :=
      (ENNReal.ofReal_mul hα.le).symm
    rw [e,← ENNReal.ofReal_mul hT0.le,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hTR : T ≤ R := by linarith
    calc _ ≤ (16 * (102 * R) ^ 2 + 2 * R ^ 2) * (R * (65 * R)) := by
          have a : 2 + 100 * R ≤ 102 * R := by linarith
          have b : (2 : ℝ) ≤ 2 * R ^ 2 := by nlinarith
          have c : 2 * (32 * R) + 1 ≤ 65 * R := by linarith
          gcongr
      _ = 10820290 * R ^ 4 := by ring
      _ ≤ _ := by gcongr; norm_num

/-- All moments of the total weight are at most powers of the sticky horizon. -/
theorem mass_moment {q : ℝ} (hq : 1 ≤ q) : ∃ B : ℝ, 0 < B ∧
    ∀ {S : Type*} [MeasurableSpace S] (X : Diagram S) (hor : ℕ → ℝ) (good : Set S),
      GoodSetP X.law X.N X.B hor good → ∀ (n : ℕ) (l : Ordered.Offers), 1 ≤ X.α * hor n →
        StartsIn (X.α * hor n) l →
          ∫⁻ ω, stickyMass X (stickyFamily X hor good) n
            ((stickyFamily X hor good).sample n l) univ ω ^ q ∂X.law ≤
              ENNReal.ofReal (B * (X.α * hor n) ^ (4 * q)) := by
  obtain ⟨B,hB,h⟩ := moment_of_tails hq
  refine ⟨B * (10 ^ 8) ^ q,by positivity,fun {S} _ X hor good hG n l h1 hl => ?_⟩
  have hh : 0 ≤ hor n := (pos_of_mul_pos_right (by linarith) X.pos.le).le
  refine (h X.law _ (10 ^ 8) (X.α * hor n) (mass_meas X (regular X hG hh l) _ n univ)
    (by positivity) h1 fun y hy => mass_tail X hG h1 hl hy).trans_eq ?_
  rw [mul_assoc]

end TetrominoDeposition.Mix.NearCuts
