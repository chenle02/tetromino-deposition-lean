/-
Le Chen. The maximal bound for two-sided Brownian motion, proof of Goe.LineMaximal: the first
crossing of a level on a finite grid, then dyadic grids and continuity. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.BrownianLineTarget
import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe.Line

variable {S : Type} [MeasurableSpace S] {Q : Measure S} {V : ℝ≥0} {B : S → ℝ → ℝ}

/-! ### Symmetries -/

lemma value_meas (hB : LineBrownian Q V B) (x : ℝ) : Measurable fun s => B s x :=
  (measurable_pi_apply x).comp hB.measurable

lemma line_neg (hB : LineBrownian Q V B) : LineBrownian Q V fun s x => -B s x where
  measurable := measurable_pi_iff.2 fun x => (value_meas hB x).neg
  continuous s := (hB.continuous s).neg
  pinned s := by simp [hB.pinned]
  independent := hB.independent.neg
  gaussian x y h := by
    have := gaussianReal_neg (hB.gaussian x y h)
    rw [neg_zero] at this
    refine this.congr (.of_forall fun s => ?_)
    simp only [Pi.neg_apply]
    ring

lemma line_flip (hB : LineBrownian Q V B) : LineBrownian Q V fun s x => B s (-x) where
  measurable := measurable_pi_iff.2 fun x => value_meas hB (-x)
  continuous s := (hB.continuous s).comp continuous_neg
  pinned s := by simp [hB.pinned]
  independent n t ht := by
    have h := hB.independent n (fun i => -t i.rev) fun i j hij =>
      neg_le_neg (ht (Fin.rev_le_rev.2 hij))
    have := (h.precomp Fin.rev_injective).comp (fun _ x => -x) fun _ => measurable_neg
    convert this using 2 with i
    ext s
    simp [Fin.rev_succ, Fin.rev_castSucc]
  gaussian x y h := by
    have := gaussianReal_neg (hB.gaussian (-y) (-x) (neg_le_neg h))
    rw [neg_zero, show -x - -y = y - x by ring] at this
    refine this.congr (.of_forall fun s => ?_)
    simp only [Pi.neg_apply]
    ring

/-! ### The first crossing -/

/-- The exponential, with values in [0,∞]. -/
def expo (l z : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (l * z))

lemma expo_meas (l : ℝ) : Measurable (expo l) := by unfold expo; fun_prop

lemma expo_add (l a b : ℝ) : expo l (a + b) = expo l a * expo l b := by
  rw [expo, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; rfl

/-- The first k terms, continued by zero. -/
def pad (k : ℕ) (v : Finset.range k → ℝ) (i : ℕ) : ℝ :=
  if h : i ∈ Finset.range k then v ⟨i, h⟩ else 0

lemma pad_meas (k i : ℕ) : Measurable fun v => pad k v i := by
  unfold pad
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

theorem crossing {D : ℕ → S → ℝ} (mD : ∀ i, Measurable (D i)) (ind : iIndepFun D Q) {l b : ℝ}
    (hl : 0 ≤ l) (n : ℕ) (big : ∀ k ≤ n, 1 ≤ ∫⁻ s, expo l (∑ i ∈ Finset.Ico k n, D i s) ∂Q) :
    expo l b * Q {s | ∃ k ≤ n, b < ∑ i ∈ Finset.range k, D i s} ≤
      ∫⁻ s, expo l (∑ i ∈ Finset.range n, D i s) ∂Q := by
  classical
  let A (k : ℕ) : Set S := {s | b < ∑ i ∈ Finset.range k, D i s ∧
    ∀ j < k, ∑ i ∈ Finset.range j, D i s ≤ b}
  have mT (k : ℕ) : Measurable fun s => ∑ i ∈ Finset.range k, D i s :=
    Finset.measurable_fun_sum _ fun i _ => mD i
  have mA (k : ℕ) : MeasurableSet (A k) := by
    change MeasurableSet ({s | b < ∑ i ∈ Finset.range k, D i s} ∩
      {s | ∀ j < k, ∑ i ∈ Finset.range j, D i s ≤ b})
    refine (measurableSet_lt measurable_const (mT k)).inter ?_
    simp only [ofPred_forall]
    exact .iInter fun j => .iInter fun _ => measurableSet_le (mT j) measurable_const
  have one (k : ℕ) (hk : k ≤ n) :
      expo l b * Q (A k) ≤ ∫⁻ s in A k, expo l (∑ i ∈ Finset.range n, D i s) ∂Q := by
    -- the part up to k, as a function of the first k steps
    let W : Set (Finset.range k → ℝ) := {v | b < ∑ i ∈ Finset.range k, pad k v i ∧
      ∀ j < k, ∑ i ∈ Finset.range j, pad k v i ≤ b}
    have mP (j : ℕ) : Measurable fun v => ∑ i ∈ Finset.range j, pad k v i :=
      Finset.measurable_fun_sum _ fun i _ => pad_meas k i
    have mW : MeasurableSet W := by
      change MeasurableSet ({v | b < ∑ i ∈ Finset.range k, pad k v i} ∩
        {v | ∀ j < k, ∑ i ∈ Finset.range j, pad k v i ≤ b})
      refine (measurableSet_lt measurable_const (mP k)).inter ?_
      simp only [ofPred_forall]
      exact .iInter fun j => .iInter fun _ => measurableSet_le (mP j) measurable_const
    let f : (Finset.range k → ℝ) → ℝ≥0∞ :=
      W.indicator fun v => expo l (∑ i ∈ Finset.range k, pad k v i)
    let g : (Finset.Ico k n → ℝ) → ℝ≥0∞ := fun v => expo l (∑ i, v i)
    have mf : Measurable f := ((expo_meas l).comp (mP k)).indicator mW
    have mg : Measurable g := (expo_meas l).comp (by fun_prop)
    have dis : Disjoint (Finset.range k) (Finset.Ico k n) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      simp only [Finset.mem_range, Finset.mem_Ico] at hi hi'
      omega
    have indep := (ind.indepFun_finset _ _ dis mD).comp mf mg
    have pd (s : S) (j : ℕ) (hj : j ≤ k) : ∑ i ∈ Finset.range j,
        pad k (fun i : Finset.range k => D i s) i = ∑ i ∈ Finset.range j, D i s := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have : i ∈ Finset.range k :=
        Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le hj)
      simp only [pad, this, dite_true]
    have ef (s : S) : f (fun i : Finset.range k => D i s) =
        (A k).indicator (fun s => expo l (∑ i ∈ Finset.range k, D i s)) s := by
      have w : (fun i : Finset.range k => D i s) ∈ W ↔ s ∈ A k := by
        refine and_congr (by rw [pd s k le_rfl]) (forall_congr' fun j => forall_congr' fun hj => ?_)
        rw [pd s j hj.le]
      by_cases h : s ∈ A k
      · rw [indicator_of_mem h]
        simp only [f, indicator_of_mem (w.2 h), pd s k le_rfl]
      · rw [indicator_of_notMem h]
        simp only [f, indicator_of_notMem fun h' => h (w.1 h')]
    have eg (s : S) : g (fun i : Finset.Ico k n => D i s) =
        expo l (∑ i ∈ Finset.Ico k n, D i s) := by
      simp only [g]
      rw [Finset.sum_coe_sort (Finset.Ico k n) fun i => D i s]
    have prod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (mf.comp (measurable_pi_iff.2 fun i : Finset.range k => mD i))
      (mg.comp (measurable_pi_iff.2 fun i : Finset.Ico k n => mD i)) indep
    simp only [Pi.mul_apply, comp_apply, ef, eg] at prod
    calc expo l b * Q (A k) = ∫⁻ _ in A k, expo l b ∂Q := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ s in A k, expo l (∑ i ∈ Finset.range k, D i s) ∂Q := by
          refine setLIntegral_mono' (mA k) fun s hs => ?_
          exact ENNReal.ofReal_le_ofReal
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.1.le hl))
      _ = ∫⁻ s, (A k).indicator (fun s => expo l (∑ i ∈ Finset.range k, D i s)) s ∂Q :=
          (lintegral_indicator (mA k) _).symm
      _ ≤ (∫⁻ s, (A k).indicator (fun s => expo l (∑ i ∈ Finset.range k, D i s)) s ∂Q) *
            ∫⁻ s, expo l (∑ i ∈ Finset.Ico k n, D i s) ∂Q := le_mul_of_one_le_right' (big k hk)
      _ = ∫⁻ s, (A k).indicator (fun s => expo l (∑ i ∈ Finset.range k, D i s)) s *
            expo l (∑ i ∈ Finset.Ico k n, D i s) ∂Q := prod.symm
      _ = ∫⁻ s, (A k).indicator (fun s => expo l (∑ i ∈ Finset.range n, D i s)) s ∂Q := by
          refine lintegral_congr fun s => ?_
          by_cases h : s ∈ A k
          · rw [indicator_of_mem h, indicator_of_mem h, ← expo_add,
              Finset.sum_range_add_sum_Ico _ hk]
          · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
      _ = _ := lintegral_indicator (mA k) _
  have cover : {s | ∃ k ≤ n, b < ∑ i ∈ Finset.range k, D i s} ⊆
      ⋃ k ∈ Finset.range (n + 1), A k := by
    rintro s ⟨k, hk, h⟩
    have ex : ∃ k, b < ∑ i ∈ Finset.range k, D i s := ⟨k, h⟩
    refine mem_iUnion₂.2 ⟨Nat.find ex, ?_, Nat.find_spec ex, fun j hj =>
      not_lt.1 (Nat.find_min ex hj)⟩
    exact Finset.mem_range.2 (Nat.lt_succ_of_le ((Nat.find_min' ex h).trans hk))
  have disj : Pairwise (Disjoint on A) := by
    have lt (j k : ℕ) (h : j < k) : Disjoint (A j) (A k) :=
      Set.disjoint_left.2 fun s hs hs' => (hs'.2 j h).not_gt hs.1
    intro j k h
    rcases h.lt_or_gt with h | h
    · exact lt j k h
    · exact (lt k j h).symm
  calc _ ≤ expo l b * ∑ k ∈ Finset.range (n + 1), Q (A k) := by
        gcongr
        exact (measure_mono cover).trans (measure_biUnion_finset_le _ _)
    _ = ∑ k ∈ Finset.range (n + 1), expo l b * Q (A k) := Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), ∫⁻ s in A k, expo l (∑ i ∈ Finset.range n, D i s) ∂Q :=
        Finset.sum_le_sum fun k hk => one k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    _ = ∫⁻ s in ⋃ k ∈ Finset.range (n + 1), A k, expo l (∑ i ∈ Finset.range n, D i s) ∂Q :=
        (lintegral_biUnion_finset (fun i _ j _ h => disj h) (fun k _ => mA k) _).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-! ### One side, on a grid and on an interval -/

lemma expo_increment (hB : LineBrownian Q V B) {x y : ℝ} (h : x ≤ y) (l : ℝ) :
    ∫⁻ s, expo l (B s y - B s x) ∂Q = ENNReal.ofReal (Real.exp (V * (y - x) * l ^ 2 / 2)) := by
  have g := hB.gaussian x y h
  have e := mgf_gaussianReal g l
  rw [zero_mul, zero_add, NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 h)] at e
  have i : Integrable (fun s => Real.exp (l * (B s y - B s x))) Q := by
    have := integrable_exp_mul_gaussianReal (μ := 0) (v := V * (y - x).toNNReal) l
    rw [← g.map_eq] at this
    exact this.comp_aemeasurable g.aemeasurable
  rw [← e, mgf, ofReal_integral_eq_lintegral_ofReal i (.of_forall fun s => (Real.exp_pos _).le)]
  rfl

lemma up_grid (hB : LineBrownian Q V B) {x y b : ℝ} (h : 0 < V * (y - x)) (hb : 0 ≤ b)
    {n : ℕ} (hn : n ≠ 0) :
    Q {s | ∃ k ≤ n, b < B s (x + k * ((y - x) / n)) - B s x} ≤
      ENNReal.ofReal (Real.exp (-(b ^ 2 / (2 * V * (y - x))))) := by
  have hxy : x < y := by
    by_contra c
    exact (mul_nonpos_of_nonneg_of_nonpos V.coe_nonneg (by linarith)).not_gt h
  have n0 : (0 : ℝ) < n := by positivity
  let t (i : ℕ) : ℝ := x + i * ((y - x) / n)
  have st : 0 ≤ (y - x) / n := div_nonneg (by linarith) n0.le
  have ht : Monotone t := fun i j hij => by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact add_le_add_right (mul_le_mul_of_nonneg_right this st) x
  have t0 : t 0 = x := by simp [t]
  have tn : t n = y := by simp only [t]; field_simp; ring
  let D (i : ℕ) (s : S) : ℝ := B s (t (i + 1)) - B s (t i)
  have T (s : S) (k : ℕ) : ∑ i ∈ Finset.range k, D i s = B s (t k) - B s x := by
    have := Finset.sum_range_sub (fun i => B s (t i)) k
    rwa [t0] at this
  let l := b / (V * (y - x))
  have hl : 0 ≤ l := div_nonneg hb h.le
  have c := crossing (Q := Q) (D := D) (b := b)
    (fun i => (value_meas hB _).sub (value_meas hB _)) (hB.independent.nat ht) hl n fun k hk => by
      have e (s : S) : ∑ i ∈ Finset.Ico k n, D i s = B s (t n) - B s (t k) := by
        rw [Finset.sum_Ico_eq_sub _ hk, T, T]; ring
      simp only [e]
      rw [expo_increment hB (ht hk), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      have := sub_nonneg.2 (ht hk)
      positivity
  simp only [T] at c
  rw [tn, expo_increment hB hxy.le] at c
  have p : 0 < Real.exp (l * b) := Real.exp_pos _
  have q : ENNReal.ofReal (Real.exp (V * (y - x) * l ^ 2 / 2)) =
      expo l b * ENNReal.ofReal (Real.exp (-(b ^ 2 / (2 * V * (y - x))))) := by
    rw [expo, ← ENNReal.ofReal_mul p.le, ← Real.exp_add]
    congr 2
    have h' : (V : ℝ) ≠ 0 := left_ne_zero_of_mul h.ne'
    have h'' : y - x ≠ 0 := right_ne_zero_of_mul h.ne'
    simp only [l]
    field_simp
    ring
  rw [q] at c
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 p).ne' ENNReal.ofReal_ne_top).1 c

/-- A continuous function above a level somewhere on [x,y] is above it on every fine dyadic
grid. -/
lemma grid_reach {f : ℝ → ℝ} (hf : Continuous f) {x y b : ℝ} (hxy : x < y)
    (h : ∃ z ∈ Icc x y, b < f z) :
    ∃ m : ℕ, ∃ k : ℕ, k ≤ 2 ^ m ∧ b < f (x + k * ((y - x) / (2 ^ m : ℕ))) := by
  obtain ⟨z, hz, hb⟩ := h
  have d : 0 < y - x := sub_pos.2 hxy
  let w := (z - x) / (y - x)
  have w0 : 0 ≤ w := div_nonneg (sub_nonneg.2 hz.1) d.le
  have w1 : w ≤ 1 := (div_le_one d).2 (by linarith [hz.2])
  have lim : Tendsto (fun m : ℕ => (⌊w * 2 ^ m⌋₊ : ℝ) / 2 ^ m) atTop (𝓝 w) :=
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) w0).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  have lim' : Tendsto (fun m : ℕ => f (x + (⌊w * 2 ^ m⌋₊ : ℝ) / 2 ^ m * (y - x))) atTop
      (𝓝 (f z)) := by
    have : x + w * (y - x) = z := by simp only [w]; field_simp; ring
    rw [← this]
    exact (hf.tendsto _).comp ((lim.mul_const _).const_add x)
  obtain ⟨m, hm⟩ := (lim'.eventually_const_lt hb).exists
  refine ⟨m, ⌊w * 2 ^ m⌋₊, ?_, ?_⟩
  · refine Nat.floor_le_of_le (R := ℝ) ?_
    push_cast
    exact mul_le_of_le_one_left (by positivity) w1
  · convert hm using 2
    push_cast
    ring

theorem up_side (hB : LineBrownian Q V B) {x y b : ℝ} (h : 0 < V * (y - x)) (hb : 0 ≤ b) :
    Q {s | ∃ z ∈ Icc x y, b < B s z - B s x} ≤
      ENNReal.ofReal (Real.exp (-(b ^ 2 / (2 * V * (y - x))))) := by
  have hxy : x < y := by
    by_contra c
    exact (mul_nonpos_of_nonneg_of_nonpos V.coe_nonneg (by linarith)).not_gt h
  let A (m : ℕ) : Set S :=
    {s | ∃ k : ℕ, k ≤ 2 ^ m ∧ b < B s (x + k * ((y - x) / (2 ^ m : ℕ))) - B s x}
  have mono : Monotone A := by
    refine monotone_nat_of_le_succ fun m s hs => ?_
    obtain ⟨k, hk, hb⟩ := hs
    refine ⟨2 * k, ?_, ?_⟩
    · calc 2 * k ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 hk
        _ = 2 ^ (m + 1) := (pow_succ' 2 m).symm
    convert hb using 3
    push_cast
    rw [pow_succ]
    field_simp
  calc _ ≤ Q (⋃ m, A m) := measure_mono fun s hs => mem_iUnion.2
        (grid_reach (f := fun z => B s z - B s x) ((hB.continuous s).sub continuous_const) hxy hs)
    _ = ⨆ m, Q (A m) := mono.measure_iUnion
    _ ≤ _ := iSup_le fun m => up_grid hB h hb (n := 2 ^ m) (by simp)

/-! ### Both signs and both ends -/

theorem from_left (hB : LineBrownian Q V B) [IsProbabilityMeasure Q] {x y b : ℝ} (h : x ≤ y)
    (hb : 0 ≤ b) : Q {s | ∃ z ∈ Icc x y, b < |B s z - B s x|} ≤
      ENNReal.ofReal (2 * Real.exp (-(b ^ 2 / (2 * V * (y - x))))) := by
  rcases (mul_nonneg V.coe_nonneg (sub_nonneg.2 h)).eq_or_lt with e | p
  · refine prob_le_one.trans ?_
    rw [mul_assoc, ← e]
    simp
  · calc _ ≤ Q ({s | ∃ z ∈ Icc x y, b < B s z - B s x} ∪
          {s | ∃ z ∈ Icc x y, b < -B s z - -B s x}) := by
          refine measure_mono ?_
          rintro s ⟨z, hz, hs⟩
          rcases lt_abs.1 hs with c | c
          · exact .inl ⟨z, hz, c⟩
          · exact .inr ⟨z, hz, by linarith⟩
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add (up_side hB p hb) (up_side (line_neg hB) p hb)
      _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← two_mul]

theorem from_right (hB : LineBrownian Q V B) [IsProbabilityMeasure Q] {x y b : ℝ} (h : x ≤ y)
    (hb : 0 ≤ b) : Q {s | ∃ z ∈ Icc x y, b < |B s z - B s y|} ≤
      ENNReal.ofReal (2 * Real.exp (-(b ^ 2 / (2 * V * (y - x))))) := by
  have := from_left (line_flip hB) (neg_le_neg h) hb
  rw [show -x - -y = y - x by ring] at this
  refine (measure_mono ?_).trans this
  rintro s ⟨z, hz, hs⟩
  exact ⟨-z, ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩, by simpa using hs⟩

/-- **The maximal bound.** -/
theorem lineMaximal : LineMaximal := fun _ _ _ _ _ _ hB _ _ _ h hb =>
  ⟨from_left hB h hb, from_right hB h hb⟩

end TetrominoDeposition.Goe.Line
