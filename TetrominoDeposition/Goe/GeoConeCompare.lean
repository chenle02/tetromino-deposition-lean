/-
Le Chen. ConeModulus, fourth part: along an antidiagonal the growth gains at least as much as
the stationary height, when the best path to the right end may start along the left side.
-/
module

public import TetrominoDeposition.Goe.GeoTail.Flip
public import TetrominoDeposition.Goe.GeoTail.Walk
public import TetrominoDeposition.Goe.GeoConeStair
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Goe.GeoTail

variable {m n : ℕ}

/-- One step along the antidiagonal: the left-first gain, the growth, the bottom-first gain. -/
lemma cross_step (x : Slot m n → ℕ) (p q : ℕ) :
    height (noBot x) (p + 1) q + grow (cellsOf x) p (q + 1) ≤
        height (noBot x) p (q + 1) + grow (cellsOf x) (p + 1) q ∧
      height (noLeft x) p (q + 1) + grow (cellsOf x) (p + 1) q ≤
        height (noLeft x) (p + 1) q + grow (cellsOf x) p (q + 1) := by
  have key {m n : ℕ} (x : Slot m n → ℕ) (p q : ℕ) :
      height (noBot x) (p + 1) q + grow (cellsOf x) p (q + 1) ≤
        height (noBot x) p (q + 1) + grow (cellsOf x) (p + 1) q := by
    have := increments x p q
    omega
  refine ⟨key x p q, ?_⟩
  have h := key (flip x) q p
  have g (p q : ℕ) : grow (cellsOf (flip x)) q p = grow (cellsOf x) p q :=
    grow_flip (cellsOf x) p q
  rw [noBot_flip, height_flip, height_flip, g, g] at h
  exact h

/-- Several steps. -/
lemma cross_chain (x : Slot m n → ℕ) (p q k : ℕ) (d : ℕ) (hd : k + d ≤ q) :
    height (noBot x) (p + (k + d)) (q - (k + d)) + grow (cellsOf x) (p + k) (q - k) ≤
        height (noBot x) (p + k) (q - k) + grow (cellsOf x) (p + (k + d)) (q - (k + d)) ∧
      height (noLeft x) (p + k) (q - k) + grow (cellsOf x) (p + (k + d)) (q - (k + d)) ≤
        height (noLeft x) (p + (k + d)) (q - (k + d)) + grow (cellsOf x) (p + k) (q - k) := by
  induction d with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ d ih =>
    have a := ih (by omega)
    have s := cross_step x (p + (k + d)) (q - (k + (d + 1)))
    rw [show q - (k + (d + 1)) + 1 = q - (k + d) by omega,
      show p + (k + d) + 1 = p + (k + (d + 1)) by omega] at s
    omega

/-- **The comparison along the antidiagonal.** One event at the right end serves all pairs. -/
theorem cross_gain (x : Slot m n → ℕ) {p q b : ℕ} (hb : b ≤ q)
    (win : height (noLeft x) (p + b) (q - b) ≤ height (noBot x) (p + b) (q - b)) {k k' : ℕ}
    (hk : k ≤ k') (hk' : k' ≤ b) :
    height x (p + k') (q - k') + grow (cellsOf x) (p + k) (q - k) ≤
      height x (p + k) (q - k) + grow (cellsOf x) (p + k') (q - k') := by
  have top (k : ℕ) (hk : k ≤ b) : height x (p + k) (q - k) = height (noBot x) (p + k) (q - k) := by
    have c := cross_chain x p q k (b - k) (by omega)
    rw [show k + (b - k) = b by omega] at c
    rw [height_max]
    omega
  have c := cross_chain x p q k (k' - k) (by omega)
  rw [show k + (k' - k) = k' by omega] at c
  rw [top k (by omega), top k' hk']
  exact c.1

/-! ### The walk along the antidiagonal -/

lemma partSum_eq {b : ℕ} (z : ℕ → ℕ) (j : ℕ) (hj : j ≤ b) :
    partSum (fun i : Fin b => z i) j = ∑ i ∈ Finset.range j, (z i : ℝ) := by
  unfold partSum
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dite_eq_left (by have := Finset.mem_range.1 hi; omega)]

/-- Two sided: all partial sums of b geometric variables are within 40 t √b of their means. -/
lemma walk_near {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 9 / 10) {b : ℕ} (hb : 1 ≤ b) (t : ℝ) :
    Measure.pi (fun _ : Fin b => geo s)
        {y | ∃ j ≤ b, 40 * t * √b ≤ |partSum y j - j * mean s|} ≤
      ENNReal.ofReal (3 * Real.exp (-t)) := by
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have r1 : 1 ≤ √b := Real.one_le_sqrt.2 b1
  have r2 : √b ^ 2 = b := Real.sq_sqrt (by linarith)
  set x : ℝ := 1 / (40 * √b) with hx
  have x0 : 0 < x := by positivity
  have x1 : x ≤ 1 / 40 := by
    rw [hx]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have xb : 200 * b * x ^ 2 = 1 / 8 := by
    rw [hx, div_pow, mul_pow, r2]; field_simp; norm_num
  have xr : x * (40 * t * √b) = t := by rw [hx]; field_simp
  have w₁ := walk_max s0 s1 (x := x) (by rwa [abs_of_pos x0]) b t
  have w₂ := walk_max s0 s1 (x := -x) (by rwa [abs_neg, abs_of_pos x0]) b t
  rw [neg_sq] at w₂
  rw [xb] at w₁ w₂
  refine (measure_mono (t := {y : Fin b → ℕ | ∃ j ≤ b, t ≤ x * (partSum y j - j * mean s)} ∪
    {y | ∃ j ≤ b, t ≤ -x * (partSum y j - j * mean s)}) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add w₁ w₂).trans ?_))
  · rintro y ⟨j, hj, h⟩
    have h := mul_le_mul_of_nonneg_left h x0.le
    rw [xr] at h
    rcases abs_cases (partSum y j - j * mean s) with ⟨e, -⟩ | ⟨e, -⟩
    · exact .inl ⟨j, hj, by rwa [e] at h⟩
    · refine .inr ⟨j, hj, ?_⟩
      rw [e] at h; linarith
  · rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Real.exp (1 / 8 - t) = Real.exp (1 / 8) * Real.exp (-t) := by
      rw [← Real.exp_add]; ring_nf
    have e8 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := (1 / 8 : ℝ))
      (by rw [abs_of_pos] <;> norm_num))).2
    have := Real.exp_pos (-t)
    rw [e]
    nlinarith

/-- **The lower bound for the gains of the growth**, up to the exit at the right end. -/
theorem gain_tail {a c : ℝ} (ha : 0 < a ∧ a ≤ 9 / 10) (hc : 0 < c ∧ c ≤ 9 / 10) {p q b : ℕ}
    (hp : p + b ≤ m + 1) (hb1 : 1 ≤ b) (hb : b ≤ q) (hq : q ≤ n + 1) (t : ℝ) :
    model m n a c (a * c) {x | ∃ k k', k ≤ k' ∧ k' ≤ b ∧
        (grow (cellsOf x) (p + k') (q - k') : ℝ) - grow (cellsOf x) (p + k) (q - k) <
          ((k' : ℝ) - k) * (mean a - mean c) - 160 * t * √b} ≤
      model m n a c (a * c) {x | height (noBot x) (p + b) (q - b) ≤
        height (noLeft x) (p + b) (q - b)} + ENNReal.ofReal (6 * Real.exp (-t)) := by
  have s0 : 0 < a * c := mul_pos ha.1 hc.1
  have s1 : a * c < 1 := by nlinarith [ha.1, ha.2, hc.1, hc.2]
  have rp (l : Slot m n) : 0 ≤ ratio a c (a * c) l ∧ ratio a c (a * c) l < 1 := by
    rcases l with l | l | l
    exacts [⟨ha.1.le, by change a < 1; linarith [ha.2]⟩,
      ⟨hc.1.le, by change c < 1; linarith [hc.2]⟩, ⟨s0.le, s1⟩]
  have pr (l : Slot m n) : IsProbabilityMeasure (geo (ratio a c (a * c) l)) :=
    geo_prob (rp l).1 (rp l).2
  let μ : Measure (Slot m n → ℕ) := Measure.pi fun l => geo (ratio a c (a * c) l)
  let F := stairs (m := m) (n := n) (diag p q) (p + b)
  have hF : MeasurePreserving F μ μ :=
    stairs_preserving _ (fun l => 1 - ratio a c (a * c) l) (ratio a c (a * c))
      (fun l => by linarith [(rp l).2]) (fun l => (rp l).1) (fun l k => geo_singleton _ k)
      (fun i j => rfl) _ _
  have ind : iIndepFun (fun (l : Slot m n) (x : Slot m n → ℕ) => x l) μ :=
    iIndepFun_pi (X := fun _ : Slot m n => (id : ℕ → ℕ)) fun _ => aemeasurable_id
  have law (s : ℝ) (g : Fin b → Slot m n) (hg : Function.Injective g)
      (e : ∀ i, ratio a c (a * c) (g i) = s) :
      MeasurePreserving (fun x i => F x (g i)) μ (Measure.pi fun _ : Fin b => geo s) := by
    have h := (iIndepFun_iff_map_fun_eq_pi_map
      fun i => (measurable_pi_apply (g i)).aemeasurable).1 (ind.precomp hg)
    have hm : MeasurePreserving (fun (x : Slot m n → ℕ) i => x (g i)) μ
        (Measure.pi fun _ : Fin b => geo s) := by
      refine ⟨Measurable.of_eval fun i => measurable_pi_apply _, h.trans ?_⟩
      refine congrArg Measure.pi (funext fun i => ?_)
      rw [(measurePreserving_eval (fun l => geo (ratio a c (a * c) l)) (g i)).map_eq, e]
    exact hm.comp hF
  have lU := law a (fun i => bot (p + i)) (fun i j h => by
    have := (ofNat_inj (k := m) (by omega) (by omega)).1 (Sum.inl.inj h)
    exact Fin.ext (by omega)) fun i => rfl
  have lV := law c (fun i => left (q - 1 - i)) (fun i j h => by
    have := (ofNat_inj (k := n) (by omega) (by omega)).1 (Sum.inl.inj (Sum.inr.inj h))
    exact Fin.ext (by omega)) fun i => rfl
  let A (s : ℝ) : Set (Fin b → ℕ) := {y | ∃ j ≤ b, 40 * t * √b ≤ |partSum y j - j * mean s|}
  have mA (s : ℝ) : MeasurableSet (A s) := (A s).to_countable.measurableSet
  have wU := (lU.measure_preimage (mA a).nullMeasurableSet).trans_le (walk_near ha.1.le ha.2 hb1 t)
  have wV := (lV.measure_preimage (mA c).nullMeasurableSet).trans_le (walk_near hc.1.le hc.2 hb1 t)
  have e6 : ENNReal.ofReal (6 * Real.exp (-t)) =
      ENNReal.ofReal (3 * Real.exp (-t)) + ENNReal.ofReal (3 * Real.exp (-t)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  rw [e6]
  change μ _ ≤ μ _ + _
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add wU wV))))
  rintro x ⟨k, k', hk, hk', h⟩
  by_contra hn
  simp only [mem_union, not_or] at hn
  obtain ⟨n₁, n₂, n₃⟩ := hn
  have win : height (noLeft x) (p + b) (q - b) ≤ height (noBot x) (p + b) (q - b) :=
    (not_le.1 n₁).le
  have g := cross_gain x hb win hk hk'
  have near (s : ℝ) (z : ℕ → ℕ) (hz : (fun i : Fin b => z i) ∉ A s) (j : ℕ) (hj : j ≤ b) :
      |∑ i ∈ Finset.range j, (z i : ℝ) - j * mean s| < 40 * t * √b := by
    rw [← partSum_eq z j hj]
    exact not_le.1 fun h => hz ⟨j, hj, h⟩
  have u₁ := abs_lt.1 (near a (fun i => F x (bot (p + i))) n₂ k (by omega))
  have u₂ := abs_lt.1 (near a (fun i => F x (bot (p + i))) n₂ k' hk')
  have v₁ := abs_lt.1 (near c (fun i => F x (left (q - 1 - i))) n₃ k (by omega))
  have v₂ := abs_lt.1 (near c (fun i => F x (left (q - 1 - i))) n₃ k' hk')
  have d₁ := diag_reads x hp hb hq k (by omega)
  have d₂ := diag_reads x hp hb hq k' hk'
  have d₁ := congrArg (Nat.cast : ℕ → ℝ) d₁
  have d₂ := congrArg (Nat.cast : ℕ → ℝ) d₂
  have g : ((height x (p + k') (q - k') + grow (cellsOf x) (p + k) (q - k) : ℕ) : ℝ) ≤
    (height x (p + k) (q - k) + grow (cellsOf x) (p + k') (q - k') : ℕ) := by exact_mod_cast g
  push_cast at d₁ d₂ g
  change _ + ∑ i ∈ Finset.range k, ((F x (left (q - 1 - i)) : ℕ) : ℝ) =
    _ + ∑ i ∈ Finset.range k, ((F x (bot (p + i)) : ℕ) : ℝ) at d₁
  change _ + ∑ i ∈ Finset.range k', ((F x (left (q - 1 - i)) : ℕ) : ℝ) =
    _ + ∑ i ∈ Finset.range k', ((F x (bot (p + i)) : ℕ) : ℝ) at d₂
  linarith [u₁.1, u₁.2, u₂.1, u₂.2, v₁.1, v₁.2, v₂.1, v₂.2]

end TetrominoDeposition.Goe.GeoTail
