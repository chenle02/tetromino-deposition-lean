/-
Le Chen. T:goe-flat by the short route: the two targets on agreement, from the
coupling and the estimate at dyadic durations, and by scaling at the others.
-/
module

public import TetrominoDeposition.Goe.GeoAgreement

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal Topology

namespace TetrominoDeposition.Goe
namespace Geo

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure T}
  [IsProbabilityMeasure μ] {w : T → Weights} {φ : ℕ → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k : ℝ → Ω → ℝ → ℝ → ℝ}

/-- Agreement at one duration, for all pairs with both points near the interval. -/
def Agrees (P : Measure Ω) (k : ℝ → Ω → ℝ → ℝ → ℝ) (C c h : ℝ) : Prop :=
  ∀ M R : ℝ, 1 ≤ M → 1 ≤ R → ∀ (n : ℕ) (a b : Fin n → ℝ), n ≤ 3 →
    (∀ i, a i ≤ b i ∧ b i - a i ≤ M * h ^ (2 / 3 : ℝ)) →
    (Pairwise fun i j => Disjoint
      (Icc (a i - R * h ^ (2 / 3 : ℝ)) (b i + R * h ^ (2 / 3 : ℝ)))
      (Icc (a j - R * h ^ (2 / 3 : ℝ)) (b j + R * h ^ (2 / 3 : ℝ)))) →
    ∃ (S : Type) (_ : MeasurableSpace S) (U : Measure S) (_ : IsProbabilityMeasure U)
      (κ : S → ℝ → ℝ → ℝ) (copy : Fin n → S → ℝ → ℝ → ℝ),
      (∀ θ, Continuous (uncurry (κ θ))) ∧ (∀ i θ, Continuous (uncurry (copy i θ))) ∧
      IdentDistrib κ (k h) U P ∧ (∀ i, IdentDistrib (copy i) (k h) U P) ∧
      iIndepFun copy U ∧
      U {θ | ¬ ∀ i, ∀ z ∈ Region (a i) (b i) (√R * h ^ (2 / 3 : ℝ)),
          κ θ z.1 z.2 = copy i θ z.1 z.2}
        ≤ ENNReal.ofReal (C * (M + 1) * Real.exp (-(c * R ^ c)))

/-- Disjoint enlarged intervals are ordered with a gap. -/
lemma gap {a b a' b' d : ℝ} (hd : 0 ≤ d) (h : a ≤ b) (h' : a' ≤ b')
    (dis : Disjoint (Icc (a - d) (b + d)) (Icc (a' - d) (b' + d))) :
    b + 2 * d < a' ∨ b' + 2 * d < a := by
  by_contra hn
  push Not at hn
  have h₁ : max (a - d) (a' - d) ∈ Icc (a - d) (b + d) :=
    ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
  exact disjoint_left.1 dis h₁ ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩

/-- The final form of the error. -/
lemma tail_form {κ K M R : ℝ} (κ₀ : 0 < κ) (K₀ : 0 < K) (hM : 1 ≤ M) (hR : 1 ≤ R) :
    3 * (K * (M + 2 * √R + 3) * Real.exp (-(κ * R ^ 2))) ≤
      30 * K / κ * (M + 1) * Real.exp (-(min (κ / 2) 1 * R ^ min (κ / 2) 1)) := by
  set c := min (κ / 2) 1 with hc
  have c₀ : 0 < c := lt_min (by positivity) one_pos
  have c₁ : c ≤ 1 := min_le_right _ _
  have c₂ : c ≤ κ / 2 := min_le_left _ _
  have R₂ : R ^ c ≤ R := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR c₁
  have RR : R ≤ R ^ 2 := by nlinarith
  have s₁ : √R ≤ R := by
    rw [Real.sqrt_le_left (by linarith)]; exact RR
  have e₁ : c * R ^ c ≤ κ / 2 * R ^ 2 := by
    have : 0 ≤ R ^ c := by positivity
    calc c * R ^ c ≤ κ / 2 * R ^ c := by gcongr
      _ ≤ κ / 2 * R ^ 2 := by gcongr; exact R₂.trans RR
  have e₂ : κ / 2 * R ≤ Real.exp (κ / 2 * R ^ 2) := by
    have := Real.add_one_le_exp (κ / 2 * R ^ 2)
    have : κ / 2 * R ≤ κ / 2 * R ^ 2 := by gcongr
    linarith
  have e₃ : Real.exp (-(κ * R ^ 2)) =
      Real.exp (-(κ / 2 * R ^ 2)) * Real.exp (-(κ / 2 * R ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e₄ : R * Real.exp (-(κ / 2 * R ^ 2)) ≤ 2 / κ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) κ₀]
    linarith
  have e₅ : Real.exp (-(κ / 2 * R ^ 2)) ≤ Real.exp (-(c * R ^ c)) :=
    Real.exp_le_exp.2 (by linarith)
  have s₂ : M + 2 * √R + 3 ≤ 5 * (M + 1) * R := by nlinarith
  have x₀ := Real.exp_pos (-(κ / 2 * R ^ 2))
  calc 3 * (K * (M + 2 * √R + 3) * Real.exp (-(κ * R ^ 2)))
      ≤ 3 * (K * (5 * (M + 1) * R) * Real.exp (-(κ * R ^ 2))) := by gcongr
    _ = 15 * K * (M + 1) * (R * Real.exp (-(κ / 2 * R ^ 2))) * Real.exp (-(κ / 2 * R ^ 2)) := by
        rw [e₃]; ring
    _ ≤ 15 * K * (M + 1) * (2 / κ) * Real.exp (-(c * R ^ c)) := by gcongr
    _ = _ := by ring

theorem agrees_dyadic (hC : PassageComposition) (hP : PointTail) (hM : LatticeModulus)
    (hS : LatticeStrip) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ (T Ω : Type) [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T)
        [IsProbabilityMeasure μ] (w : T → Weights) (φ : ℕ → ℕ) (P : Measure Ω)
        [IsProbabilityMeasure P] (k : ℝ → Ω → ℝ → ℝ → ℝ), FairWeights μ w → GeoLimit μ w φ P k →
        ∀ h : ℝ, IsDyadic h → 0 < h → h ≤ 1 → Agrees P k C c h := by
  obtain ⟨κ, K, R₀, κ₀, K₀, hR₀, est⟩ := field_agree hC hP hS
  set c := min (κ / 2) 1 with hc
  have c₀ : 0 < c := lt_min (by positivity) one_pos
  have c₁ : c ≤ 1 := min_le_right _ _
  refine ⟨30 * K / κ + Real.exp (c * R₀), c, by positivity, c₀, c₁, ?_⟩
  intro T Ω _ _ μ _ w φ P _ k hw H h dy h₀ h₁ M R M₁ R₁ n a b hn len dis
  set Q : ℝ := h ^ (2 / 3 : ℝ) with hQ
  have Q₀ : 0 < Q := by positivity
  set η : ℝ := 3 / 4 * R * Q with hη
  let Good (m : ℕ) : Prop := ∀ i j : Fin n, i ≠ j →
    rightWall (b i) η m ≤ leftWall (a j) η m ∨ rightWall (b j) η m ≤ leftWall (a i) η m
  let D (m i : ℕ) : Set (ℤ × ℤ) := {p | Good m ∧ ∃ hi : i < n,
    wall (leftWall (a ⟨i, hi⟩) η m) p.2 < p.1 ∧ p.1 < wall (rightWall (b ⟨i, hi⟩) η m) p.2}
  have hD (m : ℕ) : Pairwise fun i j => Disjoint (D m i) (D m j) := by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro p ⟨g, hi, i₁, i₂⟩ ⟨-, hj, j₁, j₂⟩
    have := g ⟨i, hi⟩ ⟨j, hj⟩ fun e => hij (congrArg Fin.val e)
    unfold wall at *
    omega
  have good : ∀ᶠ m in atTop, Good m := by
    filter_upwards [units_eventually dy h₀ (4 / ell)] with m ⟨_, Y, Y₁, Y₂, _, _, _, hU⟩ i j hij
    have l₀ := ell_pos
    have U₀ := unit_pos m
    have big : 1 ≤ R * Q * unit m / 4 := by
      rw [div_le_iff₀ l₀] at Y₁
      have : Y ≤ Y ^ 2 := by nlinarith
      have : 4 ≤ ell * Y ^ 2 := by nlinarith
      have : 4 ≤ R * (ell * Y ^ 2) := by nlinarith
      rw [mul_assoc, hU]
      linarith
    have order {x y : ℝ} (h : x + 2 * (R * Q) < y) : rightWall x η m ≤ leftWall y η m := by
      have f₁ := Int.ceil_lt_add_one ((x + η) * unit m)
      have f₂ := Int.lt_floor_add_one ((y - η) * unit m)
      have := mul_lt_mul_of_pos_right h U₀
      have e : η * unit m = 3 * (R * Q * unit m / 4) := by rw [hη]; ring
      have : ((rightWall x η m : ℤ) : ℝ) < (leftWall y η m : ℤ) + 1 := by
        unfold rightWall leftWall
        linarith
      exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
    exact (gap (by positivity) (len i).1 (len j).1 (dis hij)).imp order order
  obtain ⟨ν, pν, i₁, i₂, agree⟩ := H.coupling hw hP hM dy h₀ h₁ (fun m => D (φ m))
    fun m => hD (φ m)
  refine ⟨ℕ → Family, inferInstance, ν, pν, fun e => join (e 0), fun i e => join (e (i + 1)),
    fun e => join_continuous _, fun i e => join_continuous _, i₁ 0, fun i => i₁ _, i₂ n, ?_⟩
  have goal₀ : 0 ≤ Real.exp (-(c * R ^ c)) := (Real.exp_pos _).le
  rcases lt_or_ge R R₀ with small | large
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have e₁ : c * R ^ c ≤ c * R₀ := by
      gcongr
      refine le_trans ?_ small.le
      simpa using Real.rpow_le_rpow_of_exponent_le R₁ c₁
    calc (1 : ℝ) = Real.exp (c * R₀) * 1 * Real.exp (-(c * R₀)) := by
          rw [mul_one, ← Real.exp_add]; simp
      _ ≤ (30 * K / κ + Real.exp (c * R₀)) * (M + 1) * Real.exp (-(c * R ^ c)) := by
          gcongr
          · linarith [show 0 < 30 * K / κ by positivity]
          · linarith
  · have each (i : Fin n) : ν {e | ¬ ∀ z ∈ Region (a i) (b i) (√R * Q),
        join (e 0) z.1 z.2 = join (e (i + 1)) z.1 z.2} ≤
          ENNReal.ofReal (K * (M + 2 * √R + 3) * Real.exp (-(κ * R ^ 2))) := by
      obtain ⟨N, hN⟩ := exists_nat_ge (|a i| + |b i| + √R * Q)
      have na := abs_nonneg (a i)
      have nb := abs_nonneg (b i)
      have la := neg_abs_le (a i)
      have lb := le_abs_self (b i)
      have inside {x : ℝ} (hx : x ∈ Icc (a i - √R * Q) (b i + √R * Q)) :
          x ∈ Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      let F : Set (Square ((N : ℝ) + 1)) :=
        {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ Region (a i) (b i) (√R * Q)}
      refine (measure_mono ?_).trans (agree N i F _ ?_)
      · intro e he hn
        exact he fun z hz => hn (⟨z.1, inside hz.1⟩, ⟨z.2, inside hz.2.1⟩) hz
      · filter_upwards [H.mono.tendsto_atTop.eventually
          (est h M R (a i) (b i) dy h₀ M₁ large (len i).1 (len i).2),
          H.mono.tendsto_atTop.eventually good] with m hm g
        refine (measure_mono ?_).trans (hm Arrays arrayLaw common (fresh (D (φ m)) i) common_fair
          (fresh_fair (hD _) _) fun θ r l q₁ q₂ =>
            (fresh_on (show (r, l) ∈ D (φ m) i from ⟨g, i.2, q₁, q₂⟩) θ).symm)
        intro θ hθ hn
        exact hθ fun z hz => hn (z.1, z.2) hz
    have sub : {e : ℕ → Family | ¬ ∀ i : Fin n, ∀ z ∈ Region (a i) (b i) (√R * Q),
        join (e 0) z.1 z.2 = join (e (i + 1)) z.1 z.2} ⊆
        ⋃ i : Fin n, {e | ¬ ∀ z ∈ Region (a i) (b i) (√R * Q),
          join (e 0) z.1 z.2 = join (e (i + 1)) z.1 z.2} := by
      intro e he
      rw [mem_ofPred_eq, not_forall] at he
      exact mem_iUnion.2 he
    refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
    rw [tsum_fintype]
    refine (Finset.sum_le_sum fun i _ => each i).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have n₃ : (n : ℝ) ≤ 3 := by exact_mod_cast hn
    calc (n : ℝ) * (K * (M + 2 * √R + 3) * Real.exp (-(κ * R ^ 2)))
        ≤ 3 * (K * (M + 2 * √R + 3) * Real.exp (-(κ * R ^ 2))) := by gcongr
      _ ≤ _ := tail_form κ₀ K₀ M₁ R₁
      _ ≤ (30 * K / κ + Real.exp (c * R₀)) * (M + 1) * Real.exp (-(c * R ^ c)) := by
          gcongr
          linarith [Real.exp_pos (c * R₀)]

/-! ### The other durations -/

/-- Brownian scaling of a kernel. -/
def spread (s q : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := s * f (x / q) (y / q)

lemma spread_measurable (s q : ℝ) : Measurable (spread s q) :=
  Measurable.of_eval fun x => Measurable.of_eval fun y => by
    have h : Measurable fun f : ℝ → ℝ → ℝ => f (x / q) (y / q) :=
      (measurable_pi_apply (y / q)).comp (measurable_pi_apply (x / q))
    exact h.const_mul s

lemma spread_continuous (s q : ℝ) {f : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f)) :
    Continuous (uncurry (spread s q f)) :=
  (hf.comp (f := fun p : ℝ × ℝ => (p.1 / q, p.2 / q)) (by fun_prop)).const_mul s

omit [IsProbabilityMeasure P] in
lemma agrees_scaled {C c h : ℝ} (h₀ : 0 < h) (one : Agrees P k C c 1)
    (fill : ∀ ω, k h ω = spread (h ^ (1 / 3 : ℝ)) (h ^ (2 / 3 : ℝ)) (k 1 ω)) :
    Agrees P k C c h := by
  intro M R M₁ R₁ n a b hn len dis
  set q : ℝ := h ^ (2 / 3 : ℝ) with hq
  have q₀ : 0 < q := by positivity
  have len' (i : Fin n) : a i / q ≤ b i / q ∧ b i / q - a i / q ≤ M := by
    refine ⟨div_le_div_of_nonneg_right (len i).1 q₀.le, ?_⟩
    rw [← sub_div, div_le_iff₀ q₀]
    exact (len i).2
  have dis' : Pairwise fun i j : Fin n => Disjoint (Icc (a i / q - R) (b i / q + R))
      (Icc (a j / q - R) (b j / q + R)) := by
    intro i j hij
    refine disjoint_left.2 fun x hx hy =>
      disjoint_left.1 (dis hij) (show x * q ∈ Icc _ _ from ?_) ?_
    · have h₁ := mul_le_mul_of_nonneg_right hx.1 q₀.le
      have h₂ := mul_le_mul_of_nonneg_right hx.2 q₀.le
      rw [sub_mul, div_mul_cancel₀ _ q₀.ne'] at h₁
      rw [add_mul, div_mul_cancel₀ _ q₀.ne'] at h₂
      exact ⟨h₁, h₂⟩
    · have h₁ := mul_le_mul_of_nonneg_right hy.1 q₀.le
      have h₂ := mul_le_mul_of_nonneg_right hy.2 q₀.le
      rw [sub_mul, div_mul_cancel₀ _ q₀.ne'] at h₁
      rw [add_mul, div_mul_cancel₀ _ q₀.ne'] at h₂
      exact ⟨h₁, h₂⟩
  obtain ⟨S, _, U, _, κ, copy, c₁, c₂, d₁, d₂, ind, est⟩ := one M R M₁ R₁ n (fun i => a i / q)
    (fun i => b i / q) hn (by simpa only [Real.one_rpow, mul_one] using len')
    (by simpa only [Real.one_rpow, mul_one] using dis')
  have m := spread_measurable (h ^ (1 / 3 : ℝ)) q
  have ek : k h = spread (h ^ (1 / 3 : ℝ)) q ∘ k 1 := funext fill
  refine ⟨S, _, U, ‹_›, fun θ => spread (h ^ (1 / 3 : ℝ)) q (κ θ),
    fun i θ => spread (h ^ (1 / 3 : ℝ)) q (copy i θ), fun θ => spread_continuous _ _ (c₁ θ),
    fun i θ => spread_continuous _ _ (c₂ i θ), ?_, fun i => ?_, ind.comp _ fun _ => m, ?_⟩
  · rw [ek]; exact d₁.comp m
  · rw [ek]; exact (d₂ i).comp m
  · refine (measure_mono ?_).trans est
    intro θ hθ hn
    refine hθ fun i z hz => ?_
    refine congrArg (h ^ (1 / 3 : ℝ) * ·) (hn i (z.1 / q, z.2 / q) ?_)
    obtain ⟨z₁, z₂, z₃⟩ := hz
    have e (x : ℝ) (hx : x ∈ Icc (a i - √R * q) (b i + √R * q)) :
        x / q ∈ Icc (a i / q - √R * (1 : ℝ) ^ (2 / 3 : ℝ))
          (b i / q + √R * (1 : ℝ) ^ (2 / 3 : ℝ)) := by
      rw [Real.one_rpow, mul_one]
      constructor
      · rw [le_div_iff₀ q₀, sub_mul, div_mul_cancel₀ _ q₀.ne']; exact hx.1
      · rw [div_le_iff₀ q₀, add_mul, div_mul_cancel₀ _ q₀.ne']; exact hx.2
    refine ⟨e _ z₁, e _ z₂, ?_⟩
    rw [Real.one_rpow, mul_one, ← sub_div, abs_div, abs_of_pos q₀, div_le_iff₀ q₀]
    exact z₃

theorem agrees_all (hC : PassageComposition) (hP : PointTail) (hM : LatticeModulus)
    (hS : LatticeStrip) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (T Ω : Type) [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T)
        [IsProbabilityMeasure μ] (w : T → Weights) (φ : ℕ → ℕ) (P : Measure Ω)
        [IsProbabilityMeasure P] (k : ℝ → Ω → ℝ → ℝ → ℝ), FairWeights μ w → GeoLimit μ w φ P k →
        ∀ h : ℝ, 0 < h → h ≤ 1 → Agrees P k C c h := by
  obtain ⟨C, c, C₀, c₀, -, all⟩ := agrees_dyadic hC hP hM hS
  refine ⟨C, c, C₀, c₀, ?_⟩
  intro T Ω _ _ μ _ w φ P _ k hw H h h₀ h₁
  by_cases dy : IsDyadic h
  · exact all T Ω μ w φ P k hw H h dy h₀ h₁
  · refine agrees_scaled h₀
      (all T Ω μ w φ P k hw H 1 ⟨1, 0, by norm_num⟩ one_pos le_rfl) fun ω => ?_
    exact funext fun x => funext fun y => H.filled h h₀ (fun e => dy e.1) ω x y

/-! ### The two targets -/

/-- **T7, output intervals.** -/
theorem limitAgreement (hC : PassageComposition) (hP : PointTail) (hM : LatticeModulus)
    (hS : LatticeStrip) : LimitAgreement := by
  obtain ⟨C, c, C₀, c₀, all⟩ := agrees_all hC hP hM hS
  intro T Ω _ _ μ _ w φ P _ k hw H
  refine ⟨C, c, 1 / 2, C₀, c₀, by norm_num, by norm_num, ?_⟩
  intro h M R h₀ h₁ M₁ R₁ n a b hn len dis
  obtain ⟨S, _, U, _, κ, copy, c₁, c₂, d₁, d₂, ind, est⟩ :=
    all T Ω μ w φ P k hw H h h₀ h₁ M R M₁ R₁ n a b hn len dis
  refine ⟨S, _, U, ‹_›, κ, copy, c₁, c₂, d₁, d₂, ind, (measure_mono ?_).trans est⟩
  intro θ hθ hn
  refine hθ fun i y hy x hx => hn i (x, y) ?_
  rw [← Real.sqrt_eq_rpow] at hx
  have := abs_le.1 hx
  have d₀ : 0 ≤ √R * h ^ (2 / 3 : ℝ) := by positivity
  exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩, hx⟩

/-- **T7, input intervals.** -/
theorem limitAgreementReverse (hC : PassageComposition) (hP : PointTail) (hM : LatticeModulus)
    (hS : LatticeStrip) : LimitAgreementReverse := by
  obtain ⟨C, c, C₀, c₀, all⟩ := agrees_all hC hP hM hS
  intro T Ω _ _ μ _ w φ P _ k hw H
  refine ⟨C, c, 1 / 2, C₀, c₀, by norm_num, by norm_num, ?_⟩
  intro h M R h₀ h₁ M₁ R₁ n a b hn len dis
  obtain ⟨S, _, U, _, κ, copy, c₁, c₂, d₁, d₂, ind, est⟩ :=
    all T Ω μ w φ P k hw H h h₀ h₁ M R M₁ R₁ n a b hn len dis
  have m : Measurable fun (f : ℝ → ℝ → ℝ) (x y : ℝ) => f y x :=
    Measurable.of_eval fun x => Measurable.of_eval fun y =>
      (measurable_pi_apply x).comp (measurable_pi_apply y)
  refine ⟨S, _, U, ‹_›, fun θ x y => κ θ y x, fun i θ x y => copy i θ y x,
    fun θ => (c₁ θ).comp continuous_swap, fun i θ => (c₂ i θ).comp continuous_swap, d₁.comp m,
    fun i => (d₂ i).comp m, ind.comp _ fun _ => m, (measure_mono ?_).trans est⟩
  intro θ hθ hn
  refine hθ fun i y hy x hx => hn i (y, x) ?_
  rw [← Real.sqrt_eq_rpow] at hx
  have := abs_le.1 hx
  have d₀ : 0 ≤ √R * h ^ (2 / 3 : ℝ) := by positivity
  exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩,
    by rw [abs_sub_comm]; exact hx⟩

end Geo
end TetrominoDeposition.Goe
