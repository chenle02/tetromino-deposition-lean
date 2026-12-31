/-
Le Chen. T:sh-order, I3b. The uniform exponential tail via a geometric sequence of ages.
Book, Chapter 20. Adapts Sh.Strict.Ladder.
-/
module

public import TetrominoDeposition.Sh.UprightStrict.StepTail
public import TetrominoDeposition.Sh.UprightStrict.Slopes
public import TetrominoDeposition.Cell.ReflectRoute
public import TetrominoDeposition.Cell.Translations
public import Mathlib.Data.List.Count

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightStrict

open Graphical Cell Speed

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {g : ℝ → ℝ}

omit [MeasurableSpace Ω] in
lemma bond_score {ω : Ω} (hn : good (N ω)) (t : Time) (e : ℝ) (i : ℤ) :
    Upright.Equilibrium.bond N t e i ω = Upright.field N t e (i+1) ω - Upright.field N t e i ω + e := by
  rw [score_flow scoreMaxima hn, score_flow scoreMaxima hn]
  change flowOf (N ω) (line e) t (i+1) - flowOf (N ω) (line e) t i = _
  push_cast
  ring

/-- At ages at most X the bond passes M X with probability at most C e^{-cX}. -/
theorem short_tail (hC : Upright.Growth.Concentration.{u}) {U : ℝ} (hU : 0 ≤ U) :
    ∃ M C c : ℝ, 1 ≤ M ∧ 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
        Clocks P N → ∀ (t X : Time), 1 ≤ X → t ≤ X → ∀ v : ℝ, |v| ≤ U →
          P.real {ω | M * X < Upright.Equilibrium.bond N t v 0 ω} ≤ C * Real.exp (-(c * X)) := by
  obtain ⟨C, c, hC0, hc, H⟩ := hC U hU
  refine ⟨U + 4 * C + 2, 2 * C, c / 2, by linarith, by positivity, by positivity, ?_⟩
  intro Ω _ P _ N hN t X hX htX v hv
  have hX' : (1:ℝ) ≤ X := by exact_mod_cast hX
  have ht' : (t:ℝ) ≤ X := by exact_mod_cast htX
  have t0 : (0:ℝ) ≤ t := t.coe_nonneg
  let y : ℝ := (2 * C + 1) * X
  have hr : √((1 + (t:ℝ)) * Real.log (2 + (t:ℝ))) ≤ 1 + t := by
    rw [Real.sqrt_le_left (by positivity), pow_two]
    have := Real.log_le_sub_one_of_pos (show 0 < 2 + (t:ℝ) by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hy : C * √((1 + (t:ℝ)) * Real.log (2 + (t:ℝ))) ≤ y := by
    have := mul_le_mul_of_nonneg_left hr hC0.le
    simp only [y]
    nlinarith
  have hm : (X:ℝ) / 2 ≤ min (y^2 / (1 + (t:ℝ))) y := by
    have hy1 : (X:ℝ) ≤ y := by simp only [y]; nlinarith
    refine le_min ?_ (by linarith)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have one (i : ℤ) : P.real {ω | y < |Upright.field N t v i ω - t * Upright.Growth.speed P N v|} ≤
      C * Real.exp (-(c / 2 * X)) := by
    refine ((H Ω P N hN v hv t).2.2 i y hy).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hC0.le
    have := mul_le_mul_of_nonneg_left hm hc.le
    linarith
  let B : Set Ω := {ω | ¬ (good (N ω) ∧ exactDepth (N ω))}
  have hB : P.real B = 0 := by
    rw [measureReal_def, show P B = 0 from search_event hN]
    simp
  have sub : {ω | (U + 4 * C + 2) * X < Upright.Equilibrium.bond N t v 0 ω} ⊆
      ({ω | y < |Upright.field N t v 1 ω - t * Upright.Growth.speed P N v|} ∪
        {ω | y < |Upright.field N t v 0 ω - t * Upright.Growth.speed P N v|}) ∪ B := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, not_or, mem_ofPred_eq, not_lt, B, not_not] at hcon
    obtain ⟨⟨k1, k0⟩, k2⟩ := hcon
    have hω' : (U + 4 * C + 2) * X < Upright.Equilibrium.bond N t v 0 ω := hω
    rw [bond_score k2.1, zero_add] at hω'
    have a1 := (abs_le.1 k1).2
    have a0 := (abs_le.1 k0).1
    have := (abs_le.1 hv).2
    have : U ≤ U * X := by nlinarith
    simp only [y] at a1 a0
    linarith
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  rw [hB, add_zero]
  refine (measureReal_union_le _ _).trans ((add_le_add (one 1) (one 0)).trans (le_of_eq ?_))
  ring

/-- The failures along the ladder have a sum of order e^{-cX}. -/
lemma failures_sum {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ k : ℕ,
    ∑ i ∈ Finset.range k, (2 + X * A^i)^2 * Real.exp (-(ε * (X * 4^i))) ≤
      C * Real.exp (-(ε / 2 * X)) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * A^2) (show (1:ℝ) < 4 by norm_num)
  let D : ℝ := (Nat.factorial n) / (ε/4)^n
  let G : ℝ := 2 / (ε/4)^2
  have D0 : 0 < D := by positivity
  have G0 : 0 < G := by positivity
  refine ⟨9 * G * D * 2, by positivity, fun X hX k => ?_⟩
  have low {y : ℝ} (m : ℕ) (hy : 0 < y) : Real.exp (-y) ≤ (Nat.factorial m) / y^m := by
    rw [Real.exp_neg, ← one_div, one_div_le (Real.exp_pos _) (by positivity), one_div_div]
    exact Real.pow_div_factorial_le_exp y hy.le m
  have term (i : ℕ) : (2 + X * A^i)^2 * Real.exp (-(ε * (X * 4^i))) ≤
      9 * G * D * Real.exp (-(ε / 2 * X)) * (1/2)^i := by
    have Ai : 1 ≤ A^i := one_le_pow₀ hA
    have Fi : (1:ℝ) ≤ 4^i := one_le_pow₀ (by norm_num)
    have XA : 1 ≤ X * A^i := by nlinarith
    have p1 : (2 + X * A^i)^2 ≤ 9 * (X^2 * (A^2)^i) := by
      rw [← pow_mul, mul_comm 2 i, pow_mul, ← mul_pow]
      nlinarith
    have XF : X ≤ X * 4^i := by nlinarith
    have FX : (4:ℝ)^i ≤ X * 4^i := by nlinarith
    have e1 : Real.exp (-(ε * (X * 4^i))) ≤
        Real.exp (-(ε / 2 * X)) * (Real.exp (-(ε/4 * X)) * Real.exp (-(ε/4 * 4^i))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left XF hε.le, mul_le_mul_of_nonneg_left FX hε.le]
    have e2 : X^2 * Real.exp (-(ε/4 * X)) ≤ G := by
      have := low 2 (show 0 < ε/4 * X by positivity)
      calc _ ≤ X^2 * ((Nat.factorial 2 : ℕ) / (ε/4 * X)^2) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = G := by
          have : X ≠ 0 := by positivity
          simp only [G, Nat.factorial]
          field_simp
          norm_num
    have e3 : (A^2)^i * Real.exp (-(ε/4 * 4^i)) ≤ D * (1/2)^i := by
      have := low n (show 0 < ε/4 * 4^i by positivity)
      calc _ ≤ (A^2)^i * ((Nat.factorial n) / (ε/4 * 4^i)^n) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = D * (A^2 / 4^n)^i := by
          have e : (ε/4 * 4^i)^n = (ε/4)^n * ((4:ℝ)^n)^i := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i n]
          have h1 : (ε/4)^n ≠ 0 := by positivity
          have h2 : ((4:ℝ)^n)^i ≠ 0 := by positivity
          rw [e, div_pow (A^2) _ i]
          simp only [D]
          generalize (ε/4)^n = E at h1 ⊢
          generalize ((4:ℝ)^n)^i = F at h2 ⊢
          field_simp
        _ ≤ D * (1/2)^i := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ i) D0.le
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
    calc _ ≤ 9 * (X^2 * (A^2)^i) *
          (Real.exp (-(ε / 2 * X)) * (Real.exp (-(ε/4 * X)) * Real.exp (-(ε/4 * 4^i)))) :=
          mul_le_mul p1 e1 (Real.exp_pos _).le (by positivity)
      _ = 9 * Real.exp (-(ε / 2 * X)) *
          ((X^2 * Real.exp (-(ε/4 * X))) * ((A^2)^i * Real.exp (-(ε/4 * 4^i)))) := by ring
      _ ≤ 9 * Real.exp (-(ε / 2 * X)) * (G * (D * (1/2)^i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul e2 e3 (by positivity) G0.le) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun i _ => term i).trans ?_
  rw [← Finset.mul_sum]
  have hs : ∑ i ∈ Finset.range k, (1/2:ℝ)^i ≤ 2 := by
    have := Summable.sum_le_tsum (Finset.range k) (fun i _ => by positivity)
      summable_geometric_two
    rwa [tsum_geometric_two] at this
  calc _ ≤ 9 * G * D * Real.exp (-(ε / 2 * X)) * 2 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- The upper tail along the ladder, at every age. -/
theorem upper_tail (hC : Upright.Growth.Concentration.{u}) (hg : SpeedIs.{u} g) {lo hi U c₁ q : ℝ}
    {w b σ : ℕ → ℝ} (hr : Rungs g lo hi c₁ q w b σ) (hU : 0 ≤ U) (hl : -U ≤ lo) (hh : hi ≤ U) :
    ∃ M C c : ℝ, 1 ≤ M ∧ 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
        Clocks P N → ∀ (t X : Time), 1 ≤ X → ∀ e : ℝ, e ≤ lo →
          P.real {ω | M * X < Upright.Equilibrium.bond N t e 0 ω} ≤ C * Real.exp (-(c * X)) := by
  obtain ⟨c0, c1', q0, q1, hj⟩ := hr
  have inU {v : ℝ} (h : v ∈ Icc lo hi) : |v| ≤ U := abs_le.2 ⟨hl.trans h.1, h.2.trans hh⟩
  let A : ℝ≥0 := ⟨4 / q^2, by positivity⟩
  have hA : (A:ℝ) = 4 / q^2 := rfl
  have hA1 : (4:ℝ) ≤ A := by
    rw [hA, le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨M, C₀, c₀, hM, hC₀, hc₀, H₀⟩ := short_tail hC hU
  obtain ⟨C₂, c₂, hC₂, hc₂, H₂⟩ := ladder_step hC hg hU A.coe_nonneg
  let ε := c₂ * c₁^2
  have hε : 0 < ε := by positivity
  obtain ⟨C₃, hC₃, H₃⟩ := failures_sum hε (show (1:ℝ) ≤ A by linarith)
  -- the cost of the step to the rung i
  let f : Time → ℕ → ℝ := fun X i => (2 + X * (A:ℝ)^i)^2 * Real.exp (-(ε * (X * 4^i)))
  have cost (X : Time) (i : ℕ) : C₂ * (2 + ((X * A^i : Time):ℝ))^2 *
      Real.exp (-(c₂ * ((X * A^i : Time) * (c₁ * q^i)^2))) = C₂ * f X i := by
    have : (A:ℝ)^i * (q^i)^2 = 4^i := by
      rw [← pow_mul, mul_comm i 2, pow_mul, ← mul_pow, hA]
      field_simp
    have k : c₂ * ((X * A^i : Time) * (c₁ * q^i)^2) = ε * (X * 4^i) := by
      push_cast
      rw [← this]
      simp only [ε]
      ring
    rw [k]
    simp only [f]
    push_cast
    ring
  have age (X : Time) (hX : 1 ≤ X) (i : ℕ) : 1 ≤ X * A^i :=
    one_le_mul hX (one_le_pow₀ (by exact_mod_cast (show (1:ℝ) ≤ A by linarith)))
  have step (X : Time) (hX : 1 ≤ X) (i : ℕ) (T : Time) (h1 : X * A^i ≤ T) (h2 : T ≤ X * A^(i+1))
      (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts)
      (hN : Clocks P N) : P.real {ω | M * X < Upright.Equilibrium.bond N T (w (i+1)) 0 ω} ≤
        P.real {ω | M * X <
          Upright.Equilibrium.bond (fun ω => later (T - X * A^i) (N ω)) (X * A^i) (w i) 0 ω} +
          C₂ * f X i := by
    have hT : T - X * A^i + X * A^i = T := tsub_add_cancel_of_le h1
    have hR : ((T - X * A^i : Time):ℝ) ≤ A * ((X * A^i : Time):ℝ) := by
      have : T - X * A^i ≤ A * (X * A^i) := tsub_le_self.trans (h2.trans (le_of_eq (by ring)))
      exact_mod_cast this
    have q1i : c₁ * q^i ≤ 1 := by
      have := mul_le_mul c1' (pow_le_one₀ q0.le q1 : q^i ≤ 1) (by positivity) one_pos.le
      linarith
    have k := H₂ Ω P N hN (T - X * A^i) (X * A^i) (age X hX i) hR _ _ _ _ (c₁ * q^i)
      (by positivity) q1i (inU (hj (i+1)).1) (inU (hj i).2.1) (inU (hj i).1) (hj i).2.2 (M * X)
    rw [hT, cost] at k
    exact k
  have climb (X : Time) (hX : 1 ≤ X) (k : ℕ) : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N →
        P.real {ω | M * X < Upright.Equilibrium.bond N (X * A^k) (w k) 0 ω} ≤
          C₀ * Real.exp (-(c₀ * X)) + C₂ * ∑ i ∈ Finset.range k, f X i := by
    induction k with
    | zero =>
      intro Ω _ P _ N hN
      simpa using H₀ Ω P N hN X X hX le_rfl (w 0) (inU (hj 0).1)
    | succ k ih =>
      intro Ω _ P _ N hN
      have h1 : X * A^k ≤ X * A^(k+1) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ?_ (Nat.le_succ k)) zero_le
        exact_mod_cast (show (1:ℝ) ≤ A by linarith)
      refine (step X hX k _ h1 le_rfl Ω P N hN).trans ?_
      have := ih Ω P _ (later_clocks hN (X * A^(k+1) - X * A^k))
      rw [Finset.sum_range_succ]
      linarith
  let c := min c₀ (ε/2)
  refine ⟨M, C₀ + C₂ * C₃, c, hM, by positivity, lt_min hc₀ (by positivity), ?_⟩
  intro Ω _ P _ N hN t X hX e he
  have hX' : (1:ℝ) ≤ X := by exact_mod_cast hX
  -- the larger slope only raises the bond
  have raise (v : ℝ) (hv : e ≤ v) : P.real {ω | M * X < Upright.Equilibrium.bond N t e 0 ω} ≤
      P.real {ω | M * X < Upright.Equilibrium.bond N t v 0 ω} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [search_event hN] with ω hω
    intro h
    exact lt_of_lt_of_le h (line_order hω.1 t hv 0)
  have ex1 : Real.exp (-(c₀ * X)) ≤ Real.exp (-(c * X)) := Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))
  have ex2 : Real.exp (-(ε/2 * X)) ≤ Real.exp (-(c * X)) := Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))
  have E0 := Real.exp_pos (-(c * X))
  rcases le_total t X with htX | htX
  · refine (raise (w 0) (he.trans (hj 0).1.1)).trans ?_
    refine (H₀ Ω P N hN t X hX htX (w 0) (inU (hj 0).1)).trans ?_
    have := mul_le_mul_of_nonneg_left ex1 hC₀.le
    have : 0 ≤ C₂ * C₃ * Real.exp (-(c * X)) := by positivity
    linarith
  · have hX0 : (0:ℝ) < X := by linarith
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near
      (show (1:ℝ) ≤ t / X by rw [le_div_iff₀ hX0, one_mul]; exact_mod_cast htX)
      (show (1:ℝ) < A by linarith)
    have h1 : X * A^k ≤ t := by
      rw [le_div_iff₀ hX0] at hk1
      have : (X:ℝ) * A^k ≤ t := by linarith
      exact_mod_cast this
    have h2 : t ≤ X * A^(k+1) := by
      rw [div_lt_iff₀ hX0] at hk2
      have : (t:ℝ) ≤ X * A^(k+1) := by linarith
      exact_mod_cast this
    refine (raise (w (k+1)) (he.trans (hj (k+1)).1.1)).trans ?_
    refine (step X hX k t h1 h2 Ω P N hN).trans ?_
    have a1 := climb X hX k Ω P _ (later_clocks hN (t - X * A^k))
    have a2 := H₃ X hX' (k+1)
    rw [Finset.sum_range_succ] at a2
    have a3 := mul_le_mul_of_nonneg_left a2 hC₂.le
    have a4 := mul_le_mul_of_nonneg_left ex1 hC₀.le
    have a5 := mul_le_mul_of_nonneg_left ex2 (mul_pos hC₂ hC₃).le
    simp only [f] at a1 ⊢
    rw [mul_add] at a3
    linarith

/-- Reflection preserves the lengths and numbers of stays in all routes.
Each route thus has the same reward at the reflected slope. -/
lemma reflect_le {n : Counts} (hn : good n) (hr : good (reflectCounts n)) (e : ℝ)
    (t : Time) (i : ℤ) :
    flowOf n (line e) t i ≤ flowOf (reflectCounts n) (line (-e)) t (-i) := by
  obtain ⟨x,v,cs,⟨⟨q,hq⟩,hv⟩,he⟩ :=
    (run_max (ρ := 3/4) (s := 0) (t := t) (b := full) (y := i) hn (line e)).1
  have hc : (cs.map Neg.neg).count 0 = cs.count 0 := by
    simpa only [neg_zero] using List.count_map_of_injective cs Neg.neg neg_injective (0:ℤ)
  refine (run_max hr (line (-e))).2
    ⟨-x,v,cs.map Neg.neg,⟨⟨q,reflect_route hq⟩,?_⟩,?_⟩
  · simp only [hv, reward, List.length_map, hc]
  · simpa [line] using he

lemma reflect_flow {n : Counts} (hn : good n) (hr : good (reflectCounts n)) (e : ℝ)
    (t : Time) (i : ℤ) :
    flowOf (reflectCounts n) (line e) t i = flowOf n (line (-e)) t (-i) := by
  apply le_antisymm
  · have hh : good (reflectCounts (reflectCounts n)) := by rwa [reflectCounts_twice]
    simpa only [reflectCounts_twice] using reflect_le hr hh e t i
  · simpa only [neg_neg] using reflect_le hn hr (-e) t (-i)

/-- Reflection exchanges the heights at either end of the translated bond. -/
lemma bond_reflect (hN : Clocks P N) (t : Time) (e : ℝ) :
    IdentDistrib (Upright.Equilibrium.bond N t e 0)
      (fun ω => -Upright.Equilibrium.bond N t (-e) 0 ω) P P := by
  have hr : Clocks P (reflectCounts ∘ N) :=
    ⟨Measurable.of_eval fun i => (measurable_pi_apply (-i)).comp hN.1,
      hN.2.1.mono fun _ hw i => hw (-i), hN.2.2.1.precomp (g := fun i => -i) neg_injective,
      fun i => hN.2.2.2.1 (-i), fun i => hN.2.2.2.2 (-i)⟩
  have law : IdentDistrib (reflectCounts ∘ N) N P P :=
    independent_family hr.2.2.1 hN.2.2.1 (fun _ => hr.1.eval) (fun _ => hN.1.eval)
      fun i => site_law hr hN i i
  have F : Measurable (fun n : Counts => grad (flowOf n (line e) t) 0) :=
    (grad_eval 0).comp (Measurable.of_eval fun j => (flowAt_measurable pathMaxima t j).comp
      (measurable_const.prodMk measurable_id))
  have k := law.comp F
  refine k.symm.trans ((IdentDistrib.of_ae_eq k.aemeasurable_fst ?_).trans
    ((bond_site hN t (-e) (-1)).comp measurable_neg))
  filter_upwards [search_event hN, search_event hr] with ω hω hω'
  change grad (flowOf (reflectCounts (N ω)) (line e) t) 0 = -grad (flowOf (N ω) (line (-e)) t) (-1)
  simp only [grad, reflect_flow hω.1 hω'.1, zero_add, neg_zero, neg_add_cancel, neg_sub]

/-- Both tails of the bond at the origin, at every age. -/
theorem bond_tail (hC : Upright.Growth.Concentration.{u}) (hg : SpeedIs.{u} g) {lo hi c₁ q : ℝ}
    {w b σ : ℕ → ℝ} (hr : Rungs g lo hi c₁ q w b σ) (hl : 0 ≤ lo) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
        Clocks P N → ∀ (t : Time) (e x : ℝ), |e| ≤ lo → 1 ≤ x →
          P.real {ω | x < |Upright.Equilibrium.bond N t e 0 ω|} ≤ C * Real.exp (-(c * x)) := by
  have h0 : lo ≤ hi := (hr.2.2.2.2 0).1.1.trans (hr.2.2.2.2 0).1.2
  obtain ⟨M, C, c, hM, hC0, hc, H⟩ := upper_tail hC hg hr (hl.trans h0) (by linarith) le_rfl
  have M0 : 0 < M := by linarith
  refine ⟨2 * C + Real.exp c, c / M, by positivity, by positivity, ?_⟩
  intro Ω _ P _ N hN t e x he hx
  rcases lt_or_ge x M with h | h
  · refine measureReal_le_one.trans ?_
    have k : 1 ≤ Real.exp c * Real.exp (-(c / M * x)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have : c / M * x ≤ c / M * M := mul_le_mul_of_nonneg_left h.le (by positivity)
      rw [div_mul_cancel₀ _ M0.ne'] at this
      linarith
    have : 0 ≤ 2 * C * Real.exp (-(c / M * x)) := by positivity
    linarith
  · let X : Time := ⟨x / M, by positivity⟩
    have hX : (1:Time) ≤ X := by
      have : (1:ℝ) ≤ x / M := by rwa [le_div_iff₀ M0, one_mul]
      exact_mod_cast this
    have e1 : M * (X:ℝ) = x := mul_div_cancel₀ _ M0.ne'
    have e2 : c * (X:ℝ) = c / M * x := by change c * (x / M) = _; ring
    have up := H Ω P N hN t X hX e (abs_le.1 he).2
    have dn := H Ω P N hN t X hX (-e) (by linarith [(abs_le.1 he).1])
    rw [e1, e2] at up dn
    have rf : P.real {ω | Upright.Equilibrium.bond N t e 0 ω < -x} =
        P.real {ω | x < Upright.Equilibrium.bond N t (-e) 0 ω} := by
      have k := (bond_reflect hN t e).measure_mem_eq (measurableSet_Iio (a := -x))
      rw [measureReal_def, measureReal_def]
      congr 1
      refine Eq.trans k (congrArg P ?_)
      ext ω
      simp
    have sub : {ω | x < |Upright.Equilibrium.bond N t e 0 ω|} ⊆
        {ω | x < Upright.Equilibrium.bond N t e 0 ω} ∪ {ω | Upright.Equilibrium.bond N t e 0 ω < -x} := by
      intro ω hω
      rcases lt_abs.1 (show x < |Upright.Equilibrium.bond N t e 0 ω| from hω) with k | k
      · exact .inl k
      · exact .inr (show Upright.Equilibrium.bond N t e 0 ω < -x by linarith)
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
    rw [rf]
    have : 0 ≤ Real.exp c * Real.exp (-(c / M * x)) := by positivity
    linarith

end TetrominoDeposition.Sh.UprightStrict
