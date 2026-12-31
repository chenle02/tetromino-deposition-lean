/-
Le Chen. T:sh-order, I3b. A ladder step for upper tails of adjacent height increments.
Book, Chapter 20. Adapts Sh.Strict.StepTail. The depth estimate specializes
Sh.AnchorMomentsProof.depth_bound at the same pin.
-/
module

public import TetrominoDeposition.Sh.UprightStrict.SlopeOrder
public import TetrominoDeposition.Sh.UprightStrict.Spatial
public import TetrominoDeposition.Cell.DepthClosure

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

lemma depth_bound (h : Clocks P N) (t : Time) (z : ℤ) :
    DepthLaw P (fun ω => seek .output (N ω) {0} {-1,0,1} 0 t z) (3 * (t:ℝ)) := by
  have e := (twoSearches.2 Ω P N h).1 .output {0} {-1,0,1} 0 t bot_le z
  rw [show ({0} : Finset ℤ).card = 1 by decide, show ({-1,0,1} : Finset ℤ).card = 3 by decide] at e
  simpa using e

/-- The depth to age t passes K with probability at most e^{9t-K}. -/
lemma depth_tail (hN : Clocks P N) (t : Time) (i : ℤ) (K : ℝ) :
    P.real {ω | K < depth (N ω) i (initialWindow t) .output} ≤ Real.exp (9 * t - K) := by
  have hd := (depth_bound hN t i).2.2.2.2 1
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => (Real.exp_pos (1 * (depth (N ω) i (initialWindow t) .output : ℝ))).le)
    hd.1 (Real.exp K)
  have h1 : P.real {ω | K < depth (N ω) i (initialWindow t) .output} ≤
      P.real {ω | Real.exp K ≤ Real.exp (1 * (depth (N ω) i (initialWindow t) .output : ℝ))} := by
    refine measureReal_mono fun ω hω => ?_
    have hω' : K < depth (N ω) i (initialWindow t) .output := hω
    exact Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (Real.exp 1 * (3 * (t:ℝ))) ≤ Real.exp (9 * t) := by
    refine Real.exp_le_exp.2 ?_
    have := Real.exp_one_lt_d9
    nlinarith [t.coe_nonneg]
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos K), mul_comm]
  exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos K).le).trans (hm.trans (hd.2.trans h2))

/-- The straight score is far from t g(u). -/
def Far (N : Ω → Counts) (g : ℝ → ℝ) (t : Time) (κ u : ℝ) (i : ℤ) : Set Ω :=
  {ω | κ < |Upright.field N t u i ω - t * g u|}

omit [MeasurableSpace Ω] in
lemma near_of_not_far {ω : Ω} (hn : good (N ω)) {t : Time} {κ u : ℝ} {i : ℤ}
    (h : ω ∉ Far N g t κ u i) : Straight (N ω) t u (t * g u) κ i := by
  have k : ¬ κ < |Upright.field N t u i ω - t * g u| := h
  rw [score_flow scoreMaxima hn] at k
  exact not_lt.1 k

/-- The scores at ages up to (A+1) S are within S η/5 of their speed terms, and one failure costs
C (2+S) exp(-c S η²). When the tolerance is too small for the estimate, the bound exceeds one. -/
theorem far_tail (hC : Upright.Growth.Concentration.{u}) (hg : SpeedIs.{u} g) {U A : ℝ} (hU : 0 ≤ U)
    (hA : 0 ≤ A) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
        Clocks P N → ∀ (S T : Time), 1 ≤ S → (T:ℝ) ≤ (A+1) * S → ∀ η : ℝ, 0 < η → η ≤ 1 →
          ∀ v : ℝ, |v| ≤ U → ∀ i : ℤ,
            P.real (Far N g T (S * η / 5) v i) ≤ C * (2 + S) * Real.exp (-(c * (S * η^2))) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, H⟩ := hC U hU
  let D := 25 * C₀^2 * (A+2)
  have hD : 0 < D := by positivity
  let c := min (min 1 (1/D)) (c₀ / (25 * (A+2)))
  have hc : 0 < c := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have c1 : c ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have c2 : c * D ≤ 1 := by
    have : c ≤ 1/D := (min_le_left _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ hD] at this
  have c3 : c * (25 * (A+2)) ≤ c₀ := by
    have : c ≤ c₀ / (25 * (A+2)) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  refine ⟨C₀ + (A+2), c, by positivity, hc, c1, ?_⟩
  intro Ω _ P _ N hN S T hS hT η h0 h1 v hv i
  have hS' : (1:ℝ) ≤ S := by exact_mod_cast hS
  have hT0 : (0:ℝ) ≤ T := T.coe_nonneg
  have eg : Upright.Growth.speed P N v = g v := congrFun (hg Ω P N hN).1 v
  have T1 : 1 + (T:ℝ) ≤ (A+2) * S := by linarith
  have T2 : 2 + (T:ℝ) ≤ (A+2) * (2+S) := by nlinarith
  have h2 : η^2 ≤ η := by nlinarith
  by_cases hr : C₀ * √((1 + (T:ℝ)) * Real.log (2 + (T:ℝ))) ≤ S * η / 5
  · have k := (H Ω P N hN v hv T).2.2 i (S*η/5) hr
    rw [eg] at k
    refine k.trans ?_
    have hm : S * η^2 / (25 * (A+2)) ≤ min ((S*η/5)^2 / (1 + (T:ℝ))) (S*η/5) := by
      refine le_min ?_ ?_
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left T1 (show 0 ≤ S * η^2 by positivity)
        nlinarith
      · rw [div_le_iff₀ (by positivity)]
        have : S * η^2 ≤ S * η := mul_le_mul_of_nonneg_left h2 (by positivity)
        have : 0 ≤ S * η * A := by positivity
        nlinarith [show 0 < S * η by positivity]
    have he : Real.exp (-(c₀ * min ((S*η/5)^2 / (1 + (T:ℝ))) (S*η/5))) ≤
        Real.exp (-(c * (S * η^2))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hc₀.le)
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right c3 (show 0 ≤ S * η^2 by positivity)
      linarith
    refine mul_le_mul ?_ he (Real.exp_pos _).le (by positivity)
    nlinarith [mul_nonneg hC₀.le (show (0:ℝ) ≤ S by positivity)]
  · push Not at hr
    have hl : 0 ≤ Real.log (2 + (T:ℝ)) := Real.log_nonneg (by linarith)
    have sq : (S*η/5)^2 < C₀^2 * ((1 + (T:ℝ)) * Real.log (2 + (T:ℝ))) := by
      have := pow_lt_pow_left₀ hr (by positivity) two_ne_zero
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
    have s2 : S * (S * η^2) ≤ S * (D * Real.log (2 + (T:ℝ))) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right T1 hl)
        (show 0 ≤ 25 * C₀^2 by positivity)
      simp only [D]
      nlinarith
    have s3 : S * η^2 ≤ D * Real.log (2 + (T:ℝ)) := le_of_mul_le_mul_left s2 (by linarith)
    have s4 : c * (S * η^2) ≤ Real.log ((A+2) * (2+S)) :=
      calc c * (S * η^2) ≤ c * (D * Real.log (2 + (T:ℝ))) := mul_le_mul_of_nonneg_left s3 hc.le
        _ = (c * D) * Real.log (2 + (T:ℝ)) := by ring
        _ ≤ 1 * Real.log (2 + (T:ℝ)) := mul_le_mul_of_nonneg_right c2 hl
        _ ≤ _ := by rw [one_mul]; exact Real.log_le_log (by linarith) T2
    have s5 : 1 ≤ (A+2) * (2+S) * Real.exp (-(c * (S * η^2))) := by
      have pos : 0 < (A+2) * (2+(S:ℝ)) := by positivity
      have := Real.exp_le_exp.2 (neg_le_neg s4)
      rw [Real.exp_neg, Real.exp_log pos] at this
      calc (1:ℝ) = (A+2) * (2+S) * ((A+2) * (2+S))⁻¹ := (mul_inv_cancel₀ pos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left this pos.le
    refine measureReal_le_one.trans (s5.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The reach for the last S units. -/
def reachOf (S : Time) : ℕ := ⌈10 * (S:ℝ)⌉₊ + 1

lemma reach_le (S : Time) : (reachOf S : ℝ) ≤ 10 * S + 2 := by
  have := Nat.ceil_lt_add_one (show 0 ≤ 10 * (S:ℝ) by positivity)
  simp only [reachOf]
  push_cast
  linarith

/-- A failed test on the last S units means an excessive depth or a far straight score. -/
def Fails (N : Ω → Counts) (g : ℝ → ℝ) (S : Time) (η e b e' : ℝ) : Set Ω :=
  ⋃ i ∈ ({0, 1} : Finset ℤ), ({ω | 10 * (S:ℝ) < depth (N ω) i (initialWindow S) .output} ∪
    ⋃ v ∈ ({e, b, e'} : Finset ℝ), Far N g S (S*η/5) v i)

/-- The tests on the profile at the cut fail. -/
def Rough (N : Ω → Counts) (g : ℝ → ℝ) (R S : Time) (η e : ℝ) : Set Ω :=
  ⋃ j ∈ Finset.Icc (-(reachOf S : ℤ)) (reachOf S), Far N g R (S*η/5) e j

theorem fails_tail (hC : Upright.Growth.Concentration.{u}) (hg : SpeedIs.{u} g) {U A : ℝ} (hU : 0 ≤ U)
    (hA : 0 ≤ A) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
        Clocks P N → ∀ (R S : Time), 1 ≤ S → (R:ℝ) ≤ A * S → ∀ η : ℝ, 0 < η → η ≤ 1 →
          (∀ e b e' : ℝ, |e| ≤ U → |b| ≤ U → |e'| ≤ U →
            P.real (Fails N g S η e b e') ≤ C * (2 + S)^2 * Real.exp (-(c * (S * η^2)))) ∧
          ∀ e : ℝ, |e| ≤ U →
            P.real (Rough N g R S η e) ≤ C * (2 + S)^2 * Real.exp (-(c * (S * η^2))) := by
  obtain ⟨C, c, hC0, hc, c1, H⟩ := far_tail hC hg hU hA
  refine ⟨21 * C + 2, c, by positivity, hc, c1, ?_⟩
  intro Ω _ P _ N hN R S hS hR η h0 h1
  have hS' : (1:ℝ) ≤ S := by exact_mod_cast hS
  set E := Real.exp (-(c * (S * η^2))) with hE
  have E0 : 0 < E := Real.exp_pos _
  refine ⟨fun e b e' he hb he' => ?_, fun e he => ?_⟩
  · have one (i : ℤ) : P.real ({ω | 10 * (S:ℝ) < depth (N ω) i (initialWindow S) .output} ∪
        ⋃ v ∈ ({e, b, e'} : Finset ℝ), Far N g S (S*η/5) v i) ≤ E + 3 * (C * (2+S) * E) := by
      refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
      · refine (depth_tail hN S i _).trans (Real.exp_le_exp.2 ?_)
        have : S * η^2 ≤ S * 1 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        have : c * (S * η^2) ≤ 1 * (S * η^2) := mul_le_mul_of_nonneg_right c1 (by positivity)
        linarith
      · refine (measureReal_biUnion_finset_le _ _).trans ?_
        have hs : ∀ v ∈ ({e, b, e'} : Finset ℝ), P.real (Far N g S (S*η/5) v i) ≤ C*(2+S)*E := by
          intro v hv
          refine H Ω P N hN S S hS (by nlinarith) η h0 h1 v ?_ i
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> assumption
        refine (Finset.sum_le_card_nsmul _ _ _ hs).trans ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Finset.card_le_three
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => one i).trans ?_
    rw [show ({0, 1} : Finset ℤ).card = 2 by decide, nsmul_eq_mul]
    push_cast
    have k1 : 2 + (S:ℝ) ≤ (2+S)^2 := by nlinarith
    have k2 : 1 ≤ (2+(S:ℝ))^2 := by nlinarith
    have k3 : C * (2+(S:ℝ)) ≤ C * (2+S)^2 := mul_le_mul_of_nonneg_left k1 hC0.le
    have k4 : 2 * (1 + 3 * (C * (2+(S:ℝ)))) ≤ (21*C+2) * (2+S)^2 := by
      nlinarith [mul_nonneg hC0.le (sq_nonneg (2+(S:ℝ)))]
    calc 2 * (E + 3 * (C * (2+S) * E)) = 2 * (1 + 3 * (C * (2+S))) * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right k4 E0.le
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (C*(2+S)*E) fun j _ =>
      H Ω P N hN S R hS (by nlinarith) η h0 h1 e he j).trans ?_
    rw [nsmul_eq_mul]
    have hcard : ((Finset.Icc (-(reachOf S : ℤ)) (reachOf S)).card : ℝ) ≤ 21 * (2+S) := by
      have e1 : (Finset.Icc (-(reachOf S : ℤ)) (reachOf S)).card = 2 * reachOf S + 1 := by
        rw [Int.card_Icc]; omega
      rw [e1]
      push_cast
      linarith [reach_le S]
    calc _ ≤ 21 * (2+S) * (C * (2+S) * E) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 21 * C * (2+S)^2 * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) E0.le

omit [MeasurableSpace Ω] in
/-- Outside the failures the profile p, close to the line of slope e, and any other profile close
to the line of the larger slope are ordered at the origin after S. -/
lemma order_of_tests {S : Time} {η e b e' σ h h' : ℝ} {p q : Profile ℝ} {ω : Ω}
    (hn : good (N ω)) (hd : exactDepth (N ω)) (hS : 0 < S) (hη : 0 < η)
    (hm : Margin g e b e' σ η) (hω : ω ∉ Fails N g S η e b e')
    (hp : Near p e h (S*η/5) (reachOf S)) (hq : Near q e' h' (S*η/5) (reachOf S)) :
    grad (flowOf (N ω) p S) 0 ≤ grad (flowOf (N ω) q S) 0 := by
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  simp only [Fails, mem_iUnion, mem_union, not_exists, not_or, Finset.mem_insert,
    Finset.mem_singleton] at hω
  refine slope_order hn hd hm (κ := S*η/5) (by nlinarith [mul_pos hS' hη]) (K := reachOf S)
    ?_ hp hq ?_
  · intro i hi
    have k : ¬ 10 * (S:ℝ) < depth (N ω) i (initialWindow S) .output := (hω i hi).1
    have k1 : (depth (N ω) i (initialWindow S) .output : ℝ) ≤ ⌈10 * (S:ℝ)⌉₊ :=
      (not_lt.1 k).trans (Nat.le_ceil _)
    have k2 : depth (N ω) i (initialWindow S) .output ≤ ⌈10 * (S:ℝ)⌉₊ := by exact_mod_cast k1
    have k3 : |i| ≤ 1 := by rcases hi with rfl | rfl <;> simp
    simp only [reachOf]
    push_cast
    omega
  · intro v hv i hi
    exact near_of_not_far hn ((hω i hi).2 v hv)

lemma near_line (e κ : ℝ) (hκ : 0 ≤ κ) (K : ℕ) : Near (line e) e 0 κ K := by
  intro j _
  simpa [line] using hκ

/-- **One step of the ladder.** -/
theorem ladder_step (hC : Upright.Growth.Concentration.{u}) (hg : SpeedIs.{u} g) {U A : ℝ} (hU : 0 ≤ U)
    (hA : 0 ≤ A) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
        Clocks P N → ∀ (R S : Time), 1 ≤ S → (R:ℝ) ≤ A * S → ∀ e b e' σ η : ℝ, 0 < η → η ≤ 1 →
          |e| ≤ U → |b| ≤ U → |e'| ≤ U → Margin g e b e' σ η → ∀ x : ℝ,
            P.real {ω | x < Upright.Equilibrium.bond N (R+S) e 0 ω} ≤
              P.real {ω | x < Upright.Equilibrium.bond (fun ω => later R (N ω)) S e' 0 ω} +
                C * (2 + S)^2 * Real.exp (-(c * (S * η^2))) := by
  obtain ⟨C, c, hC0, hc, -, H⟩ := fails_tail hC hg hU hA
  refine ⟨2 * C, c, by positivity, hc, ?_⟩
  intro Ω _ P _ N hN R S hS hR e b e' σ η h0 h1 he hb he' hm x
  have hL := later_clocks hN R
  have f1 := (H Ω P _ hL R S hS hR η h0 h1).1 e b e' he hb he'
  have f2 := (H Ω P N hN R S hS hR η h0 h1).2 e he
  let B : Set Ω := {ω | ¬ ((good (N ω) ∧ exactDepth (N ω)) ∧
    good (later R (N ω)) ∧ exactDepth (later R (N ω)))}
  have hB : P.real B = 0 := by
    rw [measureReal_def, show P B = 0 from (search_event hN).and (search_event hL)]
    simp
  have sub : {ω | x < Upright.Equilibrium.bond N (R+S) e 0 ω} ⊆
      ({ω | x < Upright.Equilibrium.bond (fun ω => later R (N ω)) S e' 0 ω} ∪
        (Fails (fun ω => later R (N ω)) g S η e b e' ∪ Rough N g R S η e)) ∪ B := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨k1, k2, k3⟩, k4⟩ := hcon
    obtain ⟨⟨hn, -⟩, hn', hd'⟩ := not_not.1 k4
    have hp : Near (flowOf (N ω) (line e) R) e (R * g e) (S*η/5) (reachOf S) := by
      intro j hj
      have : ω ∉ Far N g R (S*η/5) e j := fun hf =>
        k3 (mem_iUnion₂.2 ⟨j, Finset.mem_Icc.2 (abs_le.1 hj), hf⟩)
      have := near_of_not_far hn this
      rw [Straight, sub_sub] at this
      exact this
    have ord := order_of_tests (N := fun ω => later R (N ω)) hn' hd'
      (lt_of_lt_of_le zero_lt_one hS) h0 hm k2 hp (near_line e' (S*η/5) (by positivity) _)
    refine k1 (lt_of_lt_of_le (show x < grad (flowOf (N ω) (line e) (R+S)) 0 from hω) ?_)
    rw [flow_cut pathMaxima hn]
    exact ord
  refine (measureReal_mono sub).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  rw [hB, add_zero]
  refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
  refine (measureReal_union_le _ _).trans ?_
  linarith

end TetrominoDeposition.Sh.UprightStrict
