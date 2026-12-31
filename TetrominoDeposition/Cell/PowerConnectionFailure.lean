/-
Le Chen. Probability of failure at fixed and simultaneous queries. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerConnectionGrid
public import TetrominoDeposition.Cell.PowerConnectionDecay
public import TetrominoDeposition.Cell.ComparisonLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.PowerConnection

open Graphical SpatialTest

variable {α : unitInterval} {S : Scale α} {H : Decay}
  {i : ℤ} {C : ℝ} {s₀ : Time}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits}

/-- The specialization of the first F12a inequality to full duration. -/
def Motion (H : Decay) (S : Scale α) (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) :=
  ∀ t : Time, 1 ≤ t → ∀ y : ℤ, P {ω | Traced.Strayed (N ω) (M ω) S.v t t y S.τ} ≤
    ENNReal.ofReal (H.K * Real.exp (-(H.k * S.τ ^ H.D * t)))

def tail (H : Decay) (S : Scale α) : ℝ :=
  Real.exp (-(H.coef α S.v * H.toll S.ε S.L))

lemma route_cost {a b : Time} {x y : ℤ} (hc : MarkedClocks α P N M)
    (hs : Motion H S P N M) (Q : Query S s₀ i a b x y) :
    P.real {ω | ¬earns (N ω) (M ω) a b x y (price S a b)} ≤
      14 * S.L * tail H S + H.K * tail H S := by
  have hm := hs _ Q.span.late y
  refine (missing_route hc Q.span Q.input Q.output (mul_pos H.hK (Real.exp_pos _)).le hm).trans
    (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (mul_le_mul_of_nonneg_left ?_ H.hK.le))
  · exact Real.exp_le_exp.mpr (neg_le_neg (H.initial_exponent Q.span))
  · rw [NNReal.coe_sub Q.span.split.2]
    exact Real.exp_le_exp.mpr (neg_le_neg (H.terminal_exponent Q.span))

lemma one_cost (hc : MarkedClocks α P N M) (hs : Motion H S P N M)
    (hC : 300 ≤ C) {p : Index} (hp : p ∈ queries S s₀ i) :
    P.real {ω | fieldOf (N ω) (M ω) ∈ failure S s₀ i C p} ≤
      (H.K + 15) * S.L * tail H S := by
  have Q := from_query hp
  let a := atIndex s₀ p.1.1
  let b := atIndex s₀ p.2.1
  let E := {ω | chain (N ω) a (limit S.L) p.2.2 (Ioc a b)}
  let F := {ω | ¬earns (N ω) (M ω) a b p.1.2 p.2.2 (price S a b)}
  have he : P.real E ≤ tail H S :=
    (depth_tail hc Q.span.ordered p.2.2 Q.span.hi S.positive (Nat.le_ceil _)).trans
      (Real.exp_le_exp.mpr (neg_le_neg (H.search_exponent S)))
  refine (real_event_le (r := E ∪ F) ?_).trans ((measureReal_union_le E F).trans
    ((add_le_add he (route_cost hc hs Q)).trans ?_))
  · filter_upwards [(depth_and_good hc.1).2] with ω hn h
    exact test_on (M := M ω) (x := p.1.2) (u := price S a b) hn Q.span.ordered (Q.reads hC) h
  · have ht : 0 ≤ tail H S := (Real.exp_pos _).le
    have h := mul_le_mul_of_nonneg_left S.large (mul_nonneg (add_nonneg H.hK.le
      (show (0 : ℝ) ≤ 1 by norm_num)) ht)
    linarith only [h]

lemma sum_cost (hc : MarkedClocks α P N M) (hs : Motion H S P N M)
    (hC : 300 ≤ C) (s₀ : Time) (i : ℤ) :
    P.real {ω | fieldOf (N ω) (M ω) ∈ badSlab S s₀ i C} ≤
      225 * (H.K + 15) * (S.L : ℝ)^5 * tail H S := by
  let F := fun p => {ω | fieldOf (N ω) (M ω) ∈ failure S s₀ i C p}
  have he : {ω | fieldOf (N ω) (M ω) ∈ badSlab S s₀ i C} = ⋃ p ∈ queries S s₀ i, F p := by
    ext ω
    simp only [mem_ofPred, badSlab, F, mem_iUnion]
  rw [he]
  refine (measureReal_biUnion_finset_le _ F).trans ?_
  calc
    _ ≤ ∑ _p ∈ queries S s₀ i, (H.K + 15) * S.L * tail H S :=
      Finset.sum_le_sum fun _ hp => one_cost hc hs hC hp
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have ht : 0 < tail H S := Real.exp_pos _
      have hk := H.hK
      exact (mul_le_mul_of_nonneg_right (size_queries S s₀ i) (by positivity)).trans_eq (by ring)

end TetrominoDeposition.Cell.PowerConnection
