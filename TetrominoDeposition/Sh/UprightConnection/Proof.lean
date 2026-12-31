/- Le Chen. I5, Chapter 20. Apply the segment bound at the common speed and sum over the
rounded subintervals and endpoints. Adapted from Sh/Tests/ConnectionProof and
Cell.PowerConnectionFailure and Closure. -/
module

public import TetrominoDeposition.Sh.UprightConnection.Grid
import TetrominoDeposition.Sh.AnchorLawsProof

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.BarTest.Link

open Graphical

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open AnchorTest (marked)
open AnchorTest.Connection (offered)
open Cell Cell.PowerConnection Cell.SpatialTest

variable {S : Scale 1} {H : Decay} {i : ℤ} {C : ℝ} {s₀ : Time}

def Moves (H : Decay) (S : Scale 1) (P : Measure Ω) (N : Ω → Counts) :=
  ∀ t : Time, 1 ≤ t → ∀ y : ℤ, P.real {ω | segmentFailure (N ω) S.v t t y S.τ} ≤
    H.K * Real.exp (-(H.k * S.τ ^ H.D * t))

lemma route_cost {a b : Time} {x y : ℤ} (h : AnchorLaws.{u}) (hc : Clocks P N)
    (hs : Moves H S P N) (Q : Query S s₀ i a b x y) :
    P.real {ω | ¬earns (N ω) a b x y (Cell.PowerConnection.price S a b)} ≤
      14 * S.L * tail H S + H.K * tail H S := by
  have hm := hs _ Q.span.late y
  let d := middle S a b
  let E := {ω | ¬ arms 1 a d i S.L (N ω) full}
  let F := {ω | moved d (N ω) ∉ offered S.v S.τ (b-d) y}
  have he : P.real E ≤ _ := arms_fail S.ha (marked hc) Q.span.split.1 i S.large
  have hf : P.real F ≤ _ := (no_offer h hc d).trans hm
  refine (real_event_le (r := E ∪ F) ?_).trans ((measureReal_union_le E F).trans
    (add_le_add (he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      (hf.trans (mul_le_mul_of_nonneg_left ?_ H.hK.le))))
  · filter_upwards [(depth_and_good hc).2] with ω hn hw
    by_cases ee : arms 1 a d i S.L (N ω) full
    · exact Or.inr fun hl => hw (link Q.span Q.input Q.output hn ee hl)
    · exact Or.inl ee
  · exact Real.exp_le_exp.mpr (neg_le_neg (H.initial_exponent Q.span))
  · rw [NNReal.coe_sub Q.span.split.2]
    exact Real.exp_le_exp.mpr (neg_le_neg (H.terminal_exponent Q.span))

lemma one_cost (h : AnchorLaws.{u}) (hc : Clocks P N) (hs : Moves H S P N)
    (hC : 300 ≤ C) {p : Index} (hp : p ∈ queries S s₀ i) :
    P.real {ω | fieldOf (N ω) full ∈ single S s₀ i C p} ≤
      (H.K + 15) * S.L * tail H S := by
  have Q := from_query hp
  let a := atIndex s₀ p.1.1
  let b := atIndex s₀ p.2.1
  let E := {ω | chain (N ω) a (limit S.L) p.2.2 (Ioc a b)}
  let F := {ω | ¬earns (N ω) a b p.1.2 p.2.2 (Cell.PowerConnection.price S a b)}
  have he : P.real E ≤ tail H S :=
    (depth_tail (marked hc) Q.span.ordered p.2.2 Q.span.hi S.positive (Nat.le_ceil _)).trans
      (Real.exp_le_exp.mpr (neg_le_neg (H.search_exponent S)))
  refine (real_event_le (r := E ∪ F) ?_).trans ((measureReal_union_le E F).trans
    ((add_le_add he (route_cost h hc hs Q)).trans ?_))
  · filter_upwards [(depth_and_good hc).2] with ω hn h
    exact (miss_iff hn Q.span.ordered (Q.reads hC)).mp h
  · have ht : 0 ≤ tail H S := (Real.exp_pos _).le
    have h := mul_le_mul_of_nonneg_left S.large (mul_nonneg (add_nonneg H.hK.le
      (show (0 : ℝ) ≤ 1 by norm_num)) ht)
    linarith only [h]

lemma sum_cost (h : AnchorLaws.{u}) (hc : Clocks P N) (hs : Moves H S P N)
    (hC : 300 ≤ C) (s₀ : Time) (i : ℤ) :
    P.real {ω | fieldOf (N ω) full ∈ bad S s₀ i C} ≤
      225 * (H.K + 15) * (S.L : ℝ)^5 * tail H S := by
  let F := fun p => {ω | fieldOf (N ω) full ∈ single S s₀ i C p}
  have he : {ω | fieldOf (N ω) full ∈ bad S s₀ i C} = ⋃ p ∈ queries S s₀ i, F p := by
    ext ω
    simp only [mem_ofPred, bad, F, mem_iUnion]
  rw [he]
  refine (measureReal_biUnion_finset_le _ F).trans ?_
  calc
    _ ≤ ∑ _p ∈ queries S s₀ i, (H.K + 15) * S.L * tail H S :=
      Finset.sum_le_sum fun _ hp => one_cost h hc hs hC hp
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have ht : 0 < tail H S := Real.exp_pos _
      have hk := H.hK
      exact (mul_le_mul_of_nonneg_right (size_queries S s₀ i) (by positivity)).trans_eq (by ring)

end TetrominoDeposition.Sh.Upright.BarTest.Link

namespace TetrominoDeposition.Sh.Upright

open Cell.PowerConnection
open BarTest

universe u

/-- With the I1 speed and the first segment tail, one slab event gives
all ordinary connections at once, for every pair and both endpoint layers. -/
theorem barConnection : UprightGrowth.{u} → BarSegment.{u} → BarConnection.{u} := by
  intro g hs
  obtain ⟨D,hd,⟨K,k,hK,hk,plain⟩,_⟩ := hs
  let H : Decay := ⟨D,K,k,hd,hK,hk⟩
  obtain ⟨V,hV,_,_⟩ := g.2.1
  have hv := hV.2.2.1
  have ha : 0 < ((1 : unitInterval) : ℝ) := zero_lt_one
  refine ⟨H.finalPower,H.upper 1 (V 0),H.lower 1 (V 0),
    H.final_pos,H.upper_one,H.lower_pos ha hv,?_⟩
  intro ε he he1 L hL W hw hm s₀ i
  let S : Scale 1 := ⟨V 0,ε,W,L,ha,hv,he,he1,H.scale_size he he1 hL,
    hw,H.scale_width hm⟩
  refine ⟨Link.bad S s₀ i (H.upper 1 (V 0)),Link.local_bad,?_⟩
  intro Ω _ P _ N hc
  have e : Growth.speed P N 0 = S.v := (hV.2.2.2 Ω P N hc).1 0
  rw [e]
  have hm' : Link.Moves H S P N := by
    intro t ht y
    have f := plain t t ht le_rfl y S.τ S.τ_pos S.τ_one Ω P N hc
    rw [e] at f
    exact f
  refine ⟨(Link.sum_cost Anchor.anchorLaws hc hm' H.upper_ge s₀ i).trans (H.pay S hL),?_⟩
  filter_upwards [(Graphical.depth_and_good hc).2] with ω hn
  exact Link.outside (S := S) hn H.upper_ge

end TetrominoDeposition.Sh.Upright
