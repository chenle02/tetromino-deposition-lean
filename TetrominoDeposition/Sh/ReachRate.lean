/-
Le Chen. P:sh-chord, U1: the first-order term of the generating function of the reach. Two
rings near the output in a window of length s have probability O(s^2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ReachCompose
public import TetrominoDeposition.Sh.ReachSmall
public import TetrominoDeposition.Cell.ClockMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Reach

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} {e : Bool} {s t : Time} {y a c : ℤ} {ζ : ℂ}

/-- The jump rate in physical time, tested by ζ. -/
def rate (μ : Measure Mark) (e : Bool) (ζ : ℂ) (y : ℤ) : ℂ :=
  ∑ a ∈ near y, ∫ g, (ζ ^ jump e g (y-a) - 1) ∂μ

omit [IsProbabilityMeasure P] in
lemma count_law (h : Inputs μ P N B) (a : ℤ) (s : Time) (k : ℕ) :
    P.real {ω | N ω a s = k} = Real.exp (-s) * s ^ k / k.factorial := by
  have m : Measurable fun ω => N ω a s := h.1.1.eval.eval
  rw [← poissonMeasure_real_singleton,← total_law h.1 a s,
    map_measureReal_apply m (measurableSet_singleton _)]
  rfl

omit [IsProbabilityMeasure P] in
lemma one_mass (h : Inputs μ P N B) (a : ℤ) (s : Time) :
    P.real {ω | N ω a s = 1} = s * Real.exp (-s) := by
  rw [count_law h a s 1]; simp [mul_comm]

lemma some_mass (h : Inputs μ P N B) (a : ℤ) (s : Time) : P.real {ω | N ω a s ≠ 0} ≤ s := by
  have m : MeasurableSet {ω | N ω a s = 0} :=
    (h.1.1.eval.eval : Measurable fun ω => N ω a s) (measurableSet_singleton 0)
  have e : {ω | N ω a s ≠ 0} = {ω | N ω a s = 0}ᶜ := rfl
  rw [e,probReal_compl_eq_one_sub m,count_law h a s 0]
  have := Real.add_one_le_exp (-(s:ℝ))
  simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
  linarith

lemma two_mass (h : Inputs μ P N B) (a : ℤ) (s : Time) :
    P.real {ω | 2 ≤ N ω a s} ≤ (s:ℝ)^2 := by
  have mn : Measurable fun ω => N ω a s := h.1.1.eval.eval
  have m (k : ℕ) : MeasurableSet {ω | N ω a s = k} := mn (measurableSet_singleton k)
  have e : {ω | 2 ≤ N ω a s} = ({ω | N ω a s = 0} ∪ {ω | N ω a s = 1})ᶜ := by
    ext ω; simp only [mem_ofPred_eq,mem_compl_iff,mem_union]; omega
  have d : Disjoint {ω | N ω a s = 0} {ω | N ω a s = 1} := by
    rw [Set.disjoint_left]; intro ω h0 h1; simp only [mem_ofPred_eq] at h0 h1; omega
  rw [e,probReal_compl_eq_one_sub ((m 0).union (m 1)),measureReal_union d (m 1),
    count_law h a s 0,count_law h a s 1]
  have := Real.add_one_le_exp (-(s:ℝ))
  have s0 : (0:ℝ) ≤ s := s.2
  simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,div_one,pow_one]
  nlinarith

lemma pair_mass (h : Inputs μ P N B) (hac : a ≠ c) (s : Time) :
    P.real {ω | N ω a s ≠ 0 ∧ N ω c s ≠ 0} ≤ (s:ℝ)^2 := by
  have hi := h.1.2.2.1.indepFun hac
  have m : MeasurableSet {f : Time → ℕ | f s ≠ 0} :=
    ((measurable_pi_apply s) (measurableSet_singleton 0)).compl
  have k := independent_test hi m m
  have e : {ω | N ω a s ≠ 0 ∧ N ω c s ≠ 0} =
    (fun ω => N ω a) ⁻¹' {f | f s ≠ 0} ∩ (fun ω => N ω c) ⁻¹' {f | f s ≠ 0} := rfl
  rw [e,k,pow_two]
  exact mul_le_mul (some_mass h a s) (some_mass h c s) measureReal_nonneg s.2

/-- More than one ring near y. -/
def crowd (N : Ω → Counts) (s : Time) (y : ℤ) : Set Ω :=
  (⋃ a ∈ near y, {ω | 2 ≤ N ω a s}) ∪
    ⋃ p ∈ (near y ×ˢ near y).filter fun p => p.1 ≠ p.2, {ω | N ω p.1 s ≠ 0 ∧ N ω p.2 s ≠ 0}

omit [IsProbabilityMeasure P] in
lemma crowd_meas (h : Inputs μ P N B) (s : Time) (y : ℤ) : MeasurableSet (crowd N s y) := by
  have mn (a : ℤ) : Measurable fun ω => N ω a s := h.1.1.eval.eval
  have m (a : ℤ) : MeasurableSet {ω | N ω a s ≠ 0} := (mn a (measurableSet_singleton 0)).compl
  exact (Finset.measurableSet_biUnion _ fun a _ => measurableSet_le measurable_const (mn a)).union
    (Finset.measurableSet_biUnion _ fun p _ => (m p.1).inter (m p.2))

lemma near_card (y : ℤ) : (near y).card = 12 := by simp [near]; omega

lemma crowd_mass (h : Inputs μ P N B) (s : Time) (y : ℤ) :
    P.real (crowd N s y) ≤ 156 * (s:ℝ)^2 := by
  refine (measureReal_union_le _ _).trans ?_
  have h₁ : P.real (⋃ a ∈ near y, {ω | 2 ≤ N ω a s}) ≤ 12 * (s:ℝ)^2 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => two_mass h a s).trans_eq ?_
    rw [near_card,nsmul_eq_mul]; norm_num
  have h₂ : P.real (⋃ p ∈ (near y ×ˢ near y).filter fun p => p.1 ≠ p.2,
      {ω | N ω p.1 s ≠ 0 ∧ N ω p.2 s ≠ 0}) ≤ 144 * (s:ℝ)^2 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun p hp =>
      pair_mass h (Finset.mem_filter.1 hp).2 s).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := (Finset.card_filter_le (near y ×ˢ near y) fun p => p.1 ≠ p.2)
    rw [Finset.card_product,near_card] at this
    exact_mod_cast this
  linarith

/-- The first-order variable. -/
def first (N : Ω → Counts) (B : Ω → Marks) (e : Bool) (ζ : ℂ) (s : Time) (y : ℤ) (ω : Ω) : ℂ :=
  ∑ a ∈ near y, {ω | N ω a s = 1}.indicator (fun ω => ζ ^ jump e (B ω (a,0)) (y-a) - 1) ω

omit [MeasurableSpace Ω] in
lemma first_eq {ω : Ω} (hn : good (N ω)) (hc : ω ∉ crowd N s y) :
    ζ ^ out e (N ω) (B ω) 0 s y - 1 = first N B e ζ s y ω := by
  classical
  simp only [crowd,mem_union,mem_iUnion,not_or,not_exists,mem_ofPred_eq,Finset.mem_filter,
    Finset.mem_product] at hc
  obtain ⟨h2,hp⟩ := hc
  by_cases hz : ∀ a ∈ near y, N ω a s = 0
  · have z : first N B e ζ s y ω = 0 := Finset.sum_eq_zero fun a ha =>
      indicator_of_notMem (show ω ∉ {ω | N ω a s = 1} by simp [hz a ha]) _
    rw [out_none hn hz,z]; simp
  · push Not at hz
    obtain ⟨a,ha,ha0⟩ := hz
    have a1 : N ω a s = 1 := by have := h2 a ha; omega
    have others : ∀ c ∈ near y, c ≠ a → N ω c s = 0 := fun c hc hne => by
      by_contra h0
      exact hp (a,c) ⟨⟨ha,hc⟩,hne.symm⟩ ⟨ha0,h0⟩
    rw [out_one hn a1 others,first,Finset.sum_eq_single a]
    · rw [indicator_of_mem (show ω ∈ {ω | N ω a s = 1} from a1)]
    · intro c hc hne
      exact indicator_of_notMem (show ω ∉ {ω | N ω c s = 1} by simp [others c hc hne]) _
    · exact fun h => (h ha).elim

lemma power_dist (hζ : ‖ζ‖ = 1) (k : ℕ) : ‖ζ ^ k - 1‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  simp [hζ]; norm_num

omit [MeasurableSpace Ω] in
lemma first_bound (hζ : ‖ζ‖ = 1) (ω : Ω) : ‖first N B e ζ s y ω‖ ≤ 24 := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 fun a _ => ?_).trans_eq ?_)
  · exact (norm_indicator_le_norm_self _ _).trans (power_dist hζ _)
  · rw [near_card]; norm_num

omit [IsProbabilityMeasure P] in
lemma term_meas (h : Inputs μ P N B) (a : ℤ) :
    Measurable ({ω | N ω a s = 1}.indicator fun ω => ζ ^ jump e (B ω (a,0)) (y-a) - 1) :=
  ((Measurable.of_discrete (f := fun g : Mark => ζ ^ jump e g (y-a) - 1)).comp
    (h.2.1.eval : Measurable fun ω => B ω (a,0))).indicator
    ((h.1.1.eval.eval : Measurable fun ω => N ω a s) (measurableSet_singleton 1))

lemma first_mean (h : Inputs μ P N B) (hζ : ‖ζ‖ = 1) :
    ∫ ω, first N B e ζ s y ω ∂P = (s * Real.exp (-s) : ℝ) * rate μ e ζ y := by
  simp only [first,rate,Finset.mul_sum]
  rw [integral_finsetSum _ fun a _ => Integrable.of_bound (term_meas h a).aestronglyMeasurable 2
    (.of_forall fun ω => (norm_indicator_le_norm_self _ _).trans (power_dist hζ _))]
  refine Finset.sum_congr rfl fun a _ => ?_
  let G : Mark → ℂ := fun g => ζ ^ jump e g (y-a) - 1
  let I : ℕ → ℂ := fun k => if k = 1 then 1 else 0
  have mb : Measurable fun ω => B ω (a,0) := h.2.1.eval
  have mn : Measurable fun ω => N ω a s := h.1.1.eval.eval
  have hi : IndepFun (fun ω => I (N ω a s)) (fun ω => G (B ω (a,0))) P :=
    h.2.2.1.comp ((Measurable.of_discrete (f := I)).comp
      (show Measurable (fun n : Counts => n a s) by fun_prop))
      ((Measurable.of_discrete (f := G)).comp (measurable_pi_apply (a,0)))
  have e1 : ({ω | N ω a s = 1}.indicator fun ω => ζ ^ jump e (B ω (a,0)) (y-a) - 1) =
      fun ω => I (N ω a s) * G (B ω (a,0)) := by
    funext ω
    by_cases hh : N ω a s = 1 <;> simp [indicator,I,G,hh]
  have e2 : ∫ ω, I (N ω a s) ∂P = (s * Real.exp (-s) : ℝ) := by
    rw [← one_mass h a s]
    have : (fun ω => I (N ω a s)) = {ω | N ω a s = 1}.indicator fun _ => (1:ℂ) := by
      funext ω; by_cases hh : N ω a s = 1 <;> simp [indicator,I,hh]
    have ms : MeasurableSet {ω | N ω a s = 1} := mn (measurableSet_singleton 1)
    rw [this,integral_indicator_const _ ms]
    simp
  have e3 : ∫ ω, G (B ω (a,0)) ∂P = ∫ g, G g ∂μ := by
    rw [← (h.2.2.2.2 (a,0)).map_eq,integral_map mb.aemeasurable
      (Measurable.of_discrete (f := G)).aestronglyMeasurable]
  rw [e1,hi.integral_fun_mul_eq_mul_integral
    ((Measurable.of_discrete (f := I)).comp mn).aestronglyMeasurable
    ((Measurable.of_discrete (f := G)).comp mb).aestronglyMeasurable,e2,e3]

/-- **First order.** -/
lemma gen_small (h : Inputs μ P N B) (hζ : ‖ζ‖ = 1) (s : Time) :
    ‖gen P N B e ζ s y - 1 - s * rate μ e ζ y‖ ≤ (4056 + ‖rate μ e ζ y‖) * (s:ℝ)^2 := by
  have mX : AEStronglyMeasurable (fun ω => ζ ^ out e (N ω) (B ω) 0 s y) P := by
    refine (((power_meas ζ e s y).comp (record_meas h)).aestronglyMeasurable (μ := P)).congr ?_
    filter_upwards [good_ae h] with ω hw
    simp only [comp_apply,recordOf,reading_eq hw]
  have iX : Integrable (fun ω => ζ ^ out e (N ω) (B ω) 0 s y) P :=
    .of_bound mX 1 (.of_forall fun ω => by simp [hζ])
  have iF : Integrable (first N B e ζ s y) P := by
    refine .of_bound ?_ 24 (.of_forall fun ω => first_bound hζ ω)
    exact (Finset.measurable_fun_sum _ fun a _ => term_meas h a).aestronglyMeasurable
  have e1 : gen P N B e ζ s y - 1 - (s * Real.exp (-s) : ℝ) * rate μ e ζ y =
      ∫ ω, (ζ ^ out e (N ω) (B ω) 0 s y - 1 - first N B e ζ s y ω) ∂P := by
    have i1 : Integrable (fun ω => ζ ^ out e (N ω) (B ω) 0 s y - 1) P := iX.sub (integrable_const 1)
    rw [integral_sub i1 iF,integral_sub iX (integrable_const 1),first_mean h hζ]
    simp [gen]
  have b1 : ‖gen P N B e ζ s y - 1 - (s * Real.exp (-s) : ℝ) * rate μ e ζ y‖ ≤ 4056 * (s:ℝ)^2 := by
    rw [e1]
    refine (norm_integral_le_of_norm_le (g := (crowd N s y).indicator fun _ => (26:ℝ))
      ((integrable_const _).indicator (crowd_meas h s y)) ?_).trans ?_
    · filter_upwards [good_ae h] with ω hw
      by_cases hc : ω ∈ crowd N s y
      · rw [indicator_of_mem hc]
        refine (norm_sub_le _ _).trans ?_
        linarith [power_dist hζ (out e (N ω) (B ω) 0 s y),
          first_bound (N := N) (B := B) (e := e) (s := s) (y := y) hζ ω]
      · rw [indicator_of_notMem hc,first_eq hw hc]; simp
    · rw [integral_indicator_const _ (crowd_meas h s y),smul_eq_mul]
      linarith [crowd_mass h s y]
  have s0 : (0:ℝ) ≤ s := s.2
  have b2 : ‖((s * Real.exp (-s) : ℝ) - s : ℂ) * rate μ e ζ y‖ ≤ (s:ℝ)^2 * ‖rate μ e ζ y‖ := by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
    have u := Real.add_one_le_exp (-(s:ℝ))
    have v : Real.exp (-(s:ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    constructor <;> nlinarith
  have e3 : gen P N B e ζ s y - 1 - s * rate μ e ζ y =
      (gen P N B e ζ s y - 1 - (s * Real.exp (-s) : ℝ) * rate μ e ζ y) +
        ((s * Real.exp (-s) : ℝ) - s : ℂ) * rate μ e ζ y := by ring
  rw [e3]
  refine (norm_add_le _ _).trans ?_
  linarith

end TetrominoDeposition.Sh.Reach
