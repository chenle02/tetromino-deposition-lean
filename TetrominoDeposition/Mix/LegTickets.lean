/-
Le Chen. Successful proposals on a finite list of legs, that is, of disjoint stretches of
time, each at its own site and with its own test of the two marks. Used for L:power-meeting at
every fraction. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.RepeatTailClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical Cell Retention

/-- A site, a launch type, a priority, and the start and the end of a stretch of time. -/
structure Leg where
  site : ℤ
  kind : Bool
  rank : Bool
  start : Time
  stop : Time

def legTop (r : Time) : List Leg → Time
  | [] => r
  | g::_ => g.stop

/-- The stretches come in decreasing order and all lie above r. -/
def legOrder (r : Time) : List Leg → Prop
  | [] => True
  | g::l => legOrder r l ∧ legTop r l ≤ g.start ∧ g.start ≤ g.stop

def legLength : List Leg → Time
  | [] => 0
  | g::l => (g.stop - g.start) + legLength l

/-- All proposals on the legs, before a test. -/
def legCount : List Leg → Counts → ℕ
  | [], _ => 0
  | g::l, n => (n g.site g.stop - n g.site g.start) + legCount l n

def legHits (g : Leg) (D : ParentHistory) (X : Bits) : ℕ :=
  ((Finset.Ico (D.1.1 g.site g.start) (D.1.1 g.site g.stop)).filter fun j =>
    D.1.2 (g.site,j) = g.kind ∧ D.2 (g.site,j) = g.rank ∧ X (g.site,j) = true).card

/-- The proposals that pass the test of their leg and are accepted. -/
def legTotal (D : ParentHistory) (X : Bits) : List Leg → ℕ
  | [] => 0
  | g::l => legHits g D X + legTotal D X l

variable {n : Counts} {g : Leg} {l : List Leg} {r v : Time} {i : ℤ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval} {ρ : ℝ}

lemma legCount_meas (l : List Leg) : Measurable (legCount l) := by
  induction l with
  | nil => exact measurable_const
  | cons g l ih =>
    have h (t : Time) : Measurable fun n : Counts => n g.site t :=
      (measurable_pi_apply g.site).eval
    exact ((h _).sub (h _)).add ih

lemma legHits_meas (g : Leg) : Measurable fun p : ParentHistory × Bits => legHits g p.1 p.2 := by
  classical
  have hs (t : Time) : Measurable fun p : ParentHistory × Bits => p.1.1.1 g.site t :=
    measurable_fst.fst.fst.eval.eval
  have hq (j : ℕ) : MeasurableSet {p : ParentHistory × Bits | p.1.1.2 (g.site,j) = g.kind ∧
      p.1.2 (g.site,j) = g.rank ∧ p.2 (g.site,j) = true} :=
    (measurableSet_eq_fun measurable_fst.fst.snd.eval measurable_const).inter
      ((measurableSet_eq_fun measurable_fst.snd.eval measurable_const).inter
        (measurableSet_eq_fun measurable_snd.eval measurable_const))
  have hc (I : Finset ℕ) : Measurable fun p : ParentHistory × Bits => (I.filter fun j =>
      p.1.1.2 (g.site,j) = g.kind ∧ p.1.2 (g.site,j) = g.rank ∧ p.2 (g.site,j) = true).card := by
    simp_rw [Finset.card_filter]
    exact Finset.measurable_fun_sum I fun j _ =>
      Measurable.ite (hq j) measurable_const measurable_const
  have hm : Measurable fun a : (ℕ × ℕ) × (ParentHistory × Bits) =>
      ((Finset.Ico a.1.1 a.1.2).filter fun j => a.2.1.1.2 (g.site,j) = g.kind ∧
        a.2.1.2 (g.site,j) = g.rank ∧ a.2.2 (g.site,j) = true).card :=
    measurable_from_prod_countable_right fun x => hc (Finset.Ico x.1 x.2)
  exact hm.comp (((hs g.start).prodMk (hs g.stop)).prodMk measurable_id)

lemma legTotal_meas (l : List Leg) :
    Measurable fun p : ParentHistory × Bits => legTotal p.1 p.2 l := by
  induction l with
  | nil => exact measurable_const
  | cons g l ih => exact (legHits_meas g).add ih

lemma legOrder.lower (h : legOrder r l) : r ≤ legTop r l := by
  induction l with
  | nil => exact le_rfl
  | cons g l ih => exact (ih h.1).trans (h.2.1.trans h.2.2)

lemma legOrder.past (h : legOrder r l) (hv : legTop r l ≤ v) (n : Counts) :
    legCount l (spent v n) = legCount l n := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    change g.stop ≤ v at hv
    have ha := h.2.2.trans hv
    rw [legCount,legCount,ih h.1 (h.2.1.trans ha)]
    simp only [spent,min_eq_left hv,min_eq_left ha]

lemma legOrder.poisson (h : legOrder r l) (hc : MarkedClocks α P N B) :
    HasLaw (fun ω => legCount l (N ω)) (poissonMeasure (legLength l)) P := by
  induction l with
  | nil =>
    have e := hc.1.2.2.2.2 0 r r le_rfl
    simp only [tsub_self] at e
    simpa only [legLength,legCount] using e
  | cons g l ih =>
    have hm : Measurable fun n : Counts => n g.site (g.stop-g.start) :=
      (measurable_pi_apply g.site).eval
    have he := (uncolour_law (cell_inputs hc) g.start).1.symm.comp hm (legCount_meas l)
    have h₁ : (fun n : Counts => n g.site (g.stop-g.start)) ∘ (elapsed g.start ∘ N) =
        fun ω => N ω g.site g.stop - N ω g.site g.start := by
      funext ω
      exact congrArg (fun t => N ω g.site t - N ω g.site g.start) (add_tsub_cancel_of_le h.2.2)
    have h₂ : legCount l ∘ (spent g.start ∘ N) = fun ω => legCount l (N ω) :=
      funext fun ω => h.1.past h.2.1 _
    rw [h₁,h₂] at he
    exact he.hasLaw_add_poissonMeasure (hc.1.2.2.2.2 g.site _ _ h.2.2) (ih h.1)

/-- The slots of the proposals on the legs, each with the test it must pass. -/
def legTickets (n : Counts) : List Leg → Finset (Slot × Bool × Bool)
  | [] => ∅
  | g::l => (Finset.Ico (n g.site g.start) (n g.site g.stop)).image
      (fun j => ((g.site,j),g.kind,g.rank)) ∪ legTickets n l

def legFactor (q : Slot × Bool × Bool) (m : ThreeMarks) : ℝ :=
  matchFactor q.2.1 q.2.2 (markTriple q.1 m)

lemma legOrder.early (h : legOrder r l) (hn : regular n) (hv : legTop r l ≤ v)
    {q : Slot × Bool × Bool} (hq : q ∈ legTickets n l) : q.1.2 < n q.1.1 v := by
  induction l with
  | nil => simp [legTickets] at hq
  | cons g l ih =>
    rw [legTickets,Finset.mem_union] at hq
    rcases hq with hq|hq
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_Ico.mp hk).2.trans_le ((hn _).2.1 hv)
    exact ih h.1 (h.2.1.trans (h.2.2.trans hv)) hq

lemma legOrder.distinct (h : legOrder r (g::l)) (hn : regular n) {j : ℕ}
    (hj : j ∈ Finset.Ico (n g.site g.start) (n g.site g.stop))
    {q : Slot × Bool × Bool} (hq : q ∈ legTickets n l) : (g.site,j) ≠ q.1 := by
  intro he
  have hu := h.1.early hn h.2.1 hq
  rw [← he] at hu
  exact hu.not_ge (Finset.mem_Ico.mp hj).1

lemma legOrder.injective (h : legOrder r l) (hn : regular n) :
    InjOn Prod.fst (legTickets n l : Set (Slot × Bool × Bool)) := by
  induction l with
  | nil => simp [legTickets]
  | cons g l ih =>
    intro q hq q' hq' he
    simp only [Finset.mem_coe,legTickets,Finset.mem_union] at hq hq'
    rcases hq with hq|hq <;> rcases hq' with hq'|hq'
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hq'
      exact Prod.ext he rfl
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
      exact (h.distinct hn ha hq' he).elim
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq'
      exact (h.distinct hn ha hq he.symm).elim
    · exact ih h.1 hq hq' he

lemma slot_inj (g : Leg) : Injective (fun j : ℕ => (((g.site,j),g.kind,g.rank) :
    Slot × Bool × Bool)) := fun _ _ e => congrArg (fun q : Slot × Bool × Bool => q.1.2) e

lemma legOrder.disjoint (h : legOrder r (g::l)) (hn : regular n) :
    Disjoint ((Finset.Ico (n g.site g.start) (n g.site g.stop)).image
      (fun j => (((g.site,j),g.kind,g.rank) : Slot × Bool × Bool))) (legTickets n l) := by
  refine Finset.disjoint_left.mpr fun q hx hy => ?_
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  exact h.distinct hn ha hy rfl

lemma legOrder.card (h : legOrder r l) (hn : regular n) :
    (legTickets n l).card = legCount l n := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [legTickets,Finset.card_union_of_disjoint (h.disjoint hn),
      Finset.card_image_of_injective _ (slot_inj g),Nat.card_Ico,ih h.1,legCount]

lemma legOrder.product (h : legOrder r l) (hn : regular n) (m : ThreeMarks) :
    Real.exp (-(legTotal (withMarks n m) m.2 l : ℝ)) = ∏ q ∈ legTickets n l, legFactor q m := by
  induction l with
  | nil => simp [legTickets,legTotal]
  | cons g l ih =>
    rw [legTickets,Finset.prod_union (h.disjoint hn),Finset.prod_image (slot_inj g).injOn,
      ← ih h.1,legTotal,Nat.cast_add,neg_add,Real.exp_add]
    congr 1
    let p := fun j => m.1.1 (g.site,j) = g.kind ∧ m.1.2 (g.site,j) = g.rank ∧
      m.2 (g.site,j) = true
    let I := Finset.Ico (n g.site g.start) (n g.site g.stop)
    change Real.exp (-((I.filter p).card : ℝ)) = ∏ k ∈ I, if p k then Real.exp (-1) else (1:ℝ)
    rw [← Finset.prod_filter p (fun _ => Real.exp (-1)),Finset.prod_const,
      ← Real.exp_natCast_mul]
    ring_nf

/-- Each leg accepts a proposal with probability at least ρ, before the success bit. -/
def legRate (α β : unitInterval) (ρ : ℝ) (l : List Leg) : Prop :=
  ∀ g ∈ l, ρ ≤ bitMass α g.kind * bitMass β g.rank

lemma legTickets_rate (h : legRate α β ρ l) {q : Slot × Bool × Bool}
    (hq : q ∈ legTickets n l) : ρ ≤ bitMass α q.2.1 * bitMass β q.2.2 := by
  induction l with
  | nil => simp [legTickets] at hq
  | cons g l ih =>
    rw [legTickets,Finset.mem_union] at hq
    rcases hq with hq|hq
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hq
      exact h g (by simp)
    exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) hq

lemma legFactor_mean (hρ : 0 ≤ ρ) (q : Slot × Bool × Bool)
    (hq : ρ ≤ bitMass α q.2.1 * bitMass β q.2.2) :
    (∫ m, legFactor q m ∂threeLaw α β δ) ≤ 1 - 1/2 * ρ * (δ:ℝ) := by
  have e := (triple_law α β δ q.1).hasLaw.integral_comp
    (measurable_of_countable (matchFactor q.2.1 q.2.2)).aestronglyMeasurable
  refine e.trans_le ?_
  rw [triple_integral]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_right _ δ.2.1
  exact mul_le_mul (by linarith [exp_minus_one]) hq hρ (by linarith [exp_minus_one])

lemma legFactor_integral (s : Finset (Slot × Bool × Bool))
    (hi : InjOn Prod.fst (s : Set (Slot × Bool × Bool))) :
    (∫ m, ∏ q ∈ s, legFactor q m ∂threeLaw α β δ) =
      ∏ q ∈ s, ∫ m, legFactor q m ∂threeLaw α β δ := by
  have hi' : Injective (fun q : s => q.val.1) :=
    fun a b he => Subtype.ext (hi a.property b.property he)
  have e := ((markTriple_independent α β δ).precomp hi').integral_fun_prod_comp
    (f:=fun q : s => matchFactor q.val.2.1 q.val.2.2) (fun _ => (markTriple_meas _).aemeasurable)
    (fun _ => (measurable_of_countable _).aestronglyMeasurable)
  rw [← Finset.prod_coe_sort]
  refine Eq.trans (b := ∫ m, ∏ q : s, legFactor q.val m ∂threeLaw α β δ) ?_ e
  apply integral_congr_ae
  filter_upwards with m
  exact (Finset.prod_coe_sort (f := fun q => legFactor q m) (s := s)).symm

lemma legOrder.laplace (h : legOrder r l) (hρ : 0 ≤ ρ) (hl : legRate α β ρ l)
    (δ : unitInterval) (hn : regular n) :
    (∫ m : ThreeMarks, Real.exp (-(legTotal (withMarks n m) m.2 l : ℝ)) ∂threeLaw α β δ) ≤
      (1 - 1/2 * ρ * (δ:ℝ)) ^ legCount l n := by
  simp_rw [h.product hn]
  rw [legFactor_integral _ (h.injective hn),← h.card hn,← Finset.prod_const]
  apply Finset.prod_le_prod₀ _ (fun q hq => legFactor_mean hρ q (legTickets_rate hl hq))
  intro q _
  apply integral_nonneg
  intro m
  simp only [Pi.zero_apply,legFactor,matchFactor]
  split
  · exact (Real.exp_pos _).le
  · exact zero_le_one

def legSample (N : Ω → Counts) (B R : Ω → Bits) (l : List Leg) (p : Ω × Bits) : ℝ :=
  Real.exp (-(legTotal (parentRecord N B R p.1) p.2 l : ℝ))

lemma legLaplace_int (Q : Measure (ParentHistory × Bits)) [IsFiniteMeasure Q] (l : List Leg) :
    Integrable (fun a : ParentHistory × Bits => Real.exp (-(legTotal a.1 a.2 l : ℝ))) Q := by
  refine (integrable_const (1:ℝ)).mono' ((measurable_of_countable (fun j : ℕ =>
    Real.exp (-(j:ℝ)))).comp (legTotal_meas l)).aestronglyMeasurable ?_
  filter_upwards with a
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact neg_nonpos.mpr (Nat.cast_nonneg _)

lemma legSample_int (h : MarkedClocks α P N B) (hr : Priorities β P N B R) (δ : unitInterval)
    (l : List Leg) : Integrable (legSample N B R l) (P.prod (coinLaw δ)) := by
  have h₁ := repeats_input h hr δ
  have : IsFiniteMeasure ((historyLaw (P.map N) α β).prod (coinLaw δ)) := by
    rw [← h₁.map_eq]; infer_instance
  exact h₁.hasLaw.integrable_comp (legLaplace_int _ l)

lemma legSample_mean (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (ho : legOrder r l) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hl : legRate α β ρ l) (δ : unitInterval) :
    (∫ p, legSample N B R l p ∂P.prod (coinLaw δ)) ≤
      Real.exp (-((legLength l : ℝ) * (1/2 * ρ * (δ:ℝ)))) := by
  have h₁ := repeats_input h hr δ
  have h₂ := proposal_sample h β δ
  have : IsFiniteMeasure ((historyLaw (P.map N) α β).prod (coinLaw δ)) := by
    rw [← h₁.map_eq]; infer_instance
  have hi := h₂.hasLaw.integrable_comp (legLaplace_int _ l)
  have hm := (legLaplace_int ((historyLaw (P.map N) α β).prod (coinLaw δ)) l).1
  have e : (∫ p, legSample N B R l p ∂P.prod (coinLaw δ)) =
      ∫ ω, ∫ m : ThreeMarks, Real.exp (-(legTotal (withMarks (N ω) m) m.2 l : ℝ))
        ∂threeLaw α β δ ∂P :=
    (h₁.hasLaw.integral_comp hm).trans
      ((h₂.hasLaw.integral_comp hm).symm.trans (integral_prod _ hi))
  let q : ℝ := 1 - 1/2 * ρ * (δ:ℝ)
  have hq : q ∈ Icc (0:ℝ) 1 := by
    have h₃ := δ.2.1
    have h₄ := δ.2.2
    constructor
    · change 0 ≤ 1 - 1/2 * ρ * (δ:ℝ)
      nlinarith [mul_le_mul_of_nonneg_left h₄ hρ]
    · change 1 - 1/2 * ρ * (δ:ℝ) ≤ 1
      nlinarith [mul_nonneg hρ h₃]
  have hj : Integrable (fun ω => q ^ legCount l (N ω)) P := by
    refine (integrable_const (1:ℝ)).mono' ((measurable_of_countable (fun j : ℕ => q ^ j)).comp
      ((legCount_meas l).comp h.1.1)).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hq.1 _)]
    exact pow_le_one₀ hq.1 hq.2
  have hp : (∫ ω, q ^ legCount l (N ω) ∂P) = Real.exp ((legLength l : ℝ)*(q-1)) :=
    ((ho.poisson h).integral_comp (measurable_of_countable
      (fun j : ℕ => q^j)).aestronglyMeasurable).trans (gap_generating _ _)
  rw [e]
  refine (integral_mono_ae hi.integral_prod_left hj ((depth_and_good h.1).2.mono fun _ hn =>
    ho.laplace hρ hl δ hn.1)).trans (hp.trans_le ?_)
  apply le_of_eq
  congr 1
  change (legLength l : ℝ)*((1 - 1/2 * ρ * (δ:ℝ))-1) = _
  ring

/-- With high probability more than b proposals pass, once the legs are long enough. -/
theorem leg_tail (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (ho : legOrder r l) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hl : legRate α β ρ l) (δ : unitInterval)
    {b : ℝ} (hb : 0 ≤ b) (hs : 6*(1+b) ≤ (δ:ℝ) * ρ * legLength l) :
    (P.prod (coinLaw δ)).real {p | (legTotal (parentRecord N B R p.1) p.2 l : ℝ) ≤ b} ≤
      1/4 := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) (legSample_int h hr δ l) (Real.exp (-b))
  have he := legSample_mean h hr ho hρ hρ' hl δ
  have e : Real.exp (-3) ≤ 1/4 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 3])
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-b))
  refine le_trans ?_ (hm.trans (he.trans ((Real.exp_le_exp.mpr
    (show _ ≤ -b + -3 by nlinarith)).trans ?_)))
  · apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact measureReal_mono fun _ hp => Real.exp_le_exp.mpr (neg_le_neg hp)
  · rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left e (Real.exp_pos _).le

end TetrominoDeposition.Mix
