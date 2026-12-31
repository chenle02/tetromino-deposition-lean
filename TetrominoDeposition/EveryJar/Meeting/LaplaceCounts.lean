/-
Le Chen. L:jar-meeting, Chapter 13. Generating functions over the successive increments on the
selected anchors. The upper factor is one on infrequent letters.
-/
module

public import TetrominoDeposition.EveryJar.Meeting.LaplaceGaps

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.EveryJar.Meeting

open Graphical Cell Cell.Retention

variable {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {t : Time} {O : JarHistory}
  {l : List (Key × ℤ)} {n : Counts}

def weighted (μ : Measure Mark) (δ : unitInterval) (O : JarHistory) (t : Time) :
    List (Key × ℤ) → Counts → ℝ
  | [], _ => 1
  | (p,_)::s,n => base μ δ (O.2 p) ^
      (n p.1 (stamp O.1 t p) - n p.1 (jarHeadTime O.1 t s)) * weighted μ δ O t s n

lemma weighted_product (μ : Measure Mark) (δ : unitInterval) (g : ordered O t l)
    (hn : regular n) :
    (∏ q ∈ gapTickets (clockRecord O) 0 t (l.map Prod.fst) n, base μ δ (O.2 q.2)) =
      weighted μ δ O t l n := by
  induction l with
  | nil => simp [gapTickets, weighted]
  | cons z l ih =>
    have hg : ordered O t l := g.1
    rw [List.map_cons, gapTickets, Finset.prod_union (gapOrder.disjoint hg hn _ _),
      ih hg, weighted, head_time, ticketsAt, Finset.prod_image (ticket_inj _).injOn]
    simp only [ticketAt, Finset.prod_const, Nat.card_Ico, clockRecord]

lemma weighted_meas (μ : Measure Mark) (δ : unitInterval) (O : JarHistory)
    (t : Time) (l : List (Key × ℤ)) : Measurable (weighted μ δ O t l) := by
  induction l with
  | nil => exact measurable_const
  | cons z l ih =>
    have h (t : Time) : Measurable fun n : Counts => n z.1.1 t :=
      (measurable_pi_apply _).eval
    exact ((measurable_of_countable (fun k : ℕ => base μ δ (O.2 z.1) ^ k)).comp
      ((h _).sub (h _))).mul ih

lemma weighted_bounds (μ : Measure Mark) (δ : unitInterval) (O : JarHistory)
    (t : Time) (l : List (Key × ℤ)) (n : Counts) : weighted μ δ O t l n ∈ Icc (0:ℝ) 1 := by
  induction l with
  | nil => exact ⟨zero_le_one, le_rfl⟩
  | cons z l ih =>
    have hb := base_bounds μ δ (O.2 z.1)
    rw [weighted]
    exact ⟨mul_nonneg (pow_nonneg hb.1 _) ih.1,
      (mul_le_mul (pow_le_one₀ hb.1 hb.2) ih.2 ih.1 zero_le_one).trans_eq (one_mul 1)⟩

lemma weighted_past (μ : Measure Mark) (δ : unitInterval) (g : ordered O t l)
    {v : Time} (hv : jarHeadTime O.1 t l ≤ v) (n : Counts) :
    weighted μ δ O t l (spent v n) = weighted μ δ O t l n := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    change stamp O.1 t z.1 ≤ v at hv
    have he : jarHeadTime O.1 t l ≤ v := by
      rw [head_time]
      exact g.2.le.trans hv
    rw [weighted, weighted, ih g.1 he]
    simp only [spent, min_eq_left hv, min_eq_left he]

omit [IsProbabilityMeasure μ] in
lemma independent_tail (h : Inputs μ P N B) (δ : unitInterval) (g : ordered O t l)
    (i : ℤ) {v : Time} (hv : jarHeadTime O.1 t l ≤ v) :
    IndepFun (fun ω => N ω i v - N ω i (jarHeadTime O.1 t l))
      (fun ω => weighted μ δ O t l (N ω)) P := by
  let a := jarHeadTime O.1 t l
  have hm : Measurable fun n : Counts => n i (v-a) := (measurable_pi_apply i).eval
  have he := (uncolour_law h a).1.symm.comp hm (weighted_meas μ δ O t l)
  have h₁ : (fun n : Counts => n i (v-a)) ∘ (elapsed a ∘ N) =
      fun ω => N ω i v - N ω i a := by
    funext ω
    exact congrArg (fun t => N ω i t - N ω i a) (add_tsub_cancel_of_le hv)
  have h₂ : weighted μ δ O t l ∘ (spent a ∘ N) =
      fun ω => weighted μ δ O t l (N ω) :=
    funext fun ω => weighted_past μ δ g le_rfl _
  rw [h₁, h₂] at he
  exact he

omit [IsProbabilityMeasure μ] in
lemma weighted_exp (h : Inputs μ P N B) (δ : unitInterval) (g : ordered O t l) :
    (∫ ω, weighted μ δ O t l (N ω) ∂P) =
      Real.exp (-(δ:ℝ) / 16384 * frequentTime μ O.1 O.2 t l) := by
  induction l with
  | nil => simp [weighted, frequentTime]
  | cons z l ih =>
    have hg : ordered O t l := g.1
    have hv : jarHeadTime O.1 t l ≤ stamp O.1 t z.1 := by
      rw [head_time]
      exact g.2.le
    have hp := h.1.2.2.2.2 z.1.1 _ _ hv
    have hm := measurable_of_countable (fun j : ℕ => base μ δ (O.2 z.1) ^ j)
    have ind := (independent_tail h δ hg z.1.1 hv).comp hm measurable_id
    have hf := ind.integral_fun_mul_eq_mul_integral
      (hm.comp_aemeasurable hp.aemeasurable).aestronglyMeasurable
      ((weighted_meas μ δ O t l).comp h.1.1).aestronglyMeasurable
    refine hf.trans ((congrArg₂ (· * ·)
      ((hp.integral_comp hm.aestronglyMeasurable).trans (gap_generating _ _))
      (ih hg)).trans ?_)
    rw [NNReal.coe_sub hv, ← Real.exp_add, frequentTime]
    congr 1
    unfold base
    split <;> ring

end TetrominoDeposition.EveryJar.Meeting
