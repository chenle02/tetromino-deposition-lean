/-
Le Chen. T:sh-order, I3, L:sh-i3. I3b. Spatial laws at each age and for two initial
profiles. Book, Chapter 20. Adapts Sh.Equilibrium.{Loss,Moment}. The translated pair uses a
joint map.
-/
module

public import TetrominoDeposition.Sh.UprightStrict.Restart

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.UprightStrict

open Graphical Cell Speed

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma grad_eval (i : ℤ) : Measurable (fun h : Profile ℝ => grad h i) :=
  (measurable_pi_apply _).sub (measurable_pi_apply _)

lemma pair_eval : Measurable (gradPair : Profile ℝ × Profile ℝ → ℤ → ℝ × ℝ) :=
  Measurable.of_eval fun i =>
    ((grad_eval i).comp measurable_fst).prodMk ((grad_eval i).comp measurable_snd)

/-- The gradients at age t and those of the line, read from the clocks. -/
def ageField (t : Time) (e : ℝ) (n : Counts) : ℤ → ℝ × ℝ :=
  gradPair (flowOf n (line e) t, line e)

lemma ageField_measurable (hp : PathMaxima) (t : Time) (e : ℝ) : Measurable (ageField t e) := by
  have h : Measurable (fun n : Counts => flowOf n (line e) t) :=
    Measurable.of_eval fun y => (flowAt_measurable hp t y).comp
      (measurable_const.prodMk measurable_id)
  exact pair_eval.comp (h.prodMk measurable_const)

lemma ageField_shift (hp : PathMaxima) {n : Counts} (hn : good n) (t : Time) (e : ℝ) (d : ℤ) :
    ageField t e (shift d n) = shift d (ageField t e n) := by
  have h1 : shift d (fun x => line e x + -(e * d)) = line e := by
    funext x; simp only [shift, line]; push_cast; ring
  have h2 : flowOf (shift d n) (line e) t = fun y => flowOf n (line e) t (y + d) + -(e * d) := by
    have k := translate_flow (reads_step (3/4)) hn (marks full) d 0 (fun x => line e x + -(e * d)) t
    rw [h1] at k
    change flowOf (shift d n) (line e) t = shift d (flowOf n (fun x => line e x + -(e * d)) t) at k
    rw [k, flow_add_const hp hn]
    rfl
  funext i
  have e1 : i + 1 + d = i + d + 1 := by ring
  refine Prod.ext ?_ ?_
  · simp only [ageField, gradPair, grad, shift, h2, e1]; ring
  · simp only [ageField, gradPair, grad, shift, line]; push_cast; ring

/-- The gradients at each age are stationary in space. -/
lemma ageField_law (hp : PathMaxima) (hc : Clocks P N) (t : Time) (e : ℝ) (d : ℤ) :
    IdentDistrib (fun ω => shift d (ageField t e (N ω))) (fun ω => ageField t e (N ω)) P P := by
  have hm := ageField_measurable hp t e
  have k := ((catalogue_input_shift (full_inputs hc) d).comp measurable_fst).comp hm
  refine IdentDistrib.trans (IdentDistrib.of_ae_eq ?_ ?_) k
  · exact ((Measurable.of_eval fun x => measurable_pi_apply (x + d) :
      Measurable (shift d : (ℤ → ℝ × ℝ) → _)).comp (hm.comp hc.1)).aemeasurable
  · filter_upwards [search_event hc] with ω hω
    exact (ageField_shift hp hω.1 t e d).symm

omit [MeasurableSpace Ω] in
lemma score_flow (hs : ScoreMaxima) {ω : Ω} (hn : good (N ω)) (t : Time) (e : ℝ) (i : ℤ) :
    Upright.field N t e i ω = flowOf (N ω) (line e) t i - e * i :=
  ((hs (3/4) reward_range (N ω) hn full i (initialWindow t) e).1).symm

/-- Transfer I1 integrability from tilted scores to the heights. -/
lemma height_integrable (hs : ScoreMaxima) (hc : Clocks P N)
    (hi : ∀ (t : Time) (u : ℝ) (i : ℤ), Integrable (Upright.field N t u i) P)
    (t : Time) (e : ℝ) (i : ℤ) : Integrable (fun ω => flowOf (N ω) (line e) t i) P := by
  refine ((hi t e i).add (integrable_const (e * i))).congr ?_
  filter_upwards [search_event hc] with ω hω
  simp only [Pi.add_apply]
  rw [score_flow hs hω.1]
  ring

def height (P : Measure Ω) (N : Ω → Counts) (e : ℝ) (t : Time) : ℝ :=
  ∫ ω, flowOf (N ω) (line e) t 0 ∂P

omit [IsProbabilityMeasure P] in
lemma height_mean [IsProbabilityMeasure P] (hs : ScoreMaxima) (hc : Clocks P N) (e : ℝ) (t : Time) :
    height P N e t = Upright.Growth.mean P N t e := by
  refine integral_congr_ae ?_
  filter_upwards [search_event hc] with ω hω
  rw [score_flow hs hω.1]
  simp

lemma flow_start {n : Counts} (hn : good n) (h : Profile ℝ) : flowOf n h 0 = h :=
  flow_init (reads_step (3/4)) hn.1 (marks full) h le_rfl

lemma height_zero (hc : Clocks P N) (e : ℝ) : height P N e 0 = 0 := by
  unfold height
  rw [integral_congr_ae (g := fun _ => (0:ℝ)) ?_, integral_zero]
  filter_upwards [search_event hc] with ω hω
  rw [flow_start hω.1]
  simp [line]

/-- The pair of the age-t profile and the line. -/
def agePair (N : Ω → Counts) (t : Time) (e : ℝ) (ω : Ω) : Profile ℝ × Profile ℝ :=
  (flowOf (N ω) (line e) t, line e)

omit [IsProbabilityMeasure P] in
lemma agePair_measurable (hp : PathMaxima) (hc : Clocks P N) (t : Time) (e : ℝ) :
    Measurable (agePair N t e) := (flow_measurable hp hc _ t).prodMk measurable_const

lemma agePair_stationary (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (hi : ∀ (t : Time) (u : ℝ) (i : ℤ), Integrable (Upright.field N t u i) P) (t : Time) (e : ℝ) :
    JointlyStationary (P.map (agePair N t e)) := by
  have hA := agePair_measurable hp hc t e
  refine ⟨fun d => ?_, ?_, ?_⟩
  · have hsh : Measurable (fun p : (Profile ℝ × Profile ℝ) => shift d (gradPair p)) :=
      (Measurable.of_eval fun x => measurable_pi_apply (x + d) :
        Measurable (shift d : (ℤ → ℝ × ℝ) → _)).comp pair_eval
    refine ⟨hsh.aemeasurable, ?_⟩
    rw [Measure.map_map hsh hA, Measure.map_map pair_eval hA]
    exact (ageField_law hp hc t e d).map_eq
  · refine (integrable_map_measure
      ((grad_eval 0).comp measurable_fst).aestronglyMeasurable hA.aemeasurable).2 ?_
    exact (height_integrable hs hc hi t e (0+1)).sub (height_integrable hs hc hi t e 0)
  · refine (integrable_map_measure
      ((grad_eval 0).comp measurable_snd).aestronglyMeasurable hA.aemeasurable).2 ?_
    exact integrable_const (grad (line e) 0)

lemma bond_integrable (hs : ScoreMaxima) (hc : Clocks P N)
    (hi : ∀ (t : Time) (u : ℝ) (i : ℤ), Integrable (Upright.field N t u i) P)
    (t : Time) (e : ℝ) (i : ℤ) : Integrable (Upright.Equilibrium.bond N t e i) P :=
  (height_integrable hs hc hi t e (i+1)).sub (height_integrable hs hc hi t e i)

lemma height_site (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (hi : ∀ (t : Time) (u : ℝ) (i : ℤ), Integrable (Upright.field N t u i) P)
    (e : ℝ) (t : Time) (d : ℤ) :
    ∫ ω, flowOf (N ω) (line e) t d ∂P = height P N e t + e * d := by
  have hF : Measurable fun n : Counts => flowOf n (line e) t 0 :=
    (flowAt_measurable hp t 0).comp (measurable_const.prodMk measurable_id)
  have k := (((catalogue_input_shift (full_inputs hc) d).comp measurable_fst).comp hF).integral_eq
  have h1 : ∫ ω, (flowOf (N ω) (line e) t d - e * d) ∂P = height P N e t := by
    refine Eq.trans (integral_congr_ae ?_) k
    filter_upwards [search_event hc] with ω hω
    have h2 : flowOf (shift d (N ω)) (line e) t 0 = flowOf (N ω) (line e) t d - e * d := by
      have h3 : shift d (fun x => line e x + -(e * d)) = line e := by
        funext x; simp only [shift, line]; push_cast; ring
      have k := translate_flow (reads_step (3/4)) hω.1 (marks full) d 0 (fun x => line e x + -(e * d)) t
      rw [h3] at k
      change flowOf (shift d (N ω)) (line e) t =
        shift d (flowOf (N ω) (fun x => line e x + -(e * d)) t) at k
      rw [flow_add_const hp hω.1] at k
      rw [k]
      simp only [shift, zero_add]
      ring
    exact h2.symm
  rw [integral_sub (height_integrable hs hc hi t e d) (integrable_const _)] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  linarith

/-- Shift a fresh clock record and both starting profiles. Each profile
may be recentered by its own constant. -/
lemma shift_gradient {n : Counts} (hn : good n) (p : Profile ℝ) (c : ℝ) (t : Time) (i : ℤ) :
    grad (flowOf (shift i n) (fun x => p (x+i) + c) t) 0 = grad (flowOf n p t) i := by
  have h := translate_flow (reads_step (3/4)) hn (marks full) i 0 (fun x => p x + c) t
  change flowOf (shift i n) (fun x => p (x+i) + c) t =
    shift i (flowOf n (fun x => p x + c) t) at h
  rw [h, flow_add_const pathMaxima hn]
  simp only [grad, shift, zero_add, add_comm 1 i]
  ring

lemma line_shift {n : Counts} (hn : good n) (e : ℝ) (t : Time) (i : ℤ) :
    flowOf (shift i n) (line e) t = fun x => flowOf n (line e) t (x+i) + -(e*i) := by
  have h : shift i (fun x => line e x + -(e * i)) = line e := by
    funext x
    simp only [line, shift]
    push_cast
    ring
  have k := translate_flow (reads_step (3/4)) hn (marks full) i 0 (fun x => line e x + -(e*i)) t
  rw [h] at k
  change flowOf (shift i n) (line e) t = shift i (flowOf n (fun x => line e x + -(e*i)) t) at k
  rw [k, flow_add_const pathMaxima hn]
  rfl

lemma line_grad_shift {n : Counts} (hn : good n) (e : ℝ) (t : Time) (i : ℤ) :
    grad (flowOf (shift i n) (line e) t) 0 = grad (flowOf n (line e) t) i := by
  simp only [grad, line_shift hn, zero_add, add_comm 1 i]
  ring

lemma clock_shift (hN : Clocks P N) (i : ℤ) :
    IdentDistrib (fun ω => shift i (N ω)) N P P :=
  (catalogue_input_shift (full_inputs hN) i).comp measurable_fst

lemma bond_site (hN : Clocks P N) (t : Time) (e : ℝ) (i : ℤ) :
    IdentDistrib (Upright.Equilibrium.bond N t e i) (Upright.Equilibrium.bond N t e 0) P P := by
  have F : Measurable (fun n : Counts => grad (flowOf n (line e) t) 0) :=
    (grad_eval 0).comp (Measurable.of_eval fun j => (flowAt_measurable pathMaxima t j).comp
      (measurable_const.prodMk measurable_id))
  have k := (clock_shift hN i).comp F
  exact (IdentDistrib.of_ae_eq k.aemeasurable_fst
    ((search_event hN).mono fun ω hω => line_grad_shift hω.1 e t i)).symm.trans k

/-- Spatial translation on the two independent coordinates of a product law. -/
lemma prod_shift {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} [IsProbabilityMeasure μ] {X Y : A → B}
    (hX : Measurable X) (hY : Measurable Y) (eq : μ.map X = μ.map Y)
    (hN : Clocks P N) (i : ℤ) :
    IdentDistrib (fun z : A × Ω => (X z.1, shift i (N z.2)))
      (fun z : A × Ω => (Y z.1, N z.2)) (μ.prod P) (μ.prod P) := by
  have hS : Measurable fun ω => shift i (N ω) :=
    Measurable.of_eval fun j => (measurable_pi_apply (j+i)).comp hN.1
  refine ⟨((hX.comp measurable_fst).prodMk (hS.comp measurable_snd)).aemeasurable,
    ((hY.comp measurable_fst).prodMk (hN.1.comp measurable_snd)).aemeasurable, ?_⟩
  exact (Measure.map_prod_map μ P hX hS).symm.trans (by
    rw [eq, (clock_shift hN i).map_eq]
    exact Measure.map_prod_map μ P hY hN.1)

end TetrominoDeposition.Sh.UprightStrict
