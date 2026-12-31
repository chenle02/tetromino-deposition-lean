/-
Le Chen. T:sh-order, I3, L:sh-i3. I3b. Cut the clocks and restart the bar on independent
increments. Book, Chapter 20. Adapts Sh.Equilibrium.{Growth,Restart} and
Sh.Strict.LaterClocks. The shift of a càdlàg path follows Mix.ZeroExclude.cadlag_move.
-/
module

public import TetrominoDeposition.Sh.UprightStrict.Fixed
public import TetrominoDeposition.Cell.MovedRoute
public import TetrominoDeposition.Cell.RestartInputs
public import TetrominoDeposition.Cell.PrefixMarks
public import TetrominoDeposition.Graphical.Uniqueness
public import TetrominoDeposition.Graphical.Space
public import TetrominoDeposition.TwoPieces.ShJarProofFlow

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.UprightStrict

open Graphical Cell Speed
open Function

variable {n : Counts}

lemma flow_add_const (hp : PathMaxima) (hn : good n) (h : Profile ℝ) (c : ℝ) (r : Time) :
    flowOf n (fun x => h x + c) r = fun y => flowOf n h r y + c := by
  funext y
  have m1 := (((hp (3/4) reward_range).2 n hn full).2 0 r zero_le y).2.2.2 h
  have m2 := (((hp (3/4) reward_range).2 n hn full).2 0 r zero_le y).2.2.2 (fun x => h x + c)
  obtain ⟨x, v, cs, hm, e⟩ := m1.1
  obtain ⟨x', v', cs', hm', e'⟩ := m2.1
  have s1 := m1.2 ⟨x', v', cs', hm', rfl⟩
  have s2 := m2.2 ⟨x, v, cs, hm, rfl⟩
  change flowOf n h r y = _ at e
  change flowOf n (fun x => h x + c) r y = _ at e'
  change _ ≤ flowOf n h r y at s1
  change _ ≤ flowOf n (fun x => h x + c) r y at s2
  linarith

/-- The clocks resumed at a. -/
def later (a : Time) (n : Counts) : Counts := (resumeAt a (n, marks full)).1

lemma later_good (hn : good n) (a : Time) : good (later a n) := (resume_routes hn a _).1

lemma flow_resume (hp : PathMaxima) (hn : good n) (a r : Time) (h : Profile ℝ) (y : ℤ) :
    run (3/4) n full a h (a + r) y = flowOf (later a n) h r y := by
  have hR := resume_routes hn a (marks full)
  have hset (cs : List ℤ) (x : ℤ) (v : ℝ) :
      moves (3/4) (later a n) full 0 y (Ioc 0 r) cs x v ↔
        moves (3/4) n full a y (Ioc a (a + r)) cs x v := by
    refine and_congr_left' (exists_congr fun q => ?_)
    have := hR.2 ⟨(0, r), zero_le⟩ y cs x q
    simp only [add_zero] at this
    exact this
  have m1 := (((hp (3/4) reward_range).2 _ hR.1 full).2 0 r zero_le y).2.2.2 h
  have m2 := (((hp (3/4) reward_range).2 n hn full).2 a (a + r) le_self_add y).2.2.2 h
  change IsGreatest {b | ∃ x v cs, moves (3/4) (later a n) full 0 y (Ioc 0 r) cs x v ∧ b = h x + v} _
    at m1
  simp only [hset] at m1
  exact m2.unique m1

/-- Cut at s, then run on the resumed clocks. -/
lemma flow_cut (hp : PathMaxima) (hn : good n) (h : Profile ℝ) (s r : Time) :
    flowOf n h (s + r) = flowOf (later s n) (flowOf n h s) r := by
  have e : flowOf n h (s + r) = run (3/4) n full s (flowOf n h s) (s + r) :=
    flow_comp (reads_step (3/4)) hn _ _ zero_le le_self_add
  rw [e]
  exact funext (flow_resume hp hn s r _)

lemma flowAt_measurable (hp : PathMaxima) (r : Time) (y : ℤ) :
    Measurable (fun z : Profile ℝ × Counts => flowOf z.2 z.1 r y) := by
  obtain ⟨R, hR, he⟩ := (hp (3/4) reward_range).1 0 r y
  have e : (fun z : Profile ℝ × Counts => flowOf z.2 z.1 r y) =
      fun z => R (stopped z.2 (marks full) r, z.1) := funext fun z => he _ _ _
  rw [e]
  exact hR.comp (((measurable_stopped r).comp (measurable_snd.prodMk measurable_const)).prodMk
    measurable_fst)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

omit [IsProbabilityMeasure P] in
lemma flow_measurable (hp : PathMaxima) (hc : Clocks P N) (h : Profile ℝ) (r : Time) :
    Measurable (fun ω => flowOf (N ω) h r) :=
  Measurable.of_eval fun y => (flowAt_measurable hp r y).comp (measurable_const.prodMk hc.1)

lemma full_inputs (hc : Clocks P N) :
    Inputs (Measure.dirac (cell true)) P N (fun _ => marks full) :=
  TwoPieces.ShJar.inputs hc (cell true)

lemma later_law (hc : Clocks P N) (s : Time) :
    IdentDistrib (fun ω => later s (N ω)) N P P :=
  (cut_inputs (full_inputs hc) s).2.comp measurable_fst

/-- The profile at the cut and the resumed clocks have the law of the profile at the cut and
independent clocks. -/
lemma cut_law (hp : PathMaxima) (hc : Clocks P N) (h : Profile ℝ) (s : Time) :
    IdentDistrib (fun ω => (flowOf (N ω) h s, later s (N ω)))
      (fun z : Ω × Ω => (flowOf (N z.1) h s, N z.2)) P (P.prod P) := by
  have hin := full_inputs hc
  have hR := record_meas hin
  obtain ⟨hI, hD⟩ := cut_inputs hin s
  choose R hRm hRe using (hp (3/4) reward_range).1 0 s
  let Φ : Counts × Marks → Profile ℝ := fun c x => R x (c, h)
  have hΦ : Measurable Φ :=
    Measurable.of_eval fun x => (hRm x).comp (measurable_id.prodMk measurable_const)
  have hY := flow_measurable hp hc h s
  have hL : Measurable (fun ω => later s (N ω)) :=
    measurable_fst.comp ((resume_meas s).comp hR)
  have hI' : IndepFun (fun ω => flowOf (N ω) h s) (fun ω => later s (N ω)) P := by
    have k := hI.comp hΦ measurable_fst
    have e : (fun ω => flowOf (N ω) h s) =
        Φ ∘ (atCut s ∘ recordOf N (fun _ : Ω => marks full)) :=
      funext fun ω => funext fun x => hRe x _ _ _
    rw [e]
    exact k
  have hD' : P.map (fun ω => later s (N ω)) = P.map N := (hD.comp measurable_fst).map_eq
  refine ⟨(hY.prodMk hL).aemeasurable,
    ((hY.comp measurable_fst).prodMk (hc.1.comp measurable_snd)).aemeasurable, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hL.aemeasurable).mp hI', hD',
    Measure.map_prod_map _ _ hY hc.1]
  rfl

private lemma cadlag_move {E : Type*} [TopologicalSpace E] {f : Time → E} (hf : IsCadlag f) (a : Time) :
    IsCadlag fun u => f (a + u) := by
  constructor
  · intro u
    refine (hf.1 (a + u)).comp (by fun_prop) fun v (hv : u < v) => ?_
    exact (add_lt_add_iff_left a).mpr hv
  · intro u
    obtain ⟨l,hl⟩ := hf.2 (a + u)
    refine ⟨l,hl.comp (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩)⟩
    · exact ((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v (hv : v < u)
      exact (add_lt_add_iff_left a).mpr hv

omit [IsProbabilityMeasure P] in
theorem later_clocks (h : Clocks P N) (a : Time) : Clocks P (fun ω => later a (N ω)) := by
  obtain ⟨mN, path, ind, inc, law⟩ := h
  have ev (i : ℤ) (u : Time) : Measurable fun v : Counts => v i u :=
    (measurable_pi_apply u).comp (measurable_pi_apply i)
  have cN : Measurable (later a) := Measurable.of_eval fun i => Measurable.of_eval fun u =>
    (ev _ _).sub (ev _ _)
  have sub (i : ℤ) {s t : Time} (hst : s ≤ t) : (fun ω => N ω i (a+t) - N ω i (a+s)) =ᵐ[P]
      fun ω => later a (N ω) i t - later a (N ω) i s := by
    filter_upwards [path] with ω hω
    have h1 := (hω i).2.1 (le_self_add : a ≤ a + s)
    have h2 := (hω i).2.1 ((add_le_add_iff_left a).mpr hst)
    change _ = (N ω i (a+t) - N ω i a) - (N ω i (a+s) - N ω i a)
    omega
  refine ⟨cN.comp mN, ?_, ?_, ?_, ?_⟩
  · filter_upwards [path] with ω hω i
    refine ⟨by simp [later, resumeAt], fun u v huv => ?_, ?_⟩
    · exact Nat.sub_le_sub_right ((hω i).2.1 ((add_le_add_iff_left a).mpr huv)) _
    · exact (cadlag_move (hω i).2.2 a).continuous_comp
        (continuous_of_discreteTopology (f := fun k : ℕ => k - N ω i a))
  · exact ind.comp (fun _ (v : Time → ℕ) u => v (a + u) - v a) fun _ =>
      Measurable.of_eval fun u => (measurable_pi_apply _).sub (measurable_pi_apply _)
  · intro i m τ hτ
    exact (inc i m (fun j => a + τ j) (fun _ _ h => (add_le_add_iff_left a).mpr (hτ h))).congr
      fun j => sub i (hτ (Fin.castSucc_le_succ j))
  · intro i s t hst
    have := law i (a+s) (a+t) ((add_le_add_iff_left a).mpr hst)
    rw [add_tsub_add_eq_tsub_left] at this
    exact this.congr (sub i hst).symm

end TetrominoDeposition.Sh.UprightStrict
