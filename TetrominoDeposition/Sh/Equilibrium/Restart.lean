/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium). The anchors after a cut run on the resumed
clocks, which are independent of the profile at the cut and have the law of the clocks. One
ring at the origin gives at least the gain q_0 of the profile at the cut. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Equilibrium.Contraction
public import TetrominoDeposition.Speed.AgeRestart

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Topology NNReal

namespace TetrominoDeposition.Sh.Equilibrium

open Graphical Cell Speed

variable {n : Counts}

/-- No anchor falls after a cut at s. -/
lemma flow_ge_from (hp : PathMaxima) (hn : good n) (h : Profile ℝ) {s r : Time} (hsr : s ≤ r)
    (y : ℤ) : h y ≤ run 1 n full s h r y := by
  have hm := ((hp 1 (by simp)).2 n hn full).2 s r hsr y
  have h0 := hm.2.1
  cases hb : best 1 n full s r y y with
  | bot => rw [hb] at h0; exact absurd h0 (by simp)
  | coe v =>
    rw [hb] at h0
    have hv : (0:ℝ) ≤ v := by exact_mod_cast h0
    obtain ⟨⟨cs, hc⟩, -⟩ := ((hm.2.2.1 y).2.1 v).1 hb
    have := (hm.2.2.2 h).2 ⟨y, v, cs, hc, rfl⟩
    linarith

lemma flow_mono_time (hp : PathMaxima) (hn : good n) (h : Profile ℝ) {s r : Time} (hsr : s ≤ r)
    (y : ℤ) : flowOf n h s y ≤ flowOf n h r y := by
  have e : flowOf n h r = run 1 n full s (flowOf n h s) r :=
    flow_comp reads_one hn _ _ zero_le hsr
  rw [e]
  exact flow_ge_from hp hn _ hsr y

/-- q_0 = 1 + max(0, -w(-1), w(0)), the gain of a ring at the origin. -/
def gain (h : Profile ℝ) : ℝ := max (h 0 + 1) (max (h (-1) + 1) (h 1 + 1)) - h 0

/-- A ring at the origin by time r gives at least the gain of the start. -/
lemma gain_le (hp : PathMaxima) (hn : good n) (h : Profile ℝ) {r : Time} (hr : 0 < n 0 r) :
    gain h ≤ flowOf n h r 0 - h 0 := by
  obtain ⟨hring, -⟩ := arrival_spec hn.1 hr
  have hne := nhdsLT_neBot_of_exists_lt ⟨0, hring.1⟩
  have hl (y : ℤ) : h y ≤ leftLim (fun t => flowOf n h t y) (arrival n 0 r 0) :=
    ge_of_tendsto (flow_tendsto_left hn h y hring.1)
      (Filter.Eventually.of_forall fun v => flow_ge hp hn h v y)
  have hj := congrFun (flow_jump hn h hring) 0
  simp only [rise, update_self, zero_sub, zero_add] at hj
  have hmono := flow_mono_time hp hn h (arrival_horizon n 0 r 0) 0
  have hmax := max_le_max (add_le_add_left (hl 0) 1)
    (max_le_max (add_le_add_left (hl (-1)) 1) (add_le_add_left (hl 1) 1))
  unfold gain
  linarith

/-- The clocks resumed at a. -/
def later (a : Time) (n : Counts) : Counts := (resumeAt a (n, marks full)).1

lemma later_good (hn : good n) (a : Time) : good (later a n) := (resume_routes hn a _).1

lemma flow_resume (hp : PathMaxima) (hn : good n) (a r : Time) (h : Profile ℝ) (y : ℤ) :
    run 1 n full a h (a + r) y = flowOf (later a n) h r y := by
  have hR := resume_routes hn a (marks full)
  have hset (cs : List ℤ) (x : ℤ) (v : ℝ) :
      moves 1 (later a n) full 0 y (Ioc 0 r) cs x v ↔
        moves 1 n full a y (Ioc a (a + r)) cs x v := by
    refine and_congr_left' (exists_congr fun q => ?_)
    have := hR.2 ⟨(0, r), zero_le⟩ y cs x q
    simp only [add_zero] at this
    exact this
  have m1 := (((hp 1 (by simp)).2 _ hR.1 full).2 0 r zero_le y).2.2.2 h
  have m2 := (((hp 1 (by simp)).2 n hn full).2 a (a + r) le_self_add y).2.2.2 h
  change IsGreatest {b | ∃ x v cs, moves 1 (later a n) full 0 y (Ioc 0 r) cs x v ∧ b = h x + v} _
    at m1
  simp only [hset] at m1
  exact m2.unique m1

/-- Cut at s, then run on the resumed clocks. -/
lemma flow_cut (hp : PathMaxima) (hn : good n) (h : Profile ℝ) (s r : Time) :
    flowOf n h (s + r) = flowOf (later s n) (flowOf n h s) r := by
  have e : flowOf n h (s + r) = run 1 n full s (flowOf n h s) (s + r) :=
    flow_comp reads_one hn _ _ zero_le le_self_add
  rw [e]
  exact funext (flow_resume hp hn s r _)

lemma flowAt_measurable (hp : PathMaxima) (r : Time) (y : ℤ) :
    Measurable (fun z : Profile ℝ × Counts => flowOf z.2 z.1 r y) := by
  obtain ⟨R, hR, he⟩ := (hp 1 (by simp)).1 0 r y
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

/-- The profile at the cut and the resumed clocks have the law of the profile at the cut and
independent clocks. -/
lemma cut_law (hp : PathMaxima) (hc : Clocks P N) (h : Profile ℝ) (s : Time) :
    IdentDistrib (fun ω => (flowOf (N ω) h s, later s (N ω)))
      (fun z : Ω × Ω => (flowOf (N z.1) h s, N z.2)) P (P.prod P) := by
  have hin := full_inputs hc
  have hR := record_meas hin
  obtain ⟨hI, hD⟩ := cut_inputs hin s
  choose R hRm hRe using (hp 1 (by simp)).1 0 s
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

end TetrominoDeposition.Sh.Equilibrium
