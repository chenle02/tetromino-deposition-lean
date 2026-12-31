/-
Le Chen. The mean gain under a slope limit is additive in time (I7, step (a)). On fresh clocks
after the cut the flow restarts from the evolved profile (`integral_restart`); the gain is
unchanged by a constant shift, and the pinned evolved profile has law ν (`slope_dynamics`).
Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.GainIntegrable
public import TetrominoDeposition.Speed.RestartLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u : ℝ} {ν : Measure (Profile ℝ)}

lemma evolveAt_add_const (X : Diagram Ω) {ω : Ω} (hn : good (X.N ω)) (u t : ℝ) (Q : Profile ℝ)
    (c : ℝ) (y : ℤ) :
    evolveAt X u t (fun i => Q i + c) ω y = evolveAt X u t Q ω y + c := by
  have hd0 := d_pos X
  have hf := flow_add_const (b := X.B ω) hn (physProfile X u Q) (c / X.d) (X.physical t)
  have e : (fun i : ℤ => (Q i + c + u * i) / X.d) = fun x => physProfile X u Q x + c / X.d := by
    funext i; simp only [physProfile]; ring
  simp only [evolveAt, Diagram.evolve]
  rw [e]
  have := congrFun hf y
  simp only [flowOf] at this
  rw [this, show (fun i : ℤ => (Q i + u * i) / X.d) = physProfile X u Q from rfl]
  generalize flow realStep (X.N ω) (marks (X.B ω)) 0 (physProfile X u Q) (X.physical t) y = f
  field_simp
  ring

/-- The gain at site y from Q. -/
def gain0 (X : Diagram Ω) (u t : ℝ) (y : ℤ) (Q : Profile ℝ) (ω : Ω) : ℝ :=
  evolveAt X u t Q ω y - Q y

lemma gain0_repin (X : Diagram Ω) {ω : Ω} (hn : good (X.N ω)) (u t : ℝ) (y : ℤ)
    (Q : Profile ℝ) : gain0 X u t y (repin Q) ω = gain0 X u t y Q ω := by
  have := evolveAt_add_const X hn u t Q (-(Q 0)) y
  show evolveAt X u t (fun i => Q i - Q 0) ω y - (Q y - Q 0) = evolveAt X u t Q ω y - Q y
  rw [show (fun i => Q i - Q 0) = fun i => Q i + -(Q 0) from funext fun i => by ring, this]
  ring

/-- Restart at the cut for a fixed initial profile. -/
lemma restart_gain (X : Diagram Ω) (u : ℝ) (y : ℤ) (P : Profile ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) :
    ∫ ω, (evolveAt X u (s+t) P ω y - evolveAt X u s P ω y) ∂X.law =
      ∫ z, gain0 X u t y (evolveAt X u s P z.1) z.2 ∂(X.law.prod X.law) := by
  haveI := X.prob
  have hd0 := d_pos X
  set a := X.physical s
  set r := X.physical t
  set H := physProfile X u P
  set Φ : Counts × Marks → Pair := fun c => (fun x => flowRead 0 a x (c, H),
    fun x => flowRead 0 a x (c, H)) with hΦ
  have hΦm : Measurable Φ :=
    (Measurable.of_eval fun x => (flowRead_measurable 0 a x).comp
      (measurable_id.prodMk measurable_const)).prodMk
    (Measurable.of_eval fun x => (flowRead_measurable 0 a x).comp
      (measurable_id.prodMk measurable_const))
  set F : Pair × (Counts × Marks) → ℝ := fun w =>
    X.d * flow realStep w.2.1 w.2.2 0 w.1.1 r y - X.d * w.1.1 y - X.drift * t with hF
  have hFm : Measurable F :=
    ((measurable_const.mul ((flowAt_measurable 0 r y).comp
      (measurable_snd.prodMk measurable_fst.fst))).sub
      (measurable_const.mul ((measurable_pi_apply y).comp measurable_fst.fst))).sub
      measurable_const
  have hg := search_event X.clocks.1
  have hrec (ω : Ω) : recordOf X.N (marks ∘ X.B) ω = (X.N ω, marks (X.B ω)) := rfl
  have hcut' (ω : Ω) : (Φ (atCut a (X.N ω, marks (X.B ω)))).1 =
      flow realStep (X.N ω) (marks (X.B ω)) 0 H a := by
    funext x
    simp only [hΦ, atCut]
    exact (flow_read 0 a x _ _ H).symm
  have hcut (ω : Ω) : (Φ (atCut a (recordOf X.N (marks ∘ X.B) ω))).1 =
      flow realStep (X.N ω) (marks (X.B ω)) 0 H a := by
    rw [hrec]; exact hcut' ω
  have hL : ∫ ω, (evolveAt X u (s+t) P ω y - evolveAt X u s P ω y) ∂X.law =
      ∫ ω, F (Φ (atCut a (recordOf X.N (marks ∘ X.B) ω)),
        resumeAt a (recordOf X.N (marks ∘ X.B) ω)) ∂X.law := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with ω hω
    simp only [hF, hcut]
    rw [hrec]
    have hc := flow_comp reads_real hω.1 (marks (X.B ω)) H (zero_le : (0:Time) ≤ a)
      (le_self_add : a ≤ a + r)
    have hr := flow_resume hω.1 (marks (X.B ω)) a r
      (flow realStep (X.N ω) (marks (X.B ω)) 0 H a) y
    simp only [evolveAt, Diagram.evolve]
    rw [X.physical_add hs ht]
    change X.d * flow realStep (X.N ω) (marks (X.B ω)) 0 H (a + r) y - _ - _ -
      (X.d * flow realStep (X.N ω) (marks (X.B ω)) 0 H a y - _ - _) = _
    rw [hc, hr]
    ring
  rw [hL, integral_restart X Φ hΦm a hFm]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hg,
    Measure.quasiMeasurePreserving_snd.ae hg] with z h1 h2
  simp only [hF, hrec, hcut']
  -- the evolved profile as a constant shift of the cut flow
  have hQ : (fun i => evolveAt X u s P z.1 i) = fun i =>
      (fun j => X.d * flow realStep (X.N z.1) (marks (X.B z.1)) 0 H a j - u * j) i +
        -(X.drift * s) := by
    funext i
    show X.d * flow realStep (X.N z.1) (marks (X.B z.1)) 0 H a i - X.drift * s - u * i = _
    ring
  simp only [gain0]
  rw [show evolveAt X u s P z.1 = fun i => evolveAt X u s P z.1 i from rfl, hQ,
    evolveAt_add_const X h2.1]
  simp only [evolveAt, Diagram.evolve]
  have e : (fun i : ℤ => (X.d * flow realStep (X.N z.1) (marks (X.B z.1)) 0 H a i - u * i +
      u * i) / X.d) = flow realStep (X.N z.1) (marks (X.B z.1)) 0 H a := by
    funext i; field_simp; ring
  rw [e]
  ring

/-- The mean gain at site y over sticky time t under ν. -/
def meanGain (X : Diagram Ω) (u : ℝ) (ν : Measure (Profile ℝ)) (y : ℤ) (t : ℝ) : ℝ :=
  ∫ z, gain0 X u t y z.1 z.2 ∂(ν.prod X.law)

/-- Additivity of the mean gain. -/
theorem meanGain_add (hl : SlopeLimit X u ν) (y : ℤ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    meanGain X u ν y (s + t) = meanGain X u ν y s + meanGain X u ν y t := by
  have := hl.1
  have := X.prob
  have hi (t : ℝ) : Integrable (fun z : Profile ℝ × Ω => gain0 X u t y z.1 z.2) (ν.prod X.law) :=
    gain_integrable hl t y
  -- split the gain at time s
  have hd : Integrable (fun z : Profile ℝ × Ω =>
      evolveAt X u (s+t) z.1 z.2 y - evolveAt X u s z.1 z.2 y) (ν.prod X.law) :=
    ((hi (s+t)).sub (hi s)).congr (Eventually.of_forall fun z => by simp [gain0])
  have e1 : meanGain X u ν y (s + t) = (∫ z, (evolveAt X u (s+t) z.1 z.2 y -
      evolveAt X u s z.1 z.2 y) ∂(ν.prod X.law)) + meanGain X u ν y s := by
    unfold meanGain
    rw [← integral_add hd (hi s)]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp [gain0])
  rw [e1, add_comm]
  congr 1
  -- the measure-preserving restart map
  set Ψ : Profile ℝ × Ω → Profile ℝ := fun z => repin (evolveAt X u s z.1 z.2) with hΨ
  have hΨp : MeasurePreserving Ψ (ν.prod X.law) ν :=
    ⟨repin_continuous.measurable.comp (evolveAt_measurable X u s), (slope_dynamics hl hs).map_eq⟩
  have hT : MeasurePreserving (fun w : Profile ℝ × (Ω × Ω) => (Ψ (w.1, w.2.1), w.2.2))
      (ν.prod (X.law.prod X.law)) (ν.prod X.law) := by
    have h1 := (hΨp.prod (MeasurePreserving.id X.law)).comp
      (measurePreserving_prodAssoc ν X.law X.law).symm
    convert h1 using 1
    funext w
    rfl
  have hg := search_event X.clocks.1
  have hint' : Integrable (fun w : Profile ℝ × (Ω × Ω) => gain0 X u t y (Ψ (w.1, w.2.1)) w.2.2)
      (ν.prod (X.law.prod X.law)) :=
    hT.integrable_comp_of_integrable (g := fun z : Profile ℝ × Ω => gain0 X u t y z.1 z.2) (hi t)
  calc ∫ z, (evolveAt X u (s+t) z.1 z.2 y - evolveAt X u s z.1 z.2 y) ∂(ν.prod X.law)
      = ∫ P, ∫ ω, (evolveAt X u (s+t) P ω y - evolveAt X u s P ω y) ∂X.law ∂ν :=
        integral_prod _ hd
    _ = ∫ P, ∫ w, gain0 X u t y (evolveAt X u s P w.1) w.2 ∂(X.law.prod X.law) ∂ν :=
        integral_congr_ae (Eventually.of_forall fun P => restart_gain X u y P hs ht)
    _ = ∫ P, ∫ w, gain0 X u t y (Ψ (P, w.1)) w.2 ∂(X.law.prod X.law) ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun P => ?_)
        refine integral_congr_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae hg] with w hw
        exact (gain0_repin X hw.1 u t y _).symm
    _ = ∫ w, gain0 X u t y (Ψ (w.1, w.2.1)) w.2.2 ∂(ν.prod (X.law.prod X.law)) :=
        (integral_prod _ hint').symm
    _ = meanGain X u ν y t := by
        have := integral_map hT.measurable.aemeasurable
          (f := fun z : Profile ℝ × Ω => gain0 X u t y z.1 z.2)
          (by rw [hT.map_eq]; exact (hi t).aestronglyMeasurable)
        rw [hT.map_eq] at this
        exact this.symm

end TetrominoDeposition.Speed
