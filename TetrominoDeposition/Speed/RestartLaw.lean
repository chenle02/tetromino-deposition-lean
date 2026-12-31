/-
Le Chen. Evolving the age-s profile on fresh clocks for time t gives the law of the age-(s+t)
profile. Pathwise on good clocks: the age-(s+t) profile is the pinned profile of the flow on
the clocks resumed at phys s, started from the flow at the cut (`flow_comp`, `flow_resume`);
the evolved age-s profile is the pinned profile of the same flow on fresh clocks
(`flow_add_const` removes the pinning constant). The cut is read from the stopped clocks,
independent of the resumed ones (`cut_inputs`). Book, Chapter 14 (I4).
-/
module

public import TetrominoDeposition.Speed.AgeContraction
public import TetrominoDeposition.Speed.SlopeProfile

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

/-- The pinned, slope-removed profile of a flow profile. -/
def pinFlow (u : ℝ) (h : Profile ℝ) : Profile ℝ := fun i =>
  X.d * (h i - u / X.d * i) - X.d * (h 0 - u / X.d * 0)

lemma pinFlow_measurable (u : ℝ) : Measurable (pinFlow X u) :=
  Measurable.of_eval fun i => by unfold pinFlow; fun_prop

lemma flowProfile_pin (u t : ℝ) (ω : Ω) :
    flowProfile X u t ω = pinFlow X u (straightFlow X u t ω) := rfl

/-- Evolving a pinned flow profile on good clocks. -/
lemma evolve_pin {ω : Ω} (hn : good (X.N ω)) (u t : ℝ) (h : Profile ℝ) :
    repin (evolveAt X u t (pinFlow X u h) ω) =
      pinFlow X u (flow realStep (X.N ω) (marks (X.B ω)) 0 h (X.physical t)) := by
  have hd : X.d ≠ 0 := (d_pos X).ne'
  have hQ : (fun i : ℤ => (pinFlow X u h i + u * i) / X.d) = fun x => h x + -(h 0) := by
    funext i; unfold pinFlow; field_simp; ring
  have hc : flow realStep (X.N ω) (marks (X.B ω)) 0 (fun x => h x + -(h 0)) (X.physical t) =
      fun y => flow realStep (X.N ω) (marks (X.B ω)) 0 h (X.physical t) y + -(h 0) :=
    flow_add_const hn h _ _
  funext y
  simp only [repin, evolveAt, Diagram.evolve]
  rw [hQ, hc]
  simp only [pinFlow]
  field_simp
  ring

/-- The age-(s+t) profile through the cut at phys s. -/
lemma slopeProfile_cut {ω : Ω} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (u : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    slopeProfile X u (s+t) ω = pinFlow X u
      (flow realStep (resumeAt (X.physical s) (recordOf X.N (marks ∘ X.B) ω)).1
        (resumeAt (X.physical s) (recordOf X.N (marks ∘ X.B) ω)).2 0
        (cutPairOf X u 0 (X.physical s)
          (atCut (X.physical s) (recordOf X.N (marks ∘ X.B) ω))).1 (X.physical t)) := by
  have hrec : recordOf X.N (marks ∘ X.B) ω = (X.N ω, marks (X.B ω)) := rfl
  rw [slopeProfile_eq X hn hd, flowProfile_pin, hrec, cutPairOf_atCut]
  congr 1
  unfold straightFlow
  rw [X.physical_add hs ht,
    flow_comp reads_real hn _ _ (zero_le : (0:Time) ≤ X.physical s)
      (le_self_add : X.physical s ≤ X.physical s + X.physical t)]
  exact funext (flow_resume hn _ _ _ _)

/-- `lintegral_restart` for Bochner integrals. -/
lemma integral_restart (Φ : Counts × Marks → Pair) (hΦ : Measurable Φ) (τ : Time)
    {F : Pair × (Counts × Marks) → ℝ} (hF : Measurable F) :
    ∫ ω, F (Φ (atCut τ (recordOf X.N (marks ∘ X.B) ω)),
        resumeAt τ (recordOf X.N (marks ∘ X.B) ω)) ∂X.law =
      ∫ z, F (Φ (atCut τ (recordOf X.N (marks ∘ X.B) z.1)), recordOf X.N (marks ∘ X.B) z.2)
        ∂(X.law.prod X.law) := by
  haveI := X.prob
  have hR := record_measurable X
  obtain ⟨hI, hD⟩ := cut_inputs (cell_inputs X.clocks) τ
  have hA : Measurable (Φ ∘ atCut τ ∘ recordOf X.N (marks ∘ X.B)) :=
    hΦ.comp ((atCut_meas τ).comp hR)
  have hB : Measurable (resumeAt τ ∘ recordOf X.N (marks ∘ X.B)) := (resume_meas τ).comp hR
  have hI' : IndepFun (Φ ∘ atCut τ ∘ recordOf X.N (marks ∘ X.B))
      (resumeAt τ ∘ recordOf X.N (marks ∘ X.B)) X.law := hI.comp hΦ measurable_id
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).mp hI'
  rw [hD.map_eq] at hmap
  have l1 := integral_map (hA.prodMk hB).aemeasurable hF.aestronglyMeasurable (μ := X.law)
  have e : (X.law.map (Φ ∘ atCut τ ∘ recordOf X.N (marks ∘ X.B))).prod
      (X.law.map (recordOf X.N (marks ∘ X.B))) =
      (X.law.prod X.law).map
        (Prod.map (Φ ∘ atCut τ ∘ recordOf X.N (marks ∘ X.B)) (recordOf X.N (marks ∘ X.B))) := by
    rw [Measure.map_prod_map _ _ hA hR]
  rw [hmap, e, integral_map (hA.prodMap hR).aemeasurable hF.aestronglyMeasurable] at l1
  exact l1.symm

/-- Evolving the age-s profile on fresh clocks gives the law of the age-(s+t) profile. -/
theorem restart_law (u : ℝ) {G : Profile ℝ → ℝ} (hG : Measurable G) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ z, G (repin (evolveAt X u t (slopeProfile X u s z.1) z.2)) ∂(X.law.prod X.law) =
      ∫ ω, G (slopeProfile X u (s+t) ω) ∂X.law := by
  haveI := X.prob
  set a := X.physical s
  set r := X.physical t
  set F : Pair × (Counts × Marks) → ℝ :=
    fun z => G (pinFlow X u (flow realStep z.2.1 z.2.2 0 z.1.1 r)) with hF_def
  have hF : Measurable F :=
    hG.comp ((pinFlow_measurable X u).comp (Measurable.of_eval fun x =>
      (flowAt_measurable 0 r x).comp (measurable_snd.prodMk measurable_fst.fst)))
  have hg := search_event X.clocks.1
  have hL : ∫ ω, G (slopeProfile X u (s+t) ω) ∂X.law =
      ∫ ω, F (cutPairOf X u 0 a (atCut a (recordOf X.N (marks ∘ X.B) ω)),
        resumeAt a (recordOf X.N (marks ∘ X.B) ω)) ∂X.law := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with ω hω
    rw [slopeProfile_cut X hω.1 hω.2 u hs ht]
  rw [hL, integral_restart X _ (cutPairOf_measurable X u 0 a) a hF]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hg,
    Measure.quasiMeasurePreserving_snd.ae hg] with z h1 h2
  have hrec : recordOf X.N (marks ∘ X.B) z.1 = (X.N z.1, marks (X.B z.1)) := rfl
  simp only [hF_def]
  rw [slopeProfile_eq X h1.1 h1.2, flowProfile_pin, evolve_pin X h2.1, hrec, cutPairOf_atCut]
  rfl

end TetrominoDeposition.Speed
