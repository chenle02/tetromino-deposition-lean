/-
Le Chen. Restarting the flow at a cut. After a cut at a, the flow runs as the flow on the
clocks resumed at a. A flow value is a measurable function of the stopped clocks and the
start, so a pair of profiles read at the cut is independent of the resumed clocks, whose law
is the original one. Hence a mean over the clocks of the evolved pair is a mean over the
product of its law with the clock law, the form of `flow_contraction`. (M2).
-/
module

public import TetrominoDeposition.Speed.ScoreFlow
public import TetrominoDeposition.Speed.FlowContraction
public import TetrominoDeposition.Cell.MovedRoute
public import TetrominoDeposition.Cell.RestartInputs
public import TetrominoDeposition.Cell.SplitCopies
public import TetrominoDeposition.Cell.PrefixMarks
public import TetrominoDeposition.Cell.RealReader
public import TetrominoDeposition.Graphical.Uniqueness

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

variable {n : Counts} {b : Marks}

/-- After a cut at a, the flow runs as the flow on the resumed clocks. -/
lemma flow_resume (hn : good n) (b : Marks) (a r : Time) (h : Profile ℝ) (y : ℤ) :
    flow realStep n b a h (a + r) y =
      flow realStep (resumeAt a (n,b)).1 (resumeAt a (n,b)).2 0 h r y := by
  have hR := resume_routes hn a b
  have hg : good (resumeAt a (n,b)).1 := hR.1
  have hp (x : ℤ) : passage (resumeAt a (n,b)).1 (resumeAt a (n,b)).2 0 r x y =
      passage n b a (a + r) x y := by
    have hw : weightsAt (resumeAt a (n,b)).1 (resumeAt a (n,b)).2 0 r x y =
        weightsAt n b (a + 0) (a + r) x y := by
      ext q
      exact exists_congr fun cs => hR.2 ⟨(0, r), zero_le⟩ y cs x q
    rw [add_zero] at hw
    unfold passage
    rw [hw]
  apply le_antisymm
  · obtain ⟨x, q, hq, hf⟩ := winner hn (le_self_add : a ≤ a + r) b h y
    rw [hf]
    exact score_le hg zero_le h ((hp x).trans hq)
  · obtain ⟨x, q, hq, hf⟩ := winner hg (zero_le : (0:Time) ≤ r) (resumeAt a (n,b)).2 h y
    rw [hf]
    exact score_le hn le_self_add h ((hp x).symm.trans hq)

/-- A measurable reader of a flow value from the stopped clocks and the start. -/
def flowRead (s t : Time) (x : ℤ) : (Counts × Marks) × Profile ℝ → ℝ :=
  Classical.choose (real_flow_causal s t x)

lemma flowRead_measurable (s t : Time) (x : ℤ) : Measurable (flowRead s t x) :=
  (Classical.choose_spec (real_flow_causal s t x)).1

lemma flow_read (s t : Time) (x : ℤ) (n : Counts) (b : Marks) (h : Profile ℝ) :
    flow realStep n b s h t x = flowRead s t x (stopped n b t, h) :=
  (Classical.choose_spec (real_flow_causal s t x)).2 n b h

lemma flowAt_measurable (s t : Time) (x : ℤ) :
    Measurable (fun z : (Counts × Marks) × Profile ℝ => flow realStep z.1.1 z.1.2 s z.2 t x) := by
  have e : (fun z : (Counts × Marks) × Profile ℝ => flow realStep z.1.1 z.1.2 s z.2 t x) =
      fun z => flowRead s t x (stopped z.1.1 z.1.2 t, z.2) :=
    funext fun z => flow_read s t x _ _ _
  rw [e]
  exact (flowRead_measurable s t x).comp
    (((measurable_stopped t).comp measurable_fst).prodMk measurable_snd)

/-- The bond difference at time r of two flows from time 0 on a catalogue. -/
def pairBond (r : Time) (i : ℤ) (x : Pair × (Counts × Marks)) : ℝ :=
  bondDiff (flow realStep x.2.1 x.2.2 0 x.1.1 r) (flow realStep x.2.1 x.2.2 0 x.1.2 r) i

lemma pairBond_nonneg (r : Time) (i : ℤ) (x : Pair × (Counts × Marks)) :
    0 ≤ pairBond r i x := abs_nonneg _

lemma pairBond_measurable (r : Time) (i : ℤ) : Measurable (pairBond r i) := by
  have m1 (j : ℤ) : Measurable (fun x : Pair × (Counts × Marks) =>
      flow realStep x.2.1 x.2.2 0 x.1.1 r j) :=
    (flowAt_measurable 0 r j).comp (measurable_snd.prodMk measurable_fst.fst)
  have m2 (j : ℤ) : Measurable (fun x : Pair × (Counts × Marks) =>
      flow realStep x.2.1 x.2.2 0 x.1.2 r j) :=
    (flowAt_measurable 0 r j).comp (measurable_snd.prodMk measurable_fst.snd)
  have hm : Measurable (fun x : Pair × (Counts × Marks) =>
      |(flow realStep x.2.1 x.2.2 0 x.1.1 r (i+1) - flow realStep x.2.1 x.2.2 0 x.1.2 r (i+1)) -
        (flow realStep x.2.1 x.2.2 0 x.1.1 r i - flow realStep x.2.1 x.2.2 0 x.1.2 r i)|) :=
    continuous_abs.measurable.comp (((m1 (i+1)).sub (m2 (i+1))).sub ((m1 i).sub (m2 i)))
  exact hm

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

lemma record_measurable : Measurable (recordOf X.N (marks ∘ X.B)) :=
  record_meas (cell_inputs X.clocks)

lemma evolvedBond_record (r : Time) (i : ℤ) (z : Pair × Ω) :
    evolvedBond X.N X.B r i z = pairBond r i (z.1, recordOf X.N (marks ∘ X.B) z.2) := rfl

/-- A pair read from the clocks stopped at τ, evolved on the clocks resumed at τ:
its mean is the mean over the product of its law with the clock law. -/
lemma lintegral_restart (Φ : Counts × Marks → Pair) (hΦ : Measurable Φ) (τ : Time)
    {F : Pair × (Counts × Marks) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (Φ (atCut τ (recordOf X.N (marks ∘ X.B) ω)),
        resumeAt τ (recordOf X.N (marks ∘ X.B) ω)) ∂X.law =
      ∫⁻ z, F (z.1, recordOf X.N (marks ∘ X.B) z.2)
        ∂((X.law.map (Φ ∘ atCut τ ∘ recordOf X.N (marks ∘ X.B))).prod X.law) := by
  have hR := record_measurable X
  obtain ⟨hI, hD⟩ := cut_inputs (cell_inputs X.clocks) τ
  have hA : Measurable (Φ ∘ atCut τ ∘ recordOf X.N (marks ∘ X.B)) :=
    hΦ.comp ((atCut_meas τ).comp hR)
  have hB : Measurable (resumeAt τ ∘ recordOf X.N (marks ∘ X.B)) := (resume_meas τ).comp hR
  have hI' : IndepFun (Φ ∘ atCut τ ∘ recordOf X.N (marks ∘ X.B))
      (resumeAt τ ∘ recordOf X.N (marks ∘ X.B)) X.law := hI.comp hΦ measurable_id
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).mp hI'
  rw [hD.map_eq] at hmap
  have : IsProbabilityMeasure (X.law.map (Φ ∘ atCut τ ∘ recordOf X.N (marks ∘ X.B))) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  have l1 := lintegral_map hF (hA.prodMk hB) (μ := X.law)
  have e : (X.law.map (Φ ∘ atCut τ ∘ recordOf X.N (marks ∘ X.B))).prod
      (X.law.map (recordOf X.N (marks ∘ X.B))) =
      ((X.law.map (Φ ∘ atCut τ ∘ recordOf X.N (marks ∘ X.B))).prod X.law).map
        (Prod.map id (recordOf X.N (marks ∘ X.B))) := by
    rw [← Measure.map_prod_map _ _ measurable_id hR, Measure.map_id]
  rw [hmap, e, lintegral_map hF (measurable_id.prodMap hR)] at l1
  exact l1.symm

end TetrominoDeposition.Speed
