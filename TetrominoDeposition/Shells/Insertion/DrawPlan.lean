/-
Le Chen. S6 insertion. The same rules serve all translates and overlaps. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.DrawUpdate
public import TetrominoDeposition.Shells.Insertion.CoupleProof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {I : Type} {μ : Measure AxisZ} {read : Reader} {k : Request → Rule}
  {r : I → Request} {o : I → Origin} {J : Finset I}

structure Plan (μ : Measure AxisZ) (read : Reader) (k : Request → Rule)
    (r : I → Request) : Prop where
  extract : Extraction read
  adm : ∀ i, Admissible μ read (r i)
  shift : ∀ i o, μ.map (read (r i).band o) = localLaw μ read (r i).band
  valid : ∀ i, ∀ᵐ x ∂localLaw μ read (r i).band, Proper (r i).band x
  rule : ∀ i, Realizes (localLaw μ read (r i).band) (r i) (k (r i))

namespace Plan

variable (p : Plan μ read k r)
include p

lemma read_at (i : I) (o : Origin) :
    MeasurePreserving (read (r i).band o) μ (localLaw μ read (r i).band) :=
  ⟨extract_meas p.extract (p.adm i).1 o,p.shift i o⟩

lemma draw_meas : Measurable (fun w : (I → Origin) × AxisZ × Seeds I =>
    draw read k r w.1 w.2.1 w.2.2) := by
  refine Measurable.of_eval fun i => ?_
  have ho : Measurable (fun w : (I → Origin) × AxisZ × Seeds I => w.1 i) :=
    measurable_fst.eval
  have hu : Measurable (fun w : (I → Origin) × AxisZ × Seeds I => w.2.2 i) :=
    measurable_snd.snd.eval
  have hc := (p.extract _ (p.adm i).1).1.comp (ho.prodMk measurable_snd.fst)
  exact (p.rule i).measurable.comp (hc.prodMk hu)

lemma change_meas (J : Finset I) :
    Measurable (fun w : (I → Origin) × AxisZ × Seeds I => changed read k r w.1 J w.2) :=
  (update_meas J).comp (measurable_fst.prodMk (measurable_snd.fst.prodMk p.draw_meas))

lemma out_meas (o : I → Origin) (J : Finset I) : Measurable (changed read k r o J) :=
  (p.change_meas J).comp measurable_prodMk_left

variable [Fintype I]

lemma draws_law (o : I → Origin) (X : AxisZ) : (uniforms I).map (draw read k r o X) =
    Measure.pi (fun i => (k (r i)).add (read (r i).band (o i) X)) := by
  let x := fun i => read (r i).band (o i) X
  let s := fun i => (k (r i)).sample (x i)
  have hs (i) : Measurable (s i) := (p.rule i).measurable.comp measurable_prodMk_left
  have he (i) : volume.map (s i) = (k (r i)).add (x i) := (p.rule i).law _
  exact (Measure.pi_map_pi (μ := fun _ : I => volume) (f := s)
    (fun i => (hs i).aemeasurable)).trans (congrArg Measure.pi (funext he))

lemma sampling.{u} : Sampling.{u} read k r := by
  refine ⟨p.draw_meas,p.draws_law,fun J => ⟨update_meas J,p.change_meas J⟩,?_⟩
  intro Y _ g hg
  have : IsProbabilityMeasure (uniforms I) := by unfold uniforms; infer_instance
  let A := Y × (I → Origin) × AxisZ
  have hd : Measurable (fun w : A × Seeds I =>
      draw read k r w.1.2.1 w.1.2.2 w.2) :=
    p.draw_meas.comp (measurable_fst.snd.fst.prodMk
      (measurable_fst.snd.snd.prodMk measurable_snd))
  have hi := hg.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
    (measurable_fst.snd.snd.prodMk hd)))
  exact hi.lintegral_prod_right' (ν := uniforms I)

end Plan

end TetrominoDeposition.Shells.Insertion
