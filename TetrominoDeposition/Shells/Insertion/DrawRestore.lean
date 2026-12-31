/-
Le Chen. S6 insertion. Reinsert the merged coordinates over the common residual. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Insertion.DrawCount
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {I : Type} {μ : Measure AxisZ} {read : Reader} {k : Request → Rule}
  {r : I → Request} {o : I → Origin} {J : Finset I}

def contents (read : Reader) (r : I → Request) (o : I → Origin) (J : Finset I)
    (X : AxisZ) : AxisZ × (↥J → Code) :=
  (residual read r o J X,fun i => read (r i).band (o i) X)

def revised (read : Reader) (k : Request → Rule) (r : I → Request) (o : I → Origin)
    (J : Finset I) (w : AxisZ × Seeds ↥J) : AxisZ × (↥J → Code) :=
  (residual read r o J w.1,fun i => joined (r i).band (k (r i))
    (read (r i).band (o i) w.1,w.2 i))

def project (J : Finset I) (w : AxisZ × Seeds I) : AxisZ × Seeds ↥J :=
  (w.1,fun i => w.2 i)

private lemma select_seeds [Fintype I] (a : I → Prop) [DecidablePred a]
    (m : Fintype (Subtype a)) :
    MeasurePreserving (fun u : Seeds I => fun i : Subtype a => u i) (uniforms I)
      (@uniforms _ m) := by
  rw [Subsingleton.elim m (Subtype.fintype a)]
  unfold uniforms
  have ht := measurePreserving_piEquivPiSubtypeProd
    (fun _ : I => (volume : Measure unitInterval)) a
  convert measurePreserving_fst.comp ht using 1
  funext u i
  simp [MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd]

lemma project_law [Fintype I] (μ : Measure AxisZ) [IsProbabilityMeasure μ] (J : Finset I) :
    MeasurePreserving (project J) (μ.prod (uniforms I)) (μ.prod (uniforms ↥J)) := by
  classical
  have : IsProbabilityMeasure (uniforms I) := by unfold uniforms; infer_instance
  have : IsProbabilityMeasure (uniforms ↥J) := by unfold uniforms; infer_instance
  exact (MeasurePreserving.id μ).prod (select_seeds (· ∈ J) (inferInstance : Fintype ↥J))

lemma Plan.restore_changed [Fintype I] (p : Plan μ read k r) (o : I → Origin) (J : Finset I) :
    changed read k r o J =ᵐ[μ.prod (uniforms I)] restore o J ∘
      (revised read k r o J ∘ project J) := by
  have h (i : I) : ∀ᵐ X ∂μ, Proper (r i).band (read (r i).band (o i) X) :=
    (p.read_at i (o i)).quasiMeasurePreserving.ae (p.valid i)
  have : IsProbabilityMeasure (uniforms I) := by unfold uniforms; infer_instance
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr h)] with w hw
  let c := fun i => read (r i).band (o i) w.1
  let d := draw read k r o w.1 w.2
  let y := fun i => fuse (r i).band (c i) (d i)
  change update o J w.1 d = restore o J (residual read r o J w.1,fun i => y i)
  have he (e : Bool) (z : Tag) (s : Graphical.Time) (i : I) :
      increment (o i) (y i) e z s =
        increment (o i) (c i) e z s + increment (o i) (d i) e z s :=
    inc_joined (hw i) ((p.rule i).fresh _ _) _ _ _ _
  rw [restore_eq o J _ y]
  change update o J w.1 d = update o J (w.1 - update o J 0 c) y
  apply Prod.ext <;> funext z s <;>
    simp only [update,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,he,Finset.sum_add_distrib,
      Prod.fst_zero,Prod.snd_zero,Pi.zero_apply] <;> abel

end TetrominoDeposition.Shells.Insertion
