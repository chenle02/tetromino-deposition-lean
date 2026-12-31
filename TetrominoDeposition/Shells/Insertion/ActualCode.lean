/-
Le Chen. S6 insertion. The merged local law avoids each deterministic time. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.DrawLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {I : Type} {μ : Measure AxisZ} {read : Reader} {k : Request → Rule}
  {r : I → Request} {o : I → Origin} {J : Finset I}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → AxisZ}

structure Original (P : Measure Ω) (f : Ω → AxisZ) (μ : Measure AxisZ) : Prop where
  pres : MeasurePreserving f P μ
  regular : ∀ᵐ w ∂P, RegularAxis (f w)
  quiet : ∀ t, ∀ᵐ w ∂P, ∀ z, ¬ Launch (f w) t z

def Avoids (o : Origin) (t : ℝ) (x : Code) := ∀ z, ¬ Added o x t z

lemma avoids_meas (o : Origin) (t : ℝ) : MeasurableSet {x | Avoids o t x} :=
  Graphical.test_forall fun _ => (holds_meas _ _).compl

lemma Plan.avoids (p : Plan μ read k r) (h : Original P f μ) (i : I)
    (o : Origin) (t : ℝ) : ∀ᵐ x ∂localLaw μ read (r i).band, Avoids o t x := by
  have hg := (p.read_at i o).comp h.pres
  rw [← hg.map_eq]
  refine (ae_map_iff hg.measurable.aemeasurable (avoids_meas o t)).mpr ?_
  filter_upwards [h.regular,h.quiet t] with w hw hq z hz
  exact hq z ((Split.added_read p.extract (p.adm i).1 hw o t z).mp hz).2

lemma Plan.actual_join [Fintype I] [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (p : Plan μ read k r) (h : Original P f μ) (i : I) (o : I → Origin) :
    MeasurePreserving (fun w : Ω × Seeds I => joined (r i).band (k (r i))
      (read (r i).band (o i) (f w.1),w.2 i)) (P.prod (uniforms I))
      (ProbabilityTheory.cond (localLaw μ read (r i).band) (r i).event) := by
  have he := ((p.read_at i (o i)).comp h.pres).prod
    (measurePreserving_eval (fun _ : I => (volume : Measure unitInterval)) i)
  have hg : MeasurePreserving (joined (r i).band (k (r i)))
      ((localLaw μ read (r i).band).prod volume)
      (ProbabilityTheory.cond (localLaw μ read (r i).band) (r i).event) :=
    ⟨(p.rule i).joined_meas,(p.rule i).result⟩
  exact hg.comp he

lemma Plan.actual_avoids [Fintype I] [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (p : Plan μ read k r) (h : Original P f μ) (i : I) (o : I → Origin) (t : ℝ) :
    ∀ᵐ w ∂P.prod (uniforms I), Avoids (o i) t (draw read k r o (f w.1) w.2 i) := by
  have ha : ∀ᵐ x ∂ProbabilityTheory.cond (localLaw μ read (r i).band) (r i).event,
      Avoids (o i) t x := cond_absolutelyContinuous.ae_le (p.avoids h i (o i) t)
  have : IsProbabilityMeasure (uniforms I) := by unfold uniforms; infer_instance
  filter_upwards [(p.actual_join h i o).quasiMeasurePreserving.ae ha,
    Measure.quasiMeasurePreserving_fst.ae h.regular] with w hw hx z hz
  have hp := ((p.extract _ (p.adm i).1).2 (o i) _ hx).1
  exact hw z ((fuse_merged hp ((p.rule i).fresh _ (w.2 i))).2.2 _ _ |>.mpr (.inr hz))

end TetrominoDeposition.Shells.Insertion
