/-
T:sh-order, P:sh-chord, K3. The joint split field at one deterministic time.
-/
module

public import TetrominoDeposition.Sh.Mirror.Target
public import TetrominoDeposition.Sh.Mirror.Atoms
public import TetrominoDeposition.Sh.Mirror.Geometry
public import TetrominoDeposition.Cell.RestartInputs

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Mirror

open Graphical Cell Landing

abbrev Label := ℤ × Mark
abbrev Snapshot := Label → ℕ

def view (j : Label → Label) (t : Time) (r : Catalogue) : Snapshot :=
  fun p => count r.1 r.2 (j p).1 (j p).2 t

lemma view_meas (j : Label → Label) (t : Time) : Measurable (view j t) :=
  Measurable.of_eval fun _ => count_meas _ _ _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]

lemma bin_law (h : Inputs μ P N B) (a : ℤ) (g : Mark) (t : Time) :
    P.map (fun ω => count (N ω) (B ω) a g t) = poissonMeasure (rate μ t g) := by
  have m : Measurable (fun ω j => count (N ω) (B ω) a j t) :=
    Measurable.of_eval fun _ => (count_meas _ _ _).comp (record_meas h)
  change P.map (eval g ∘ (fun ω j => count (N ω) (B ω) a j t)) = _
  rw [← Measure.map_map (measurable_pi_apply _) m, row_law h, Measure.pi_map_eval]
  simp

lemma bins_independent (h : Inputs μ P N B) (a : ℤ) (t : Time) :
    iIndepFun (fun g ω => count (N ω) (B ω) a g t) P := by
  refine (iIndepFun_iff_map_fun_eq_pi_map fun g =>
    ((count_meas a g t).comp (record_meas h)).aemeasurable).mpr ?_
  exact (row_law h a t).trans (congrArg Measure.pi (funext fun g => (bin_law h a g t).symm))

omit [IsProbabilityMeasure μ] in
/-- Distinct anchors use disjoint tape coordinates. The row groups and
their pairing with counts follow Cell.site_inputs, here with Mark in place of Bool. -/
lemma rows_independent (h : Inputs μ P N B) (t : Time) :
    iIndepFun (fun a ω g => count (N ω) (B ω) a g t) P := by
  let T (b : Marks) (a : ℤ) (k : ℕ) := b (a,k)
  have m : Measurable T := Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_id.eval
  have i : iIndepFun (fun a ω => T (B ω) a) P := by
    refine regroup h.2.1 h.2.2.2.1 (K := fun _ : ℤ => ℕ) Prod.mk ?_
    rintro ⟨a,k⟩ ⟨b,l⟩ (he : (a,k) = (b,l))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  have joint := join_rows h.1.1 (m.comp h.2.1) h.1.2.2.1 i (h.2.2.1.comp measurable_id m)
  let R (x : (Time → ℕ) × (ℕ → Mark)) := tallyAt x.2 (x.1 t)
  have mr : Measurable R := random_meas.comp
    (show Measurable (fun x : (Time → ℕ) × (ℕ → Mark) => (x.1 t,x.2)) from
      measurable_fst.eval.prodMk measurable_snd)
  simp only [count_eq]
  exact joint.comp (fun _ => R) (fun _ => mr)

lemma labels_independent (h : Inputs μ P N B) (t : Time) :
    iIndepFun (fun p : Label => fun ω => count (N ω) (B ω) p.1 p.2 t) P :=
  independent_array (X := fun a g ω => count (N ω) (B ω) a g t)
    (fun _ _ => (count_meas _ _ _).comp (record_meas h)) (rows_independent h t)
    (fun a => bins_independent h a t)

variable {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
  {M : S → Counts} {D : S → Marks}

lemma snapshot_law (h : Inputs μ P N B) (h' : Inputs (μ.map mark) Q M D) (t : Time) :
    IdentDistrib (view id t ∘ recordOf N B) (view flipTag t ∘ recordOf M D) P Q := by
  have : IsProbabilityMeasure (μ.map mark) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable mark).aemeasurable).mpr
      inferInstance
  refine independent_family (labels_independent h t)
    ((labels_independent h' t).precomp flip_twice.injective)
    (fun p => (count_meas _ _ _).comp (record_meas h))
    (fun p => (count_meas _ _ _).comp (record_meas h')) ?_
  intro p
  have he : rate (μ.map mark) t (mark p.2) = rate μ t p.2 := by
    apply NNReal.eq
    rw [rate_val, rate_val, mass]
  exact (bin_law h p.1 p.2 t).trans
    ((congrArg poissonMeasure he.symm).trans (bin_law h' (flipTag p).1 (mark p.2) t).symm)

end TetrominoDeposition.Sh.Mirror
