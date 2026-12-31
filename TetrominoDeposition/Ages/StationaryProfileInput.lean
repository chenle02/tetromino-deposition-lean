/-
Le Chen. Shift the pinned profile and the full fresh input together. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Stationary
public import TetrominoDeposition.Ages.StationaryEvolve
public import TetrominoDeposition.Cell.SpatialLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)}

lemma stationary_inputs (hv : X.Invariant ν) (i : ℤ) :
    IdentDistrib
      (Prod.map (fun P => repin (shift i P))
        (fun ω => (shift i (X.N ω),shiftMarks i (marks (X.B ω)))))
      (Prod.map id (fun ω => (X.N ω,marks (X.B ω))))
      (ν.prod X.law) (ν.prod X.law) := by
  have hp := (hv.1 i).2.2
  have hi := catalogue_input_shift (cell_inputs X.clocks) i
  simp only [Function.comp_apply] at hi
  have hid : AEMeasurable (id : Profile ℝ → Profile ℝ) ν := measurable_id.aemeasurable
  refine ⟨hp.aemeasurable.prodMap hi.aemeasurable_fst,hid.prodMap hi.aemeasurable_snd,?_⟩
  rw [← Measure.map_prod_map_of_aemeasurable _ _ hp.aemeasurable hi.aemeasurable_fst,
    ← Measure.map_prod_map_of_aemeasurable _ _ hid hi.aemeasurable_snd,
    hp.map_eq,hi.map_eq,Measure.map_id]

def profileFlow (X : Diagram Ω) (t : ℝ) (y : ℤ) (z : Profile ℝ × Counts × Marks) : ℝ :=
  X.d * flow realStep z.2.1 z.2.2 0 (fun j => z.1 j / X.d) (X.physical t) y - X.drift*t

lemma profileFlow_measurable (X : Diagram Ω) (t : ℝ) (y : ℤ) :
    Measurable (X.profileFlow t y) := by
  obtain ⟨R,hR,he⟩ := real_flow_causal 0 (X.physical t) y
  have hp : Measurable (fun P : Profile ℝ => fun i => P i / X.d) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).div_const _
  change Measurable (fun z => X.profileFlow t y z)
  simp_rw [profileFlow,he]
  exact (measurable_const.mul (hR.comp (((measurable_stopped _).comp measurable_snd).prodMk
    (hp.comp measurable_fst)))).sub measurable_const

/-- Observe the two gradients on exactly the same clocks. -/
def profileBond (X : Diagram Ω) (t : ℝ) (z : Profile ℝ × Counts × Marks) : ℝ :=
  X.profileFlow t 1 z - X.profileFlow t 0 z -
    (X.profileFlow t 1 (0,z.2) - X.profileFlow t 0 (0,z.2))

lemma profileBond_measurable (X : Diagram Ω) (t : ℝ) : Measurable (X.profileBond t) := by
  have hm := (X.profileFlow_measurable t 1).sub (X.profileFlow_measurable t 0)
  exact hm.sub (hm.comp (measurable_const.prodMk measurable_snd))

end TetrominoDeposition.Ages.Diagram
