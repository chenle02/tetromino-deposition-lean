module

public import TetrominoDeposition.Cell.StreamSchedules

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

def siteBits (b : Bits) (i : ℤ) (k : ℕ) := b (i,k)

lemma siteBits_meas : Measurable siteBits :=
  Measurable.of_eval fun i => Measurable.of_eval fun k => measurable_pi_apply (i,k)

lemma site_inputs (h : MarkedClocks α P N B) :
    iIndepFun (fun i ω => (N ω i, siteBits (B ω) i)) P := by
  have hi : iIndepFun (fun i ω => siteBits (B ω) i) P := by
    refine regroup h.2.1 h.2.2.2.1 (K := fun _ : ℤ => ℕ) Prod.mk ?_
    rintro ⟨i,k⟩ ⟨j,l⟩ (he : (i,k) = (j,l))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  exact join_rows h.1.1 (siteBits_meas.comp h.2.1) h.1.2.2.1 hi
    (h.2.2.1.comp measurable_id siteBits_meas)

/-- Read the two marked paths at a site from only that site's data. -/
def readSite (x : (Time → ℕ) × (ℕ → Bool)) (e : Bool) (t : Time) :=
  tally e x.2 (x.1 t)

lemma readSite_meas : Measurable readSite := by
  refine Measurable.of_eval fun e => Measurable.of_eval fun t => ?_
  have m : Measurable (fun x : (Time → ℕ) × (ℕ → Bool) => (x.1 t,x.2)) :=
    (measurable_fst.eval).prodMk measurable_snd
  exact (tally_measurable e).comp m

lemma site_rows (h : MarkedClocks α P N B) :
    iIndepFun (fun i ω e => channel N B i e ω) P :=
  (site_inputs h).comp (fun _ => readSite) (fun _ => readSite_meas)

lemma channels_independent (h : MarkedClocks α P N B) :
    iIndepFun (fun p : ℤ × Bool => channel N B p.1 p.2) P :=
  independent_array (channel_meas h) (site_rows h)
    (fun i => indep_bool (channel_meas h i) (channel_indep h i))

end TetrominoDeposition.Cell
