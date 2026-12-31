module

public import TetrominoDeposition.Cell.Field

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

def onGrid (t : ℕ → Time) (x : ClockField) (z : Tag × ℕ) :=
  increments t (x z.1) z.2

lemma onGrid_meas (t : ℕ → Time) : Measurable (onGrid t) := by
  unfold onGrid increments
  fun_prop

lemma onGrid_indep (h : MarkedClocks α P N B) {t : ℕ → Time} (ht : Monotone t) :
    iIndepFun (fun z ω => onGrid t (clocksOf N B ω) z) P := by
  let Z (p : Tag) (k : ℕ) (ω : Ω) := onGrid t (clocksOf N B ω) (p,k)
  have im : Measurable (increments t) := by unfold increments; fun_prop
  exact independent_array (X := Z)
    (fun _ _ => ((onGrid_meas t).comp (clocks_meas h)).eval)
    ((channels_independent h).comp (fun _ => increments t) (fun _ => im))
    (fun p => (stream_steps h p.1 p.2).nat ht)

/-- A bin of length zero carries no information. Leaving it out makes
the assigned indices disjoint even when several regions are empty. -/
def bins (t : ℕ → Time) (A : Tag → Set Time) : Set (Tag × ℕ) :=
  {z | t z.2 < t (z.2+1) ∧ Ioc (t z.2) (t (z.2+1)) ⊆ A z.1}

lemma bin_groups_indep {ι : Type} (h : MarkedClocks α P N B)
    {t : ℕ → Time} (ht : Monotone t) {A : ι → Tag → Set Time}
    (hd : ∀ p, Pairwise fun i j => Disjoint (A i p) (A j p)) :
    iIndepFun (fun i ω (z : bins t (A i)) => onGrid t (clocksOf N B ω) z.val) P := by
  refine regroup ((onGrid_meas t).comp (clocks_meas h)) (onGrid_indep h ht)
    (K := fun i => bins t (A i)) (fun _ z => z.val) ?_
  rintro ⟨i,⟨a,ha⟩⟩ ⟨j,⟨b,hb⟩⟩ (e : a = b)
  subst b
  have : i = j := by
    by_contra hij
    exact Set.disjoint_left.mp (hd a.1 hij)
      (ha.2 (right_mem_Ioc.mpr ha.1)) (hb.2 (right_mem_Ioc.mpr hb.1))
  subst j
  rfl

end TetrominoDeposition.Cell
