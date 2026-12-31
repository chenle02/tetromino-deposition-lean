module

public import TetrominoDeposition.Cell.BinExtension

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

variable {ι : Type} {D : Set ClockField}

variable (g : Bins ι)

lemma Bins.meas : Measurable g.counts :=
  Measurable.of_eval fun i => binCount_meas (g.tag i) (g.lo i) (g.hi i)

def Bins.atom (D : Set ClockField) (n : ι → ℕ) :=
  {x | x ∈ D ∧ g.counts x = n}

lemma Bins.atom_meas [Fintype ι] (hm : MeasurableSet D) (n : ι → ℕ) :
    MeasurableSet (g.atom D n) :=
  hm.inter (g.meas (measurableSet_singleton n))

/-- Other bins at the same tag are disjoint, even if they share a boundary. -/
lemma Bins.insert_count [DecidableEq ι] {x : ClockField}
    (hx : ∀ p, x p 0 = 0 ∧ Monotone (x p)) (i : ι) {u : Time}
    (hu : u ∈ Ioc (g.lo i) (g.hi i)) (j : ι) :
    g.counts (insertAt (g.tag i) u x) j = g.counts x j + if i = j then 1 else 0 := by
  have hle := (hx (g.tag j)).2 (g.le j)
  by_cases e : i = j
  · subst j
    simp only [counts,insertAt,hu.1.not_ge,hu.2,true_and,ite_true,ite_false]
    omega
  by_cases ht : g.tag i = g.tag j
  · have hn : u ∉ Ioc (g.lo j) (g.hi j) :=
      Set.disjoint_left.mp (g.apart i j e ht) hu
    have iff : u ≤ g.hi j ↔ u ≤ g.lo j :=
      ⟨fun h => le_of_not_gt fun h' => hn ⟨h',h⟩,fun h => h.trans (g.le j)⟩
    simp [counts,insertAt,ht,iff,e]
    omega
  · simp [counts,insertAt,ht,e]

def bump [DecidableEq ι] (n : ι → ℕ) (i : ι) : ι → ℕ :=
  fun j => n j + if i = j then 1 else 0

lemma Bins.insert_eq [DecidableEq ι] {x : ClockField}
    (hx : ∀ p, x p 0 = 0 ∧ Monotone (x p)) (i : ι) {u : Time}
    (hu : u ∈ Ioc (g.lo i) (g.hi i)) (n : ι → ℕ) :
    g.counts (insertAt (g.tag i) u x) = bump n i ↔ g.counts x = n := by
  simp only [funext_iff, g.insert_count hx i hu, bump, Nat.add_right_cancel_iff]

end TetrominoDeposition.Cell
