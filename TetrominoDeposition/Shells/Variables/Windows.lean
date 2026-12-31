/-
Le Chen. One-slab tests for both copies and all the finite representatives. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Representatives
public import TetrominoDeposition.Shells.Variables.Slab

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (RecordZ Copies)
open Graphical (Counts)

/-- The exponential cost of a signature is 4^(k+1). -/
def precision (n k : ℕ) := (n:ℝ) + 1 + ((k+1:ℕ):ℝ) * Real.log 4

lemma precision_ge (n k : ℕ) : 1 ≤ precision n k :=
  (le_add_of_nonneg_left (Nat.cast_nonneg n)).trans
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))))

abbrev Tests := Band → ℕ → ℕ → Set RecordZ

structure Supplied (Q : Measure RecordZ) (S : Scales) (v : ℝ) (F : Shape) (ε C : ℝ)
    (m : ℕ) (E : Tests) : Prop where
  one : 1 ≤ C
  degree : 1 ≤ m
  meas : ∀ I n k, MeasurableSet (E I n k)
  tail : ∀ I n k,
    Q.real {x | crop I x ∉ E I n k} ≤ C * Real.exp (-precision n k)
  paths : ∀ I n k X, RegularAxis X → Clear I X → readHalf I X ∈ E I n k →
    Slab S v F ε C m I (precision n k) X

lemma supply {Q S v F ε} (h : OneSlab Q S v F ε) :
    ∃ C m E, Supplied Q S v F ε C m E := by
  obtain ⟨C,m,hC,hm,h⟩ := h
  choose E h1 h2 h3 using fun I n k => h I (precision n k) (precision_ge n k)
  exact ⟨C,m,E,hC,hm,h1,h2,h3⟩

def pairLaw (Q : Measure RecordZ) := (Q.prod Q).prod (Q.prod Q)

instance {Q : Measure RecordZ} [IsProbabilityMeasure Q] : IsProbabilityMeasure (pairLaw Q) :=
  inferInstanceAs (IsProbabilityMeasure ((Q.prod Q).prod (Q.prod Q)))

def trials (B : ℝ → ℝ) (D : ℝ) (I : Band) (E : Tests) (n : ℕ) :
    Set (RecordZ × RecordZ) := {z | ∀ k, ∀ s : Signature k, ∀ i,
      side i (act B D I (representative I k s) z) ∈ E I n k}

def ready (B : ℝ → ℝ) (D : ℝ) (I : Band) (E : Tests) (n : ℕ) :=
  orbit B D I (trials B D I E n)

lemma ready_meas {Q S v F ε C m E} (he : Supplied Q S v F ε C m E)
    (D : ℝ) (I : Band) (n : ℕ) : MeasurableSet (ready S.B D I E n) := by
  apply orbit_meas
  unfold trials
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun s =>
    MeasurableSet.iInter fun i => ?_
  exact (he.meas I n k).preimage ((side_meas i).comp (act_meas _ _ _ _))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Cell.Bits}

lemma selected_law (h : MarkedClocks α P N B) (H : ℝ → ℝ) (D : ℝ) (I : Band)
    (L : List ℕ) (i : Bool) :
    let Q := P.map (Cell.stored N B)
    MeasurePreserving (fun z => side i (act H D I L (readBand I z)))
      (pairLaw Q) (Q.map (crop I)) := by
  have := Cell.stored_prob h
  let Q := P.map (Cell.stored N B)
  have hh : MeasurePreserving (crop I) Q (Q.map (crop I)) := ⟨crop_meas _,rfl⟩
  have hl := (hh.comp (side_law Q I.1)).comp ((side_law (Q.prod Q) i).comp
    (Cell.assignment_law h (L.map (cylinder H D))))
  simp only [act_eq]
  cases i <;> exact hl

end TetrominoDeposition.Shells.Variables
