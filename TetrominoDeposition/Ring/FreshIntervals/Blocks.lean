/-
Le Chen. Disjoint rank blocks at fixed count cuts. Book L:rc-late, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FreshIntervals.Target
public import TetrominoDeposition.Cell.Regroup
public import TetrominoDeposition.Ring.Strip

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring.Intervals

open Graphical Lift Returns

attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def assemble {L n : ℕ} (y : Fin n → Sources L) : List (Letter L) :=
  List.ofFn fun i => ((y i).1,Cell.cell (y i).2)

def readBlock {L : ℕ} (j m : ℕ) (z : ℕ → Sources L) :=
  assemble (fun i : Fin m => z (j+i.val))

private lemma assemble_meas (L n : ℕ) [NeZero L] : Measurable (assemble (L:=L) (n:=n)) :=
  measurable_of_countable _

lemma readBlock_meas (L j m : ℕ) [NeZero L] : Measurable (readBlock (L:=L) j m) := by
  have h : Measurable (fun z : ℕ → Sources L => fun i : Fin m => z (j+i.val)) :=
    Measurable.of_eval fun i => measurable_pi_apply (j+i.val)
  exact (assemble_meas L m).comp h

lemma block_law {L : ℕ} [NeZero L] {ν : Measure (Sources L)} {Z : Ω → ℕ → Sources L}
    (hz : IID P ν Z) (j m : ℕ) :
    IdentDistrib (readBlock j m ∘ Z) (readBlock 0 m ∘ Z) P P :=
  (((hz.later j).prefix_law m).identDistrib ((hz.later 0).prefix_law m)).comp
    (assemble_meas L m)

lemma block_slice (L : ℕ) [NeZero L] (n : Counts) (b : Cell.Bits) (s t : Time) :
    readBlock (total (sites L n) s) (total (sites L n) t - total (sites L n) s)
      (colourRanks L n b) = sliceWord L n b s t := by
  apply List.ext_getElem <;> simp [sliceWord,word,readBlock,assemble,letter]

variable {k : ℕ}

/-- Number of ranks between two successive values of the total count. -/
def sizeAt (i : Fin k) (d : Fin (k+1) → ℕ) := d i.succ - d i.castSucc

private lemma rank_injective {d : Fin (k+1) → ℕ} (hd : Monotone d) :
    Injective (fun p : Σ i : Fin k, Fin (sizeAt i d) => d p.1.castSucc + p.2.val) := by
  have sep (i j : Fin k) (hij : i < j) (a : Fin (sizeAt i d)) :
      d i.castSucc + a.val < d j.castSucc := by
    have h := hd (Fin.succ_le_castSucc_iff.mpr hij)
    have ha := a.isLt
    unfold sizeAt at ha
    omega
  rintro ⟨i,a⟩ ⟨j,b⟩ (h : d i.castSucc + a.val = d j.castSucc + b.val)
  rcases lt_trichotomy i j with h'|rfl|h'
  · have := sep i j h' a
    omega
  · have : a = b := Fin.ext (Nat.add_left_cancel h)
    cases this
    rfl
  · have := sep j i h' b
    omega

/-- Regroup the independent marks by the actual ranks between cuts.
An empty interval contributes no rank. -/
lemma fixed_blocks [IsProbabilityMeasure P] {L : ℕ} [NeZero L] {ν : Measure (Sources L)}
    {Z : Ω → ℕ → Sources L} (hz : IID P ν Z) {d : Fin (k+1) → ℕ} (hd : Monotone d) :
    iIndepFun (fun i : Fin k => readBlock (d i.castSucc) (sizeAt i d) ∘ Z) P := by
  have h := Cell.regroup hz.1 hz.2.1 (K := fun i => Fin (sizeAt i d))
    (fun i j => d i.castSucc + j.val) (rank_injective hd)
  exact h.comp (fun i => assemble (L:=L) (n:=sizeAt i d)) (fun i => assemble_meas L _)

end TetrominoDeposition.Ring.Intervals
