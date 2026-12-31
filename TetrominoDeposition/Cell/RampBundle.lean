/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.SlidePrice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {T t s d l : Time} {i j : ℕ} {k : ℤ} {b : Bool}
  {v B : ℝ → ℝ} {F G U V : Ω → ℝ} {E : Set Ω}
  {a w h X e c D q r g m z x y p ε δ Z A C L R S W π Y : ℝ}

structure RampBundle (α : unitInterval) (P : Measure Ω) (N : Ω → Counts)
    (M : Ω → Bits) (T : Time) (w D A R : ℝ) (b : Bool) (m z q r : ℝ)
    (Y W : Time → ℝ) : Prop where
  clocks : MarkedClocks α P N M
  cost : 1 ≤ D
  absorbs : D ≤ A
  base_le : A ≤ R
  scales : RampScales T R Y
  selected : Selection P (recordScore T w ∘ fun ω => (N ω,marks (M ω))) b m z q r (Y T)
  piece : pieceLaw α P N M T w D A R (r^(-q)) Y
  shift : slideLaw P N M T w D A R (r^(-q)) Y W

variable {Y₀ W₀ : Time → ℝ}

lemma RampBundle.changed (h : RampBundle α P N M T w D A R b m z q r Y₀ W₀) :
    let U := fun ω => (N ω,marks (M ω))
    let F := recordScore T w ∘ U
    let Φ := rampTail b m z q
    ∀ s : Time, (T:ℝ)/R ≤ (s:ℝ) → ∀ i j : ℕ, i < j → (j:Time)*s = T →
      let t := (i:Time)*s
      ∀ (N' : Ω → Counts) (M' : Ω → Bits), MarkedClocks α P N' M' →
        let U' := fun ω => (N' ω,marks (M' ω))
        let F' := recordScore T w ∘ U'
        (∀ᵐ ω ∂P, clipRecord 0 t (U ω) = clipRecord 0 t (U' ω) ∧
          clipRecord (t+s) (T-(t+s)) (U ω) = clipRecord (t+s) (T-(t+s)) (U' ω)) →
        changeRamp P F (Φ ∘ F) F' (Φ ∘ F') (A^2*Y₀ s) R (r^(-q)) (rampCost D) (Y₀ T) := by
  intro U F Φ s hs i j hi hj t N' M' hc' U' F' he
  have ha := h.cost.trans h.absorbs
  have hr := ha.trans h.base_le
  obtain ⟨hy,ht,_⟩ := h.scales.piece s hs (grid_duration hi hj).1
  have hz := ht.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hy.le
    (one_le_pow₀ (n:=2) ha)) (zero_le_one.trans hr))
  exact h.selected.change (record_law h.clocks hc' T w) hr hz h.cost
    (raised_cap (F:=F) (U:=F') hr h.selected.price ha h.absorbs hy
      (h.piece s hs i j hi hj N' M' hc' he))

end Chord

end TetrominoDeposition.Cell
