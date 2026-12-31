/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RampBundle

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

variable {Y₀ W₀ : Time → ℝ}

lemma RampBundle.moved (h : RampBundle α P N M T w D A R b m z q r Y₀ W₀)
    (hl : (T:ℝ)/R ≤ (l:ℝ)) (hs : (s:ℝ) = (l:ℝ)*A^2000)
    (hd : (d:ℝ) = (l:ℝ)*A^800) (hj : 0 < j) (ht : (j:Time)*s = T)
    (hk : |(k:ℝ)| ≤ A^300*(⌈W₀ l⌉₊:ℝ)) :
    let U := fun ω => (N ω,marks (M ω))
    let Φ := rampTail b m z q
    let G := Φ ∘ recordScore T w ∘ U
    let L := fun i : ℕ => Φ ∘ recordScore T w ∘ slideRecord ((i:Time)*s) s k ∘ U
    shiftRamp P G L j A (r^(-q)) (rampCost D) (Y₀ T) (Y₀ d) := by
  intro U Φ G L
  have ha := h.cost.trans h.absorbs
  have hr := ha.trans h.base_le
  obtain ⟨h₁,h₂,h₃⟩ := scale_lengths ha hs hd
  have hs' := (grid_duration hj ht).1
  have hd' := h₂.trans hs'
  have hu := hl.trans h₁
  have hv := hu.trans (show (d:ℝ) ≤ s by exact_mod_cast h₂)
  have hj' := parents_le h.scales.time hr hv ht
  have hy := (h.scales.piece s hv hs').1
  obtain ⟨hw,hw',_⟩ := h.scales.piece d hu hd'
  have he := parent_product h.scales ha hv hu hs' hd' h₃ ht
  refine shift_total h.cost ha h.base_le hj' h.selected.price hy hw he ?_
  intro i hi
  have h₄ : (l:ℝ)*A^2000 ≤ (T:ℝ) := hs.symm.trans_le (by exact_mod_cast hs')
  obtain ⟨hg,hg'⟩ := h.shift ((i:Time)*s) s l d (grid_duration hi ht).2 hl h₄ hd k hk
  have h₅ := first_ramp_change h.selected hg hr h.cost ha hw hw' hg'
  have h₆ := slide_price h.clocks h.piece hv hi ht k
  exact ⟨h₅.1,h₅.2,second_change h.selected hg hr ha h.absorbs hy h₆ h₅.2⟩

end Chord

end TetrominoDeposition.Cell
