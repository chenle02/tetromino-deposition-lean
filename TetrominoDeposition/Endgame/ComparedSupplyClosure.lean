/-
Le Chen. The comparison of the moments in the doubling argument. Book, Chapter 16 (in the
proof of L:tt-double).
-/
module

public import TetrominoDeposition.Endgame.ComparedSupplyTarget
public import TetrominoDeposition.Endgame.SampleSupplyClosure
public import TetrominoDeposition.Endgame.FirstSupplyClosure
public import TetrominoDeposition.Endgame.TripleAssemblyClosure

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical Cell

universe u

theorem comparedSupply : ComparedSupply.{u} := by
  intro α hα v B hv hB hT g hg Ω _ P _ N M hM σ _ hσ d ν _ hd hw
  intro D w d₀ ε e hε h0 hw₀ he hc r X X'
  obtain ⟨-, ⟨A, hA, hS⟩, -⟩ := localSupply.{u} α hα v B hv hB hT Ω P N M hM
  obtain ⟨hn, hr⟩ := (sampleSupply.{u} α hα v B hv hB hT).2 g hg Ω P N M hM d ν hw
  obtain ⟨hG, hE, -, hL⟩ := hr ε hε
  obtain ⟨rows, hρ, h1, h2⟩ := firstSupply.{u} α hα v B hv hB hT Ω P N M hM
  obtain ⟨hp, -, hf⟩ := h1 σ hσ
  obtain ⟨ho, hf'⟩ := h2 d ν hw
  have (n : ℕ) : IsProbabilityMeasure (P.map (rows n)) := (hρ n).2.1
  have (n : ℕ) : IsProbabilityMeasure ((P.prod ν).map (Triple.pinnedHeight D n)) := (ho n).1
  have (n : ℕ) : IsProbabilityMeasure (P.map (Triple.firstRow g D n)) :=
    (Measure.isProbabilityMeasure_map_iff (hn n).1.aemeasurable).mpr inferInstance
  have (n : ℕ) : IsProbabilityMeasure (Triple.middleSample g P D ν n) :=
    (Measure.isProbabilityMeasure_map_iff (hn n).2.2.2.1).mpr inferInstance
  have (n : ℕ) : IsProbabilityMeasure (Triple.freshSample g P D ν n) :=
    (Measure.isProbabilityMeasure_map_iff (hn n).2.2.2.2.1).mpr inferInstance
  have hd₀ := hε.trans h0
  have he₀ : 0 < e := by linarith
  exact tripleAssembly D.B w d₀ ε e d ⟨A, hA, hS.mono fun _ h => ⟨h.1, h.2.2.2⟩⟩ hε h0 hw₀ he hd
    σ ν _ (fun n => P.map (rows n)) _ _ _ hw hp hc (hf d₀ e hd₀ he₀) (hf' d₀ e hd₀ he₀)
    (Filter.Eventually.of_forall fun n => ⟨(hn n).2.2.2.2.2.1, (hn n).2.2.2.2.2.2 _⟩) hG hE hL

end TetrominoDeposition.Endgame
