/-
Le Chen. The unrestricted covariances of the doubling argument. Book, Chapter 16 (in the proof
of L:tt-double).
-/
module

public import TetrominoDeposition.Endgame.RestrictedSupplyTarget
public import TetrominoDeposition.Endgame.SeparatedSupplyClosure
public import TetrominoDeposition.Endgame.TripleRestrictionClosure
public import TetrominoDeposition.Endgame.TripleFarClosure

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical Cell

universe u

theorem restrictedSupply : RestrictedSupply.{u} := by
  intro α hα v B hv hB hT g hg Ω _ P _ N M hM d ν _ hw
  intro D S F K ε hε r U V
  obtain ⟨-, ⟨A, hA, hS⟩, -⟩ := localSupply.{u} α hα v B hv hB hT Ω P N M hM
  have hs : Doubling.Scale D.B := ⟨A, hA, hS.mono fun _ h => ⟨h.1, h.2.2.2⟩⟩
  have hn : ∀ᶠ n : ℕ in Filter.atTop, D.B n ≤ (n : ℝ) := hS.mono fun _ h => h.2.1
  obtain ⟨hk, hr⟩ := (sampleSupply.{u} α hα v B hv hB hT).2 g hg Ω P N M hM d ν hw
  obtain ⟨hG, hE, hQ, -⟩ := hr ε hε
  obtain ⟨hκ, hages, hc, hf⟩ := separatedSupply.{u} α hα v B hv hB hT g hg Ω P N M hM d ν hw
  obtain ⟨hm, hC, hI⟩ := hf ε hε
  have (n : ℕ) : IsProbabilityMeasure (S n) :=
    (Measure.isProbabilityMeasure_map_iff (hk n).2.2.2.1).mpr inferInstance
  have (n : ℕ) : IsProbabilityMeasure (F n) :=
    (Measure.isProbabilityMeasure_map_iff (hk n).2.2.2.2.1).mpr inferInstance
  have (n : ℕ) : IsProbabilityMeasure (Triple.farSample g P D ν n (r n)) :=
    (Measure.isProbabilityMeasure_map_iff (hm n)).mpr inferInstance
  have e : Triple.ageCov (Triple.ageLaw S) = K := funext fun m => funext fun r => hc m r
  obtain ⟨-, h1, h2⟩ := tripleRestriction D.B ε hε hs hn S F hG hE hQ
  have h3 := tripleFar D.B ε d hε hs hn ν S F (Triple.ageLaw S)
    (fun n => Triple.farSample g P D ν n (r n)) hw
    (Filter.Eventually.of_forall fun n => (hk n).2.2.2.2.2.1.1) hages hG hE hC hI
  rw [e] at h3
  exact ⟨h1, h2, h3⟩

end TetrominoDeposition.Endgame
