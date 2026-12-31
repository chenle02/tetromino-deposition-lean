/-
Le Chen. Local dependence of the fresh-clock gradient comparison. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.StationaryEvolve
public import TetrominoDeposition.Ages.Stationary
public import TetrominoDeposition.Ages.SlabCut

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

def freshError (X : Diagram Ω) (t : ℝ) (z : Profile ℝ × Ω) :=
  |X.evolve t z.1 z.2 1 - X.evolve t z.1 z.2 0 - X.gradient 0 t 0 0 z.2|

lemma evolve_local (h : LineInput.{v}) {ω : Ω} (hn : good (X.N ω))
    (hd : exactDepth (X.N ω)) (t : ℝ) (y : ℤ) :
    ∃ J : Finset ℤ, ∀ P Q : Profile ℝ, EqOn P Q (J : Set ℤ) →
      X.evolve t P ω y = X.evolve t Q ω y := by
  have hf : {i | X.slabWeight 0 t i y ω ≠ ⊥}.Finite :=
    starts_finite hn (X.slab 0 t).property
  have hle (P Q : Profile ℝ) (he : EqOn P Q (hf.toFinset : Set ℤ)) :
      X.evolve t P ω y ≤ X.evolve t Q ω y := by
    obtain ⟨i,q,hq,hw⟩ := (evolve_output h hn hd t P y).2
    have hi : i ∈ (hf.toFinset : Set ℤ) := by
      obtain ⟨k,hk,_⟩ := hq
      exact hf.mem_toFinset.mpr (show X.slabWeight 0 t i y ω ≠ ⊥ by
        unfold slabWeight
        rw [hk]
        exact WithBot.coe_ne_bot)
    rw [hw,he hi]
    exact (evolve_output h hn hd t Q y).1 i q hq
  exact ⟨hf.toFinset,fun P Q he => le_antisymm (hle P Q he) (hle Q P he.symm)⟩

lemma freshError_local (h : LineInput.{v}) (hk : X.KernelInput) (t : ℝ) :
    ∀ᵐ ω ∂X.law, ∃ J : Finset ℤ, ∀ P Q : Profile ℝ, EqOn P Q (J : Set ℤ) →
      X.freshError t (P,ω) = X.freshError t (Q,ω) := by
  filter_upwards [hk.1] with ω hω
  obtain ⟨J,hJ⟩ := evolve_local h hω.1 hω.2 t 1
  obtain ⟨K,hK⟩ := evolve_local h hω.1 hω.2 t 0
  refine ⟨J ∪ K,fun P Q he => ?_⟩
  have h₁ := hJ P Q (he.mono (show (J : Set ℤ) ⊆ ↑(J ∪ K) from fun _ hi =>
    Finset.mem_union.mpr (.inl hi)))
  have h₀ := hK P Q (he.mono (show (K : Set ℤ) ⊆ ↑(J ∪ K) from fun _ hi =>
    Finset.mem_union.mpr (.inr hi)))
  simp only [freshError,h₁,h₀]

end TetrominoDeposition.Ages.Diagram
