/-
Le Chen. L:small-words. Book, Chapter 7. Select a mark with a missing difference and an
interacting mark.
-/
module

public import TetrominoDeposition.FiniteRing.FullGain.Census
public import TetrominoDeposition.Ring.PastStationary

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Small

open Graphical TetrominoDeposition.Ring MeasureTheory

lemma choice {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
    (ha : Admissible L μ) (hp : 0 < interactionMass μ) (he : ¬ ExceptionalJar L μ) :
    ∃ (g i : Mark) (b : ZMod L), 0 < μ.real {g} ∧ 0 < μ.real {i} ∧
      Landing.width g < L ∧ Landing.width i < L ∧ Cell.interacting i ∧
      b ∉ differences L g := by
  obtain ⟨i, hi, hm⟩ := atom_of_mass hp
  have hμi : μ {i} ≠ 0 := fun hz =>
    hm.ne' ((measureReal_eq_zero_iff (measure_ne_top μ _)).mpr hz)
  by_contra hn
  have fills (g : Mark) (hg : μ {g} ≠ 0) : ExceptionalShape L g.1 := by
    have hmg : 0 < μ.real {g} := lt_of_le_of_ne measureReal_nonneg fun hz =>
      hg ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp hz.symm)
    apply (Gain.census L ha.1 g (ha.2 g hg)).mp
    apply Set.eq_univ_iff_forall.mpr
    intro b
    by_contra hb
    exact hn ⟨g, i, b, hmg, hm, ha.2 g hg, ha.2 i hμi, hi, hb⟩
  apply he
  refine ⟨i.1, fills i hμi, ?_⟩
  intro g hg
  rcases fills g hg with ⟨hg₁, hg₂⟩ | ⟨hg₁, hg₂, hg₃⟩ <;>
    rcases fills i hμi with ⟨hi₁, hi₂⟩ | ⟨hi₁, hi₂, hi₃⟩
  · exact hg₁.trans hi₁.symm
  · omega
  · omega
  · exact hg₁.trans hi₁.symm

end TetrominoDeposition.FiniteRing.Small
