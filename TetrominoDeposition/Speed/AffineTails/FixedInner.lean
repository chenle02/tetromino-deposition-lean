/-
Le Chen. Unit (iii) AffineTails: fixed-start inner bad event `innerBad` (a
sub-event of `firstEvent` with fixed start `a` and final time `s'`) is bounded in
outer probability directly by the first conjunct `first_conj_of_hn`; off
`innerBad`, every passage witness with output in `[m, m + D]` has inner bound
`innerW <= z * D` simultaneously in `(x, y, q)`.
-/

module

public import TetrominoDeposition.Speed.AffineTails.FirstConj

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

/-- Inner bad event for pieces on the fixed window `(a, s']` and output sites in
`[m, m + D]`. Uses `innerW` verbatim. -/
def innerBad {S : Type*} [MeasurableSpace S] (N : S → Counts) (B : S → Bits)
    (u ν h g D m z : ℝ) (a s' : Time) : Set S :=
  {ω | ∃ (x y q : ℤ), m ≤ (y : ℝ) ∧ (y : ℝ) ≤ m + D ∧
    passage (N ω) (marks (B ω)) a s' x y = (↑q : WithBot ℤ) ∧
    z * D < innerW u ν g h a s' x y q}

lemma innerBad_subset_firstEvent {S : Type*} [MeasurableSpace S]
    {N : S → Counts} {B : S → Bits} {u ν h g D m z : ℝ} {a s' : Time}
    (has : a ≤ s') :
    innerBad N B u ν h g D m z a s' ⊆ firstEvent N B u ν h g D m z s' := by
  intro ω hω
  obtain ⟨x, y, q, hy1, hy2, hp, hi⟩ := hω
  exact ⟨a, x, y, q, has, hy1, hy2, hp, hi⟩

lemma innerBad_prob_le {hn : NearbySlopes.{v}} :
    ∀ α : unitInterval, 0 < (α : ℝ) → ∀ u ν h : ℝ, 0 < h → h ≤ 1 →
    ∃ C c T₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ T₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
      (∀ θ : ℝ, |θ| ≤ h → velocity P N (marks ∘ B) (u + θ) = velocity P N (marks ∘ B) u + ν * θ) →
    ∀ T : ℝ, T₀ ≤ T → ∀ s' : Time, (s' : ℝ) ≤ T →
      let D := horizonScale (affineMean P N B u) T
      let g := velocity P N (marks ∘ B) u
      ∀ (m z : ℝ), 1 ≤ z → ∀ (a : Time), a ≤ s' →
        P.real (innerBad N B u ν h g D m z a s') ≤ C * Real.exp (-(c * z)) := by
  intro α hα u ν h hh _hh1
  obtain ⟨C, c, T₀, hC, hc, hT₀, hbound⟩ := first_conj_of_hn hn α hα u ν h hh _hh1
  refine ⟨C, c, T₀, hC, hc, hT₀, ?_⟩
  intro S _ P _ N B hM hvel T hT s' hs'
  dsimp only
  intro m z hz a has
  have hb := hbound S P N B hM hvel T hT s' hs' m z hz
  exact le_trans (measureReal_mono (innerBad_subset_firstEvent has)) hb

lemma innerW_le_of_not_mem_innerBad {S : Type*} [MeasurableSpace S]
    {N : S → Counts} {B : S → Bits} {u ν h g D m z : ℝ} {a s' : Time} {ω : S}
    (hω : ω ∉ innerBad N B u ν h g D m z a s')
    {x y q : ℤ} (hy1 : m ≤ (y : ℝ)) (hy2 : (y : ℝ) ≤ m + D)
    (hpass : passage (N ω) (marks (B ω)) a s' x y = (↑q : WithBot ℤ)) :
    innerW u ν g h a s' x y q ≤ z * D := by
  by_contra hgt
  exact hω ⟨x, y, q, hy1, hy2, hpass, lt_of_not_ge hgt⟩

end AffineTails
end TetrominoDeposition.Speed
