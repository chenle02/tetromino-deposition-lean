/-
Le Chen. P:sh-chord B2. Two measurable rules at each length in the usable range. Adapted from
Cell/Edge/Joining. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Transfer
public import TetrominoDeposition.Cell.Edge.Joining

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

open Link.MarkReplace
open Filter
open Edge (lev lev_coe nnJ nnJ_ge nn_lev)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {ρ : Measure Film} [IsProbabilityMeasure ρ] {g : Ω → Film}
  {r T v M C δ ε η d a H l₀ : ℝ} {J i I : ℕ} {t : Time}

structure Rules (μ : Measure Mark) (r : ℝ) (k : Kit) : Prop where
  time : k.l = chordTime μ r
  ch : ∀ b, Measurable (k.ch b)
  wt : ∀ b, Measurable (k.wt b)

theorem family (hμ : 0 < chordClock μ) (h : Inputs μ P N B)
    (hc : Inputs μ ρ frames labels) (hg : MeasurePreserving g P ρ)
    (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω)) (ht : TwoChoices μ P N B v d) :
    ∃ C l₀ : ℝ, 0 < C ∧ 1 ≤ l₀ ∧ ∀ T : ℝ, ∃ F : Time → Kit,
      (∀ l : Time, Rules μ l (F l)) ∧
      ∀ l : Time, l₀ ≤ l → (l:ℝ) ≤ T → ∀ b,
        Stats ρ (F l) b (chordClock μ * v) (scale μ P N B v T l) l C (turn d l b) := by
  obtain ⟨C,hC,hs⟩ := ht
  obtain ⟨u,hu⟩ := eventually_atTop.1 hs
  let l₀ := max 1 u
  refine ⟨C,l₀,hC,le_max_left _ _,fun T => ?_⟩
  have hF (l : Time) : ∃ k : Kit, Rules μ l k ∧
      (l₀ ≤ (l:ℝ) → (l:ℝ) ≤ T → ∀ b,
        Stats ρ k b (chordClock μ*v) (scale μ P N B v T l) l C (turn d l b)) := by
    by_cases hl : l₀ ≤ (l:ℝ) ∧ (l:ℝ) ≤ T
    · have h1 := (le_max_left _ _).trans hl.1
      obtain ⟨⟨χ₀,hm₀,h₀⟩,⟨χ₁,hm₁,h₁⟩⟩ := hu l ((le_max_right _ _).trans hl.1) T hl.2
      let χ : Bool → Catalogue → ℤ × ℤ := fun b => if b then χ₁ else χ₀
      have hm (b) : Measurable (χ b) := by cases b; exact hm₀; exact hm₁
      refine ⟨pair μ l χ,⟨rfl,fun j => ((hm j).comp tape_meas).fst,
        fun j => ((hm j).comp tape_meas).snd⟩,fun _ _ b => ?_⟩
      apply transfer hμ h hc hg htape h1 hm b
      cases b
      · simpa only [turn,χ,Bool.false_eq_true,↓reduceIte] using h₀ 0
      · simpa only [turn,χ,↓reduceIte] using h₁ 0
    · refine ⟨⟨chordTime μ l,fun _ _ => 0,fun _ _ => 0⟩,
        ⟨rfl,fun _ => measurable_const,fun _ => measurable_const⟩,
        fun h₁ h₂ => (hl ⟨h₁,h₂⟩).elim⟩
  choose F hr hf using hF
  exact ⟨F,hr,hf⟩

end TetrominoDeposition.Sh.ChordEdge.Joining
