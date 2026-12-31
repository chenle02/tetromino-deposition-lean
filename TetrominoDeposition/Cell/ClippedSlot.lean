/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.InsertParent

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
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable {J : Ω → Film} {Φ : Catalogue → ℝ} {X : FilmL ρ}
  {K : Catalogue → Catalogue → Catalogue} {L' : Film × Film → Film}
  (hc : MarkedClocks α ρ frames flags)

include hc in
lemma RecordModel.slot_bounds (hp : RecordModel P ρ J D Φ X)
    (hl : (n:Time)*l = s) (hk : k < n) (W L : ℕ)
    (hb : 0 ≤ B) (hd : 0 < D₀) (hr : 0 < R) (hπ : 0 < π)
    (he : excessMoments (P.prod P) (replacementDiff D Φ (t+(k:Time)*l) l) B R π D₀ S ∧
      freshEnergy P D Φ (t+(k:Time)*l) l ≤ D₀*π*B^2) :
    let U := childEffect P D Φ t s ((k:Time)*l) l
    let Z := clippedChild P D Φ t s ((k:Time)*l) l B
    let V := averageSlide Z (t+(k:Time)*l) l W L ∘ D
    let Z' := Z ∘ D
    MemLp Z' 2 P ∧ MemLp V 2 P ∧ (∀ᵐ ω ∂P, |Z' ω| ≤ 2*B ∧ |V ω| ≤ 2*B) ∧
    (∫ ω, (U ω-Z' ω)^2 ∂P) ≤ 8*D₀*R^(-(8000:ℝ))*S^2*π ∧
    (∫ ω, Z' ω^2 ∂P) ≤ (∫ ω, U ω^2 ∂P) ∧
    (∫ ω, U ω^2 ∂P) ≤ 8*D₀*π*B^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := hp.slot_small hc hl hk t hb W L
  obtain ⟨h₄,h₅,h₆⟩ := hp.center_bounds hc ((sub_times hk l).trans hl) hb he.1 he.2
  have h : D₀ ≤ 8*D₀ := by linarith
  exact ⟨h₁,h₂,h₃,h₄.trans (enlarge_clip hr hπ h _),h₅,
    h₆.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h hπ.le) (sq_nonneg B))⟩

end Chord

end TetrominoDeposition.Cell
