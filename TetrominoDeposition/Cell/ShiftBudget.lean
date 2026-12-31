/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ParentBudget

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
lemma RecordModel.shift_mean_budget (hp : RecordModel P ρ J D Φ X)
    (hl : (n:Time)*l = s) (B : ℝ) (W L : ℕ)
    (he : ∀ a ∈ shifts L, across j n (fun i k =>
      |pairing P ((Φ ∘ D)-(Φ ∘ slideRecord ((i:Time)*s) s (a*(W:ℤ)) ∘ D))
          (clippedChild P D Φ ((i:Time)*s) s ((k:Time)*l) l B ∘ D)|) ≤ C) :
    let Z := fun i k : ℕ => clippedChild P D Φ ((i:Time)*s) s ((k:Time)*l) l B
    let V := fun i k : ℕ => averageSlide (Z i k) ((i:Time)*s+(k:Time)*l) l W L ∘ D
    across j n (fun i k => |pairing P (Φ ∘ D) (Z i k ∘ D)-
      pairing P (Φ ∘ D) (V i k)|) ≤ C := by
  intro Z V
  let g := fun a : ℤ => fun i k : ℕ =>
    pairing P ((Φ ∘ D)-(Φ ∘ slideRecord ((i:Time)*s) s (a*(W:ℤ)) ∘ D)) (Z i k ∘ D)
  apply across_average (g:=g) (L:=L) _ he
  exact fun i _ k hk => hp.average_error hc ((sub_times hk l).trans hl) ((i:Time)*s) B W L

end Chord

end TetrominoDeposition.Cell
