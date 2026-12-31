/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ClippedSlot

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
lemma RecordModel.clip_budget (hp : RecordModel P ρ J D Φ X)
    (hl : (n:Time)*l = s) (hb : 0 ≤ B) (hd : 0 < D₀)
    (hr : 0 < R) (hπ : 0 < π) (hn : (j:ℝ)*n ≤ R)
    (hx : (∫ ω, (Φ ∘ D) ω^2 ∂P) ≤ D₀*S^2*π)
    (he : ∀ i < j, ∀ k < n,
      excessMoments (P.prod P) (replacementDiff D Φ ((i:Time)*s+(k:Time)*l) l) B R π D₀ S ∧
      freshEnergy P D Φ ((i:Time)*s+(k:Time)*l) l ≤ D₀*π*B^2) :
    let U := fun i k : ℕ => childEffect P D Φ ((i:Time)*s) s ((k:Time)*l) l
    let Z := fun i k : ℕ => clippedChild P D Φ ((i:Time)*s) s ((k:Time)*l) l B
    across j n (fun i k => |pairing P (Φ ∘ D) (U i k)-pairing P (Φ ∘ D) (Z i k ∘ D)|) ≤
      8*D₀*R^(-(3999:ℝ))*S^2*π := by
  intro U Z
  apply sum_trim_price (U:=U) (Z:=fun i k => Z i k ∘ D) hr hd hπ hn hp.mem hx
  intro i hi k hk
  obtain ⟨hu,hf⟩ := he i hi k hk
  exact ⟨(hp.identity hc ((i:Time)*s) hl hk).1,(hp.slot hc hl hk ((i:Time)*s) B).mem,
    (hp.center_bounds hc ((sub_times hk l).trans hl) hb hu hf).1⟩

end Chord

end TetrominoDeposition.Cell
