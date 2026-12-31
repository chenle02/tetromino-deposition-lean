/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ChildModels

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
lemma RecordModel.shift_bound (hp : RecordModel P ρ J D Φ X)
    (hl : (n:Time)*l = s) (hb : 0 ≤ B) (ha : 1 ≤ A) (hd : 0 < D₀)
    (hπ : 0 < π) (hs : (j:ℝ)*n*B^2 ≤ 4*A^4*S^2) (a : ℤ)
    (hf : ∀ i < j, ∀ k < n, freshEnergy P D Φ ((i:Time)*s+(k:Time)*l) l ≤ D₀*π*B^2)
    (he : (∑ i ∈ Finset.range j, ∫ ω,
      ((Φ ∘ D) ω-(Φ ∘ slideRecord ((i:Time)*s) s a ∘ D) ω)^2 ∂P) ≤
          D₀*A^(-(590:ℝ))*S^2*π) :
    across j n (fun i k =>
      |pairing P ((Φ ∘ D)-(Φ ∘ slideRecord ((i:Time)*s) s a ∘ D))
       (clippedChild P D Φ ((i:Time)*s) s ((k:Time)*l) l B ∘ D)|) ≤
        8*D₀*A^(-(290:ℝ))*S^2*π := by
  let Y := fun i : ℕ => X-translateL hc ((i:Time)*s) s a X
  let Z := fun i k : ℕ => slotChild hc ((i:Time)*s) l B n k X
  have hy : (∑ i ∈ Finset.range j, ‖Y i‖^2) ≤ D₀*A^(-(590:ℝ))*S^2*π := by
    refine le_trans (le_of_eq ?_) he
    exact Finset.sum_congr rfl fun i _ =>
      (hp.subtract (hp.shifted hc ((i:Time)*s) s a)).square.symm
  have hz : ∀ i < j, ∀ k < n, ‖Z i k‖^2 ≤ D₀*π*B^2 :=
    fun i hi k hk => hp.slot_energy hc hb (hf i hi k hk) n
  have hr := family_estimate Z Y (fun i _ _ h => center_orthogonal hc h _ _ _ _ _) hz hy
  refine Eq.trans_le ?_ (translation_price ha hd hπ hs hr)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => ?_
  exact congrArg abs ((hp.subtract (hp.shifted hc ((i:Time)*s) s a)).pair
    (hp.slot hc hl (Finset.mem_range.mp hk) ((i:Time)*s) B))

end Chord

end TetrominoDeposition.Cell
