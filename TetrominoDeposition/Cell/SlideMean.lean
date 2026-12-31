/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.SlideBound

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

omit [IsProbabilityMeasure P] in
include hc in
lemma RecordModel.average_two (hp : RecordModel P ρ J D Φ X) (t l : Time) (W L : ℕ) :
    MemLp (averageSlide Φ t l W L ∘ D) 2 P := by
  have hi := memLp_finsetSum (shifts L) (fun a _ => (hp.shifted hc t l (-(a*(W:ℤ)))).mem)
  simpa only [averageSlide,Function.comp_def,div_eq_mul_inv] using
    hi.mul_const (((shifts L).card:ℝ)⁻¹)

omit [IsProbabilityMeasure P] in
include hc in
lemma RecordModel.average_pair (hp : RecordModel P ρ J D Φ X)
    {Ψ : Catalogue → ℝ} {Y : FilmL ρ} (hq : RecordModel P ρ J D Ψ Y)
    (t l : Time) (W L : ℕ) :
    pairing P (Φ ∘ D) (averageSlide Ψ t l W L ∘ D) =
      (∑ a ∈ shifts L, pairing P (Φ ∘ D) (Ψ ∘ slideRecord t l (-(a*(W:ℤ))) ∘ D)) /
        ((shifts L).card:ℝ) := by
  let f := fun a : ℤ => fun ω => Φ (D ω)*Ψ (slideRecord t l (-(a*(W:ℤ))) (D ω))
  have h : ∀ a ∈ shifts L, Integrable (f a) P := fun a _ =>
    hp.mem.integrable_mul (hq.shifted hc t l (-(a*(W:ℤ)))).mem
  simp only [pairing,averageSlide,Function.comp_apply,← mul_div_assoc,Finset.mul_sum]
  rw [integral_div,integral_finsetSum _ h]

end Chord

end TetrominoDeposition.Cell
