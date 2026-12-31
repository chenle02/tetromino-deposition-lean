/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ChildSlidePair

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
lemma RecordModel.average_error (hp : RecordModel P ρ J D Φ X)
    (hs : h+l+d = s) (t : Time) (B : ℝ) (W L : ℕ) :
    let Z := clippedChild P D Φ t s h l B
    let U := Φ ∘ D
    let Y := fun a : ℤ => Φ ∘ slideRecord t s (a*(W:ℤ)) ∘ D
    pairing P U (Z ∘ D)-pairing P U (averageSlide Z (t+h) l W L ∘ D) =
      (∑ a ∈ shifts L, pairing P (U-Y a) (Z ∘ D))/((shifts L).card:ℝ) := by
  subst s
  intro Z U Y
  have hz := hp.center hc t h l d B
  have he : ∀ a, pairing P (U-Y a) (Z ∘ D) =
      pairing P U (Z ∘ D) -
        pairing P U (Z ∘ slideRecord (t+h) l (-(a*(W:ℤ))) ∘ D) := by
    intro a
    exact (pairing_sub_left hp.mem (hp.shifted hc _ _ _).mem hz.mem).trans
      (congrArg (_ - ·) (hp.inverse_pair hc (h:=h) (l:=l) (d:=d) rfl t B (a*(W:ℤ))))
  have hm := hp.average_pair hc hz (t+h) l W L
  rw [hm]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ (shifts_pos L).ne']

end Chord

end TetrominoDeposition.Cell
