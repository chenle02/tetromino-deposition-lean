/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.SlideMean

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
lemma RecordModel.inverse_pair (hp : RecordModel P ρ J D Φ X)
    (hs : h+l+d = s) (t : Time) (B : ℝ) (a : ℤ) :
    let Z := clippedChild P D Φ t s h l B
    pairing P (Φ ∘ slideRecord t s a ∘ D) (Z ∘ D) =
      pairing P (Φ ∘ D) (Z ∘ slideRecord (t+h) l (-a) ∘ D) := by
  subst s
  intro Z
  have hz := hp.center hc t h l d B
  exact ((hp.shifted hc t (h+l+d) a).pair hz).trans
    ((translate_pair hc X (keep_centered hc t h l d B X) a).trans
      (hp.pair (hz.shifted hc (t+h) l (-a))).symm)

omit [IsProbabilityMeasure P] in
lemma pairing_sub_left {X Y Z : Ω → ℝ} (hx : MemLp X 2 P)
    (hy : MemLp Y 2 P) (hz : MemLp Z 2 P) :
    pairing P (X-Y) Z = pairing P X Z - pairing P Y Z := by
  simp only [pairing,Pi.sub_apply,sub_mul]
  exact integral_sub (hx.integrable_mul hz) (hy.integrable_mul hz)

omit [IsProbabilityMeasure P] in
lemma pairing_sub_right {X Y Z : Ω → ℝ} (hx : MemLp X 2 P)
    (hy : MemLp Y 2 P) (hz : MemLp Z 2 P) :
    pairing P X (Y-Z) = pairing P X Y - pairing P X Z := by
  simp only [pairing,Pi.sub_apply,mul_sub]
  exact integral_sub (hx.integrable_mul hy) (hx.integrable_mul hz)

end Chord

end TetrominoDeposition.Cell
