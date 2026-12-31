/-
Le Chen. The expected gain from increasing the separation by one. Book, Chapters 13 and 14.
As credited in Chapter 13, the idea of competing sources came from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.DropLetters
public import TetrominoDeposition.Cell.IncomingTilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology

variable {n : Counts} {Y : Pair} {h : Profile ℝ} {p : Race}
  {i j y d : ℤ} {u a b r : ℝ} {t : Time} {B : Bits} {J : List Key}
  {Λ Γ : Finset ℤ} {w W : List Letter}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
def fullPrice (y : ℤ) (u b : ℝ) (t : Time) (n : Counts) (B : Bits) :=
  max (lineScore n (marks B) 0 (initialWindow t) .output u)
    (lineScore n (marks B) y (initialWindow t) .output u + b)

lemma affine_zero (hn : good n) (B : Bits) (t : Time) (u : ℝ) :
    flow realStep n (marks B) 0 (fun i => u*(i:ℝ)) t 0 =
      lineScore n (marks B) 0 (initialWindow t) .output u := by
  simpa only [Int.cast_zero,mul_zero,sub_zero] using affine_height hn (marks B) t 0 u

lemma price_nonneg (w : List Letter) (y : ℤ) (u b : ℝ) :
    0 ≤ priced y u b w := by
  apply le_max_of_le_left
  have h := subword_row (List.nil_sublist w) (fun j => u*(j:ℝ)) 0
  simpa only [List.foldr_nil,Int.cast_zero,mul_zero] using h

lemma readsOn.price_le (hn : good n) (g : readsOn i j n B t w) (y : ℤ) (u b : ℝ) :
    priced y u b w ≤ fullPrice y u b t n B := by
  obtain ⟨J,hJ,rfl⟩ := g
  have h := hJ.bounded hn B (fun i => u*(i:ℝ))
  unfold fullPrice
  rw [← affine_zero hn,← affine_height hn]
  exact max_le_max (h 0) (add_le_add (sub_le_sub_right (h y) _) le_rfl)

lemma eventual_price (hn : good n) (B : Bits) (y : ℤ) (u b : ℝ) (t : Time) :
    ∀ᶠ Λ : Finset ℤ in atTop, ∀ J, schedule n Λ 0 t J →
      priced y u b (letters B J) = fullPrice y u b t n B := by
  filter_upwards [eventually_flow hn (s:=0) (t:=t) bot_le 0,
    eventually_flow hn (s:=0) (t:=t) bot_le y] with Λ e f J hJ
  unfold fullPrice
  rw [← affine_zero hn,← affine_height hn,e B _,f B _]
  simp only [priced,hJ.flow_eq hn]

end Competition

end TetrominoDeposition.Cell
