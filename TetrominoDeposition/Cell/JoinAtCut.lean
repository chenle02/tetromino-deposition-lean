/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.DeliverySite

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

lemma join_at_cut (hc : MarkedClocks α P N M) (ht : t ≤ s) (A : ℤ → Prop)
    (U : ℤ → ℝ) (x y : ℤ) (c C : ℝ) (hD : 0 ≤ D)
    (hfirst : P.real (failedAt N M t s A U y c) ≤ B)
    (hlast : ∀ z, A z → P.real (missedLink N M t x z (U z-C)) ≤ D) :
    P.real (missedLink N M s x y (c-C)) ≤ B+D := by
  obtain ⟨J,hi,hm,hJ⟩ := delivery_site hc ht A U y c
  simp only [missed_as_failed] at hlast ⊢
  refine extend_delivery hc zero_le ht (G:=A) (U:=fun z => U z-C)
    hi hm hD hlast hfirst ?_
  filter_upwards [hJ] with ω hj h
  obtain ⟨hz,k,hk,hk'⟩ := hj (not_not.mp h)
  exact ⟨hz,k,hk,by linarith only [hk']⟩

lemma track_to_site (hc : MarkedClocks α P N M) (ha : 0 < (α:ℝ)) (hH : H.Valid)
    (hr : H.τ+H.ε ≤ 1) (hp : 1/8 ≤ piecePower H) (hq : 8 ≤ q)
    (hk : H.K ∈ usable P N M H a q)
    (hw : |w| < a) (he : 0 < e) (hE : 0 ≤ E)
    (hl : tiltLoss (velocity P N (marks ∘ M)) a s ((x:ℝ)-y) w ≤ E)
    (j : ℕ) (hj : 1000 ≤ (trackTime s j:ℝ)) (hD : 0 ≤ D) :
    let v := velocity P N (marks ∘ M)
    let t := trackTime s j
    (∀ z, atBudget v a w e E s x t z →
      P.real (missedLink N M t x z (remainingValue v a e s x t z-2*e)) ≤ D) →
    P.real (missedLink N M s x y (bestValue v a s ((x:ℝ)-y)-54*e)) ≤
      4000*(pieceBound H v a w s e E)^q + D := by
  intro v t hlast
  have hs : 0 < (s:ℝ) := lt_of_lt_of_le (by linarith : 0 < (trackTime s j:ℝ)) (track_le s j)
  have h := freshTracking α ha Ω P N M hc H hH hr hp a q hq hk s w e E x y hw he hE hl j hj
  have eq : bestValue v a s ((x:ℝ)-y)-54*e = remainingValue v a e s x s y-2*e := by
    unfold remainingValue pieceTolerance
    rw [div_self hs.ne',Real.one_rpow]
    ring
  rw [eq]
  exact join_at_cut hc (track_le s j) (atBudget v a w e E s x t) (remainingValue v a e s x t)
    x y _ (2*e) hD h.2 hlast

end Chord

end TetrominoDeposition.Cell
