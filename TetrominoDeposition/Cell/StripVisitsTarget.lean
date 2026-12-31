/-
Le Chen. All retained strip visits on one event of the original film. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripReplacementTarget
public import TetrominoDeposition.Cell.StripRestrictTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace Chord

/-- The child change premise of Z02, at the chosen cap B. -/
def childChanges (ρ : Measure Film) (α : unitInterval) (T a l : Time) (u : ℝ)
    (b : Bool) (m z q B R π C S : ℝ) : Prop :=
  let P := ρ.prod ρ
  let D := fun p : Film × Film => tape p.1
  let F := recordScore T u ∘ D
  let Φ := rampTail b m z q
  ∀ (N' : Film × Film → Counts) (B' : Film × Film → Bits),
    MarkedClocks α P N' B' →
    let D' := fun p => (N' p,marks (B' p))
    let F' := recordScore T u ∘ D'
    (∀ᵐ p ∂P, clipRecord 0 a (D p) = clipRecord 0 a (D' p) ∧
      clipRecord (a+l) (T-(a+l)) (D p) = clipRecord (a+l) (T-(a+l)) (D' p)) →
    changeRamp P F (Φ ∘ F) F' (Φ ∘ F') B R π C S

def filmDiff (ρ : Measure Film) (a l : Time) (v : SlideList) (W L : ℕ)
    (Z : Counts × Bits → ℝ) (i : ℤ) (f : Film) :=
  stripDiff (ρ.map tape) W (stripAverage W L (Z ∘ readChild a l v f)) i
    (tape (windFilm v (late a f)))

def filmVisit (T a l : Time) (u ν : ℝ) (W : ℕ) (i : ℤ) : Set Film :=
  {f | avoidPath T u (frames f,flags f) ∉
    avoidFamily T (stripTimes T a (a+l) ν W i) (frames f,flags f)}

end Chord

/-- One plan per child, one flag per parent, one maximizing word and
one third level event for the whole division. F is the range failure. -/
def StripVisits : Prop :=
  ∀ (T s l : Time) (j n : ℕ) (ν : ℝ), (j:Time)*s = T → (n:Time)*l = s →
    let t := fun i : Fin j => (i.val:Time)*s
    let a := fun (i : Fin j) (k : Fin n) => t i + (k.val:Time)*l
    ∃ v : Fin j → Fin n → SlideList,
      (∀ i k, endsBy (v i k) l ∧ ∃ H : Finset Time, ∀ r ∈ Ioc 0 l, r ∉ H →
        kickAt (v i k) r = ⌊-ν*((T:ℝ)-a i k)+ν*r⌋) ∧
      ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
        MarkedClocks α ρ frames flags →
        ∀ (u : ℝ) (b : Bool) (m z q B R π C S : ℝ) (W L K : ℕ),
          0 < W → 0 ≤ B → B ≤ 2*S → 1 ≤ R → 0 ≤ π → 1 ≤ C →
          (j:ℝ)*n*(2*(K:ℝ)+1) ≤ 3*R^12 →
          let Y := recordScore T u ∘ tape
          let G := rampTail b m z q ∘ Y
          let A := {f | (1-3/q)*z < fromMedian b m (Y f)}
          let I := fun i => parentTest ρ tape (recordScore T u) b m z q (t i) s ∘ tape
          sideMass ρ Y b m ((1-3/q)*z) ≤ C*π →
          (∀ i, ρ.real {f | I i f = 1 ∧ fromMedian b m (Y f) ≤ (1-3/q)*z} ≤
            C*R^(-(10000:ℝ))*π) →
          (∀ i k, childChanges ρ α T (a i k) l u b m z q B R π C S) →
          ∀ (F : Set Film), MeasurableSet F → ρ.real F ≤ R^(-(12000:ℝ))*π →
          ∀ (w : Fin j → Film → ℝ) (Z : Fin j → Fin n → Counts × Bits → ℝ),
            (∀ i, Measurable (w i) ∧ (∀ f, w i f = 0 ∨ w i f = 1) ∧ w i =ᵐ[ρ] I i ∧
              ∀ k f g, w i (refreshChild (a i k) l (v i k) f g) = w i f) →
            (∀ i k, Measurable (Z i k) ∧ (∀ᵐ f ∂ρ, |Z i k (frames f,flags f)| ≤ 2*B)) →
            let J := (Finset.univ : Finset (Fin j)) ×ˢ
              ((Finset.univ : Finset (Fin n)) ×ˢ shifts K)
            let D := fun p : Fin j × Fin n × ℤ =>
              filmDiff ρ (a p.1 p.2.1) l (v p.1 p.2.1) W L (Z p.1 p.2.1) p.2.2
            let E := fun p : Fin j × Fin n × ℤ => filmVisit T (a p.1 p.2.1) l u ν W p.2.2
            let U := A \ F
            let V := fun f => ∑ p ∈ J, (E p).indicator (fun e => w p.1 e * |D p e|) f
            NullMeasurableSet U ρ ∧ ρ.real U ≤ C*π ∧ Integrable V ρ ∧
              (∑ p ∈ J, |pairing ρ G (w p.1 * D p)|) ≤
                2*B * (∫ f in U, V f ∂ρ) +
                  48*C*R^(-(7988:ℝ))*S^2*π + 96*(C+1)*R^(-(9988:ℝ))*S^2*π

end TetrominoDeposition.Cell
