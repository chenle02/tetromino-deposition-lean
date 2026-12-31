/-
Le Chen. P:sh-chord A4b. Full marked strips and the visit estimate. Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.FilmTarget
public import TetrominoDeposition.Sh.Chord.MedianIteration.RampsTarget
public import TetrominoDeposition.Cell.StripVisitsTarget
public import TetrominoDeposition.Cell.StripIntegralTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Link

open Graphical Cell Cell.Chord

namespace Marked

/- The fallback makes the expression total. The first clause of
MarkStripReplacement requires the exact raw record at every input. -/
open Classical in
def asFilm (f : Film) (x : Catalogue) : Film :=
  if h : x ∈ filmSpace then ⟨x,h⟩ else f

def readChild (a l : Time) (v : SlideList) (f : Film) (x : Catalogue) : Catalogue :=
  renewPiece a l (tape f) (windSlides (undoSlides v) x)

def refreshChild (a l : Time) (v : SlideList) (f g : Film) :=
  asFilm f (readChild a l v f (tape g))

def spliceRows (A : Set ℤ) (p : Film × Film) : Film :=
  asFilm p.1 (takeRows A (tape p.1) (tape p.2))

def rampReader (T : Time) (u : ℝ) (b : Bool) (m z q : ℝ) (f : Film) :=
  rampTail b m z q (readScores (tape f) 0 (initialWindow T) .output u).1

/-- Visits use closed spatial intervals. The independent anchor rows
are still the half-open intervals in inStrip. -/
def halo (T a l : Time) (ν : ℝ) (W : ℕ) (i y : ℤ) : Set Time :=
  {t | t ∈ Ioc a (a+l) ∧ relativeSite T ν t y ∈ Icc ((i:ℝ)*W-4) (((i:ℝ)+1)*W+4)}

/-- Route with a clear closed span at each site. At a jump the next
query excludes the launch while the span still includes its time. -/
def clearRoute (F : ℤ → Set Time) (n : Counts) (b : Marks) :
    Bool → Time → ℤ → List ℤ → ℤ → ℤ → Prop
  | top,t,y,[],x,k => x = y ∧ k = 0 ∧ clearSpan F y 0 t ∧
      ∀ r ∈ queryTimes top 0 t, ¬ cover n b y r
  | top,t,y,c::cs,x,k => ∃ r ∈ queryTimes top 0 t, ∃ a g,
      fires n b a r g ∧ y-a ∈ footprint g ∧
      (∀ s ∈ queryTimes top 0 t, cover n b y s → s ≤ r) ∧ c ∈ readers g ∧
      clearSpan F y r t ∧ clearRoute F n b false r (a+c) cs x (k - weight g (y-a) c)

abbrev Pick := Film → List ℤ × ℤ × ℤ

def selected (ρ : Measure Film) (T : Time) (u : ℝ) (pick : Pick) : Prop :=
  (∀ p, MeasurableSet {f | pick f = p}) ∧ ∀ᵐ f ∂ρ, pick f ∈ routes (frames f) (flags f) 0 T 0 ∧
    pay .output u (pick f).2 = recordScore T u (tape f)

def visit (T a l : Time) (ν : ℝ) (W : ℕ) (i : ℤ) (pick : Pick) : Set Film :=
  {f | ¬ clearRoute (halo T a l ν W i) (frames f) (flags f) true T 0
    (pick f).1 (pick f).2.1 (pick f).2.2}

/-- The child change premise on two films, at the chosen cap B. -/
def childChanges (ρ : Measure Film) (μ : Measure Mark) [IsProbabilityMeasure μ] (T a l : Time) (u : ℝ)
    (b : Bool) (m z q B R π C S : ℝ) : Prop :=
  let P := ρ.prod ρ
  let D := fun p : Film × Film => tape p.1
  let F := recordScore T u ∘ D
  let Φ := rampTail b m z q
  ∀ (N' : Film × Film → Counts) (B' : Film × Film → Marks),
    Inputs μ P N' B' →
    let D' := fun p => (N' p,B' p)
    let F' := recordScore T u ∘ D'
    (∀ᵐ p ∂P, clipRecord 0 a (D p) = clipRecord 0 a (D' p) ∧
      clipRecord (a+l) (T-(a+l)) (D p) = clipRecord (a+l) (T-(a+l)) (D' p)) →
    changeRamp P F (Φ ∘ F) F' (Φ ∘ F') B R π C S

def filmDiff (ρ : Measure Film) (a l : Time) (v : SlideList) (W L : ℕ)
    (Z : Catalogue → ℝ) (i : ℤ) (f : Film) :=
  stripDiff (ρ.map tape) W (stripAverage W L (Z ∘ readChild a l v f)) i
    (windSlides v (resumeAt a (tape f)))

end Marked

/-- Full marked records survive all child refreshes and row splices.
The cap controls changes for every splice. Under joint range control
only the exceptional films can see a change from outside retained rows. -/
def MarkStripReplacement : Prop :=
  (∀ a l v f g, Marked.tape (Marked.refreshChild a l v f g) =
    Marked.readChild a l v f (Marked.tape g)) ∧
  (∀ A p, Marked.tape (Marked.spliceRows A p) =
    takeRows A (Marked.tape p.1) (Marked.tape p.2)) ∧
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ] (ρ : Measure Marked.Film) [IsProbabilityMeasure ρ],
    Inputs μ ρ Marked.frames Marked.flags →
    ∀ (T a l : Time) (v : SlideList), endsBy v l → a+l ≤ T →
      ∀ (u : ℝ) (b : Bool) (m z q M R π C S : ℝ),
        Marked.childChanges ρ μ T a l u b m z q M R π C S →
        let X := Marked.refreshChild a l v
        let G := Marked.rampReader T u b m z q
        let Q := ρ.prod (ρ.prod ρ)
        let Δ := fun (A : Set ℤ) (p : Marked.Film × Marked.Film × Marked.Film) =>
          G (X p.1 p.2.1) - G (X p.1 (Marked.spliceRows A p.2))
        (∀ A, Measurable (Δ A) ∧ MemLp (Δ A) 2 Q ∧
          excessMoments Q (Δ A) M R π C S) ∧
        ∀ (j i W K : ℕ) (ν r : ℝ), i < j → (j:Time)*l = T → (i:Time)*l = a →
          0 < W → 0 ≤ r → r + 4 < (K:ℝ)*W →
          (∃ H : Finset Time, ∀ t ∈ Ioc 0 l, t ∉ H →
            kickAt v t = ⌊-ν*((T:ℝ)-a)+ν*t⌋) →
          ∀ E : Set Marked.Film, MeasurableSet E →
            (∀ f ∉ E, ∀ x k, optimalPieces (Marked.frames f) (Marked.flags f) u T l j x k →
              ∀ p ∈ markPositions (Marked.frames f) (Marked.flags f) T ν a (a+l)
                (x i) (x (i+1)) (k i), |p| ≤ r) →
            let Y := Δ (retainedRows W K)
            Q.real {p | Y p ≠ 0} ≤ 2 * ρ.real E ∧
              (∫ p, Y p ^ 2 ∂Q) ≤ 2 * ρ.real E * M^2 + C*R^(-(8000:ℝ))*S^2*π

/-- Single-strip bound integrated over the exterior for any common
measurable optimizing choice. The two fresh films differ in one strip. -/
def MarkStripIntegral : Prop :=
  ∀ (T a l : Time) (ν : ℝ), a+l ≤ T →
    let c := -ν * ((T : ℝ) - a)
    ∃ (v : SlideList) (K : Finset Time), endsBy v l ∧
      (∀ r ∈ Ioc 0 l, r ∉ K → kickAt v r = ⌊c+ν*r⌋) ∧
      ∀ (μ : Measure Mark) [IsProbabilityMeasure μ] (ρ : Measure Marked.Film) [IsProbabilityMeasure ρ],
        Inputs μ ρ Marked.frames Marked.flags →
        let ρ₀ := ρ.map Marked.tape
        let X := Marked.refreshChild a l v
        let Q := ρ.prod (ρ.prod ρ)
        ∀ (u : ℝ) (side : Bool) (m z q : ℝ) (W : ℕ) (i : ℤ) (B : ℝ),
          0 < W → 0 ≤ B →
          ∀ pick : Marked.Pick, Marked.selected ρ T u pick →
          ∀ w D : Marked.Film → ℝ, Measurable w → Measurable D →
            (∀ᵐ f ∂ρ, 0 ≤ w f ∧ w f ≤ 1) →
            (∀ᵐ f ∂ρ, ∀ᵐ g ∂ρ, w (X f g) = w f) →
            (∀ᵐ f ∂ρ, ∃ V : Catalogue → ℝ, Measurable V ∧
              (∀ᵐ x ∂ρ₀, |V x| ≤ 2*B) ∧
              ∀ᵐ g ∂ρ, D (X f g) = stripDiff ρ₀ W V i (Marked.tape g)) →
            let S := (inStrip W i)ᶜ
            let E := Marked.visit T a l ν W i pick
            let G := Marked.rampReader T u side m z q
            let Δ := fun p : Marked.Film × Marked.Film × Marked.Film =>
              G (X p.1 p.2.1) - G (X p.1 (Marked.spliceRows S p.2))
            NullMeasurableSet E ρ ∧ Integrable D ρ ∧ (∀ᵐ f ∂ρ, |D f| ≤ 4*B) ∧
            Integrable Δ Q ∧
            |pairing ρ G (w * D)| ≤
              2*B * (∫ f, E.indicator (fun h => w h * |D h|) f ∂ρ) +
              8*B * ∫ p, max (|Δ p| - B) 0 ∂Q

/-- One winding plan per child. The same optimizer, selected before the
failure set, flags and observables, is used for the entire division. -/
def MarkStripVisits : Prop :=
  ∀ (T s l : Time) (j n : ℕ) (ν : ℝ), (j:Time)*s = T → (n:Time)*l = s →
    let t := fun i : Fin j => (i.val:Time)*s
    let a := fun (i : Fin j) (k : Fin n) => t i + (k.val:Time)*l
    ∃ v : Fin j → Fin n → SlideList,
      (∀ i k, endsBy (v i k) l ∧ ∃ H : Finset Time, ∀ r ∈ Ioc 0 l, r ∉ H →
        kickAt (v i k) r = ⌊-ν*((T:ℝ)-a i k)+ν*r⌋) ∧
      ∀ (μ : Measure Mark) [IsProbabilityMeasure μ] (ρ : Measure Marked.Film) [IsProbabilityMeasure ρ],
        Inputs μ ρ Marked.frames Marked.flags →
        ∀ (u : ℝ) (b : Bool) (m z q B R π C S : ℝ) (W L K : ℕ),
          0 < W → 0 ≤ B → B ≤ 2*S → 1 ≤ R → 0 ≤ π → 1 ≤ C →
          (j:ℝ)*n*(2*(K:ℝ)+1) ≤ 3*R^12 →
          let Y := recordScore T u ∘ Marked.tape
          let G := rampTail b m z q ∘ Y
          let A := {f | (1-3/q)*z < fromMedian b m (Y f)}
          let I := fun i => parentTest ρ Marked.tape (recordScore T u) b m z q (t i) s ∘ Marked.tape
          sideMass ρ Y b m ((1-3/q)*z) ≤ C*π →
          (∀ i, ρ.real {f | I i f = 1 ∧ fromMedian b m (Y f) ≤ (1-3/q)*z} ≤
            C*R^(-(10000:ℝ))*π) →
          (∀ i k, Marked.childChanges ρ μ T (a i k) l u b m z q B R π C S) →
          ∃ pick : Marked.Pick, Marked.selected ρ T u pick ∧
          ∀ (F : Set Marked.Film), MeasurableSet F → ρ.real F ≤ R^(-(12000:ℝ))*π →
          ∀ (w : Fin j → Marked.Film → ℝ) (Z : Fin j → Fin n → Catalogue → ℝ),
            (∀ i, Measurable (w i) ∧ (∀ f, w i f = 0 ∨ w i f = 1) ∧ w i =ᵐ[ρ] I i ∧
              ∀ k f g, w i (Marked.refreshChild (a i k) l (v i k) f g) = w i f) →
            (∀ i k, Measurable (Z i k) ∧ (∀ᵐ f ∂ρ, |Z i k (Marked.tape f)| ≤ 2*B)) →
            let J := (Finset.univ : Finset (Fin j)) ×ˢ
              ((Finset.univ : Finset (Fin n)) ×ˢ shifts K)
            let D := fun p : Fin j × Fin n × ℤ =>
              Marked.filmDiff ρ (a p.1 p.2.1) l (v p.1 p.2.1) W L (Z p.1 p.2.1) p.2.2
            let E := fun p : Fin j × Fin n × ℤ => Marked.visit T (a p.1 p.2.1) l ν W p.2.2 pick
            let U := A \ F
            let V := fun f => ∑ p ∈ J, (E p).indicator (fun e => w p.1 e * |D p e|) f
            NullMeasurableSet U ρ ∧ ρ.real U ≤ C*π ∧ Integrable V ρ ∧
              (∑ p ∈ J, |pairing ρ G (w p.1 * D p)|) ≤
                2*B * (∫ f in U, V f ∂ρ) +
                  48*C*R^(-(7988:ℝ))*S^2*π + 96*(C+1)*R^(-(9988:ℝ))*S^2*π

def MarkVisits : Prop :=
  MarkStripReplacement ∧ MarkStripIntegral ∧ MarkStripVisits

end TetrominoDeposition.Sh.Link
