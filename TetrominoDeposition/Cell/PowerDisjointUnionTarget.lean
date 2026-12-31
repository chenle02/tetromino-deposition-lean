/-
Le Chen. Disjoint occurrence for a union of window score tests: the disjoint-occurrence part
of A6 (L:power-disjoint for a family of windows, used in L:mix-n-f08 for A(v) over
rational-ended windows and sites). Book, Chapter 15 (L:power-disjoint) and Chapter 19
(L:mix-n-f08, the "Disjoint occurrence" paragraph and E:mix-n-f08-1). Statement only; no
constant, no mesh, no horizon bound and no measurability hypothesis (outer measure P).
-/
module

public import TetrominoDeposition.Cell.PowerDisjointTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical

universe u

/-- One window score test. The score is read backwards from the top output site
`w.y` at time `w.t` against the deterministic initial score profile `w.h` at
time `w.s` (for example `initialLine 0` or a sloped `initialLine u`), and must
reach the real threshold `w.z` on the window `(w.s, w.t]`. Taking a union over
sites `y` in a starting box and over rational window ends expresses the
book's A(v). -/
structure WinSpec where
  h : Profile ℝ
  y : ℤ
  s : Time
  t : Time
  z : ℝ
  hs : s ≤ t

/-- A finite set `S` of observed launches in `(w.s, w.t]` serves as a certificate
for the window test `w` alone: some time-descending ordering `L` of the keys of
`S` folds `readRow` from `w.h` to a value at `w.y` at least `w.z`. With
`w.h = initialLine 0` and `w.z = (z : ℝ)` this is definitionally `DisjCert.Cert`. -/
def WinCert (n : Counts) (b : Bits) (w : WinSpec) (S : Finset Key) : Prop :=
  (∀ k ∈ S, DisjCert.ObsIn n w.s w.t k) ∧
  ∃ L : List Key,
    (∀ k, k ∈ L ↔ k ∈ S) ∧
    L.Pairwise (fun a b => stamp n w.t b < stamp n w.t a) ∧
    w.z ≤ ((Competition.letters b L).foldr Competition.readRow w.h) w.y

/-- Full-field score of the window test `w` (height at `w.y`, time `w.t`, evolved
from `w.h` at time `w.s`). With `w.h = initialLine 0` this is `DisjCert.FlatScore`. -/
def WinScore (n : Counts) (b : Bits) (w : WinSpec) : ℝ :=
  flow realStep n (marks b) w.s w.h w.t w.y

/-- Union form of L:power-disjoint. For two countable sets `W₁`, `W₂` of window tests (countable
covers rational-ended windows and integer sites of A(v), and all finite or singleton
families): the probability that there are two disjoint finite sets of observed launches each
certifying SOME window test of the respective family is at most the product of the
probabilities of the full-field union events `A(W₁)` and `A(W₂)` where `A(W) = {ω | ∃ w ∈ W,
w.z ≤ WinScore (N ω) (B ω) w}`. Taking `W₁ = W₂ = W` gives `P(LHS) ≤ P(A(W))^2` (the form
`P(test 2) ≤ P(A(0.994))^2` of E:mix-n-f08-1); taking singletons `W₁ = {w₁}`, `W₂ = {w₂}`
gives `PowerDisjoint`. -/
def PowerDisjointUnion : Prop :=
  ∀ (α : unitInterval), 0 < (α : ℝ) →
    ∀ W₁ W₂ : Set WinSpec, W₁.Countable → W₂.Countable →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
      P {ω : Ω | ∃ S₁ S₂ : Finset Key, Disjoint S₁ S₂ ∧
          (∃ w ∈ W₁, WinCert (N ω) (B ω) w S₁) ∧
          (∃ w ∈ W₂, WinCert (N ω) (B ω) w S₂)} ≤
        P {ω : Ω | ∃ w ∈ W₁, w.z ≤ WinScore (N ω) (B ω) w} *
        P {ω : Ω | ∃ w ∈ W₂, w.z ≤ WinScore (N ω) (B ω) w}

end TetrominoDeposition.Cell
