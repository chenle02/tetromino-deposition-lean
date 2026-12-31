/-
Le Chen. T:sh-order. Paths in one slab for a move reward ρ in [0,1]: restriction
to a box, exits, cuts and measurable readers. Book, Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.PathTarget
public import TetrominoDeposition.Cell.RestartTarget
public import TetrominoDeposition.Endgame.LocalPaths

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh

open Graphical Cell Endgame

/-- (H_{s,t} X)(y), the evolution from s to t less (t-s) v. -/
def centred (ρ v : ℝ) (n : Counts) (b : Bits) (s t : Time) (X : Profile ℝ) : Profile ℝ :=
  fun y => run ρ n b s X t y - ((t : ℝ) - s) * v

/-- Γ_s(y;X), the centred gain at y in the slab (0,s]. -/
def slabGain (ρ v : ℝ) (n : Counts) (b : Bits) (s : Time) (y : ℤ) (X : Profile ℝ) : ℝ :=
  centred ρ v n b 0 s X y - X y

/-- The word cs from y back to x stays in the box. The cut `start` tests x only, the cut `path`
every site of the word, x and y included. Rewards play no role. -/
def Near (k : Cut) (y : ℤ) (r : ℝ) (cs : List ℤ) (x : ℤ) : Prop := Within k y r (cs, x, 0)

/-- The totals X(x) + a over the paths in (0,s] to y that satisfy A. -/
def totals (ρ : ℝ) (n : Counts) (b : Bits) (s : Time) (y : ℤ) (X : Profile ℝ)
    (A : List ℤ → ℤ → Prop) : Set ℝ :=
  {q | ∃ cs x a, moves ρ n b 0 y (Ioc 0 s) cs x a ∧ A cs x ∧ q = X x + a}

def boxed (ρ : ℝ) (k : Cut) (y : ℤ) (r : ℝ) (n : Counts) (b : Bits) (s : Time)
    (X : Profile ℝ) : ℝ :=
  sSup (totals ρ n b s y X (Near k y r))

/-- Some winning path leaves the box. A tie with a path inside still counts as an exit. -/
def exits (ρ : ℝ) (k : Cut) (y : ℤ) (r : ℝ) (n : Counts) (b : Bits) (s : Time)
    (X : Profile ℝ) : Prop :=
  run ρ n b 0 X s y ∈ totals ρ n b s y X fun cs x => ¬Near k y r cs x

/-- Composition at a deterministic cut, addition of a constant, and stays. -/
def SlabEvolution : Prop :=
  ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ n : Counts, good n → ∀ (b : Bits) (v : ℝ) (X : Profile ℝ)
    (s r t : Time), s ≤ r → r ≤ t →
    centred ρ v n b s t X = centred ρ v n b r t (centred ρ v n b s r X) ∧
    (∀ a : ℝ, centred ρ v n b s t (fun x => X x + a) = fun y => centred ρ v n b s t X y + a) ∧
    ∀ y : ℤ, X y ≤ run ρ n b s X r y ∧ run ρ n b s X r y ≤ run ρ n b s X t y

/-- A box contains the stay at y, so the restricted maximum is attained and at least X(y). With
no exit the restriction changes nothing. -/
def BoxMaxima : Prop :=
  ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ n : Counts, good n → ∀ (b : Bits) (X : Profile ℝ) (s : Time)
    (y : ℤ) (r : ℝ), 0 ≤ r →
    (∀ k : Cut, IsGreatest (totals ρ n b s y X (Near k y r)) (boxed ρ k y r n b s X) ∧
      X y ≤ boxed ρ k y r n b s X ∧ boxed ρ k y r n b s X ≤ run ρ n b 0 X s y ∧
      (¬exits ρ k y r n b s X → boxed ρ k y r n b s X = run ρ n b 0 X s y)) ∧
    boxed ρ .path y r n b s X ≤ boxed ρ .start y r n b s X ∧
    (exits ρ .start y r n b s X → exits ρ .path y r n b s X)

/-- A winning path that leaves the box is at a site z just outside at some time τ, and the
maximum splits there. -/
def ExitSite : Prop :=
  ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ n : Counts, good n → ∀ (b : Bits) (X : Profile ℝ) (s : Time)
    (y : ℤ) (r : ℝ), 0 ≤ r → exits ρ .path y r n b s X →
    ∃ (z : ℤ) (τ : Time) (a : ℝ), τ ≤ s ∧ r < distance z y ∧ distance z y ≤ r + 1 ∧
      best ρ n b τ s z y = ↑a ∧ run ρ n b 0 X s y = run ρ n b 0 X τ z + a

/-- One measurable function returns the confined gain from any record that agrees with the
counts, the bits and the increments of X inside the box. Nothing is asked outside, and the
record itself need not be good. -/
def BoxReader : Prop :=
  ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ (s : Time) (y : ℤ) (r : ℝ), 0 ≤ r →
    ∃ R : (Counts × Bits) × Profile ℝ → ℝ, Measurable R ∧
      ∀ (n : Counts) (b : Bits) (X : Profile ℝ) (w : (Counts × Bits) × Profile ℝ), good n →
        (∀ i, distance i y ≤ r → n i = w.1.1 i ∧ ∀ j, b (i, j) = w.1.2 (i, j)) →
        (∀ i, distance i y ≤ r → distance (i + 1) y ≤ r → w.2 i = X (i + 1) - X i) →
        R w = boxed ρ .path y r n b s X - X y

/-- The heights, both restrictions and both exit events agree on good counts with measurable
functions and sets on the space of all records. -/
def SlabReaders : Prop :=
  ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ (s : Time) (y : ℤ),
    (∃ R : (Counts × Bits) × Profile ℝ → ℝ, Measurable R ∧
      ∀ n b X, good n → R ((n, b), X) = run ρ n b 0 X s y) ∧
    ∀ (k : Cut) (r : ℝ), 0 ≤ r →
      (∃ R : (Counts × Bits) × Profile ℝ → ℝ, Measurable R ∧
        ∀ n b X, good n → R ((n, b), X) = boxed ρ k y r n b s X) ∧
      ∃ E : Set ((Counts × Bits) × Profile ℝ), MeasurableSet E ∧
        ∀ n b X, good n → (((n, b), X) ∈ E ↔ exits ρ k y r n b s X)

/-- The row of centred rewards into y, with a flag for the inputs that reach y. -/
def RowReader : Prop :=
  ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ (v : ℝ) (s : Time) (y : ℤ),
    ∃ g : Counts × Bits → ℤ → Bool × ℝ, Measurable g ∧
      ∀ n b, good n → ∀ i : ℤ,
        (best ρ n b 0 s i y = ⊥ → g (n, b) i = (false, 0)) ∧
        ∀ q : ℝ, best ρ n b 0 s i y = ↑q → g (n, b) i = (true, q - s * v)

/-- The bits read by the clocks after time a, in the convention of `Cell.resumeAt`. -/
def laterBits (a : Time) (n : Counts) (b : Bits) : Bits := fun p => b (p.1, n p.1 a + p.2)

def laterCounts (a : Time) (n : Counts) : Counts := fun i t => n i (a + t) - n i a

/-- A slab that starts at a is the slab from zero of the later clocks. -/
def LaterSlab : Prop :=
  ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ n : Counts, good n → ∀ (b : Bits) (a : Time),
    good (laterCounts a n) ∧
    (∀ (s t : Time) (x y : ℤ), s ≤ t →
      best ρ n b (a + s) (a + t) x y =
        best ρ (laterCounts a n) (laterBits a n b) s t x y) ∧
    ∀ (X : Profile ℝ) (t : Time),
      run ρ n b a X (a + t) = run ρ (laterCounts a n) (laterBits a n b) 0 X t

/-- At reward zero these are the objects of the one-cell argument. -/
def SlabRecovery : Prop :=
  ∀ (n : Counts) (b : Bits) (s : Time) (y : ℤ) (X : Profile ℝ),
    run 0 n b 0 X s y = height n b s y X ∧
    ∀ (k : Cut) (r : ℝ), boxed 0 k y r n b s X = limited k y r n b s X ∧
      (exits 0 k y r n b s X ↔ missed k y r n b s X)

/-- Unit W0. The square is ρ = 1 and the bar ρ = 3/4, both with all bits true. -/
def SlabPaths : Prop :=
  SlabEvolution ∧ BoxMaxima ∧ ExitSite ∧ BoxReader ∧ SlabReaders ∧ RowReader ∧ LaterSlab ∧
    SlabRecovery

end TetrominoDeposition.Sh
