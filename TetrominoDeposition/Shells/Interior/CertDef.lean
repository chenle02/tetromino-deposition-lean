/-
Le Chen. Sound disjoint certificates for finite boxes and for simultaneous spacing. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Transfers
public import TetrominoDeposition.Shells.Interior.GridDef
public import Mathlib.Data.Int.Interval

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

abbrev BandCert (n : ℕ) (J : Finset ℤ) :=
  Cell.Certificate (fun _ : GridCoord n J => Bool)

def certBox (n : ℕ) : Finset ℤ := Finset.Icc (-(n:ℤ)) (n:ℤ)

def boxCert (v a b d : ℝ) (n : ℕ) (J : Finset ℤ) (c : BandCert n J) : Prop :=
  ∀ X, RegularAxis X → GridExact a b n J X → Cell.Accepts true c (grid a b n J X) →
    ∃ p, BoxCrossing v a b d (J : Set ℤ) X p

def manyCert (v a b d : ℝ) (k n : ℕ) (J : Finset ℤ) : Set (Fin k → BandCert n J) :=
  {c | Cell.Separate c ∧ ∀ i, boxCert v a b d n J (c i)}

def pairCert (v a b r d w : ℝ) (n : ℕ) (J : Finset ℤ) : Set (Fin 2 → BandCert n J) :=
  {c | Cell.Separate c ∧ ∀ X Y, RegularAxis X → RegularAxis Y →
    GridExact a b n J X → GridExact a b n J Y →
    Cell.Accepts true (c 0) (grid a b n J X) → Cell.Accepts true (c 1) (grid a b n J Y) →
    ∃ p q, Spaced v a b r d w X Y p q}

end TetrominoDeposition.Shells.Interior
