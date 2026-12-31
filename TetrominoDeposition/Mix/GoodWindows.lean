/-
Le Chen. The parts of `PaySum` that do not use `WindowPay`: the good event, chosen before the
separation and without the vacancy, the reach of the search from site 0, and the restriction
of the words to fewer sites. Definitions only, no proofs. Book, Chapter 14 (L:power-log).
-/
module

public import TetrominoDeposition.Mix.PaySumTarget
public import TetrominoDeposition.Mix.QuietTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

universe v

/-- The letters at the K ordinary sites of a box word with K+1 labels. -/
def dropVacancy (K : ℕ) (X : List (Label (K+1))) : List (Label K) :=
  X.filterMap fun z => if z.1.val < K then some ((z.1.val : ZMod K),z.2) else none

/-- The share of irregular words among the words with a vacancy and the ordinary part x. -/
def badShare (α : unitInterval) (h : Time) (Λ r : ℝ) (K : ℕ) (x : List (Label K)) : ℝ :=
  (∑' X : List (Label (K+1)), {X | dropVacancy K X = x ∧
    ¬ RegularShape Λ r (shape X)}.indicator (wordMass α h) X) / wordMass α h x

/-- One window (s,s+h] is good for all blocks and boxes at a distance of at most R from 0. -/
def GoodWindow (α : unitInterval) (h : Time) (Λ r : ℝ) (l R : ℕ) (n : Counts) (B : Bits)
    (s : Time) : Prop :=
  (∀ d : ℤ, |d| ≤ R → ∃ m, d ≤ m ∧ m < d+l ∧
    Quiet m (windowLaunches (-(R+l:ℕ):ℤ) (2*(R+l)+2) n B s (s+h))) ∧
  ∀ (m : ℤ) (K : ℕ) [NeZero K], |m| ≤ R → 2*l ≤ K → K+2 ≤ 4*l →
    badShare α h Λ r K (windowWord (m+1) K n B s (s+h)) ≤ 1/2 ∧
    (K:ℝ)*h/2 ≤ (windowWord (m+1) K n B s (s+h)).length

/-- G: all M windows are good, for R = (M+2) l. -/
def goodEvent {Ω : Type*} (α : unitInterval) (h : Time) (Λ r : ℝ) (l M : ℕ)
    (N : Ω → Counts) (B : Ω → Bits) : Set Ω :=
  {ω | ∀ j < M, GoodWindow α h Λ r l ((M+2)*l) (N ω) (B ω) (j*h)}

/-- G fails with probability at most 1/8, with constants for all fractions. -/
def GoodProb : Prop := ∃ Λ C : ℝ, 1 ≤ Λ ∧ 1 ≤ C ∧
  ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
    ∀ (h : Time) (l M : ℕ) (r : ℝ), 1 ≤ M → 1/2 ≤ (α:ℝ)*h → (α:ℝ)*h ≤ 1 →
      C*Real.log (2+M) ≤ l → C*Real.log ((2+M)*l) ≤ r →
      P.real (goodEvent α h Λ r l M N B)ᶜ ≤ 1/8

/-- The board of the left source moves at most l sites in each window. The windows Vs are given
latest first; the last one may be the later part of a window. -/
def BoardReach : Prop := ∀ (l R : ℕ) (Vs : List (List Launch)), (Vs.length+1)*l ≤ R →
  (∀ V ∈ Vs, ∀ d : ℤ, |d| ≤ R → ∃ m, d ≤ m ∧ m < d+l ∧ Quiet m V) →
  ∀ (y : ℤ) (u b : ℝ) (c : ℤ),
    (Vs.flatten.foldl send (runPair y u b)).original.left c ≠ ⊥ → |c| ≤ Vs.length*l

/-- The packet and the fixed boxes have the same quiet sites and the same ordinary letters. -/
def SameWindow : Prop := ∀ (n : Counts), regular n → ∀ (B : Bits) (s t : Time), s ≤ t →
  ∀ (q : ℕ), let V := sliceWord (-q:ℤ) (2*q+2) n B s t
    (∀ (Q : ℕ) (m : ℤ), Q ≤ q → -(Q:ℤ) ≤ m → m < Q →
      (Quiet m V ↔ Quiet m (windowLaunches (-Q:ℤ) (2*Q+2) n B s t))) ∧
    ∀ (m : ℤ) (K : ℕ) [NeZero K], -(q:ℤ) ≤ m+1 → m+K ≤ q →
      dropVacancy K (boxPart m K V) = windowWord (m+1) K n B s t

end TetrominoDeposition.Mix
