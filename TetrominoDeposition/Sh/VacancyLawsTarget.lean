/-
Le Chen. T:sh-order, X1b. Price and meeting identities for square anchors. Book, Chapter
20. Statement only.
-/
module

public import TetrominoDeposition.Sh.VacancyTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace TetrominoDeposition.Sh

open Graphical Shells Anchor Exchange

universe u

namespace Vacancy

/-- Real backward age, measured from physical T. -/
def atAge (n : Counts) (T : Time) (A B : Sources) (s : ℝ) : Rows :=
  rows n T A B (face T s.toNNReal)

def X (n : Counts) (T : Time) (A B : Sources) (o : Cut) : ℝ :=
  weight n T A B o.1.toNNReal o.2

/-- Each optimizer is chosen separately over the full horizon. -/
def rightPair (n : Counts) (T : Time) (A B : Sources) (p q : History) : Prop :=
  extreme n A (pre T) (post 0) true p ∧ extreme n B (pre T) (post 0) true q

def meets (n : Counts) (T : Time) (A B : Sources) : Prop :=
  ∃ p q, rightPair n T A B p q ∧ ∃ c, p.MeetsAt q none c

def mergeAt (p q : History) (t : Time) (z : ℤ) : Prop :=
  p.site (pre t) = z ∧ q.site (pre t) = z + 1 ∧ p.site (post t) = q.site (post t)

/-- There is one actual merging launch if the rightmost paths meet.
Physical T is allowed here. It is null for deterministic horizons. -/
def FirstMerger : Prop :=
  ∀ n : Counts, good n → ∀ T : Time, 0 < T → ∀ A B : Sources, Separated A B →
    ∀ p q, rightPair n T A B p q →
    (meets n T A B ↔ ∃! r : Time × ℤ × ℤ,
      r.1 ∈ Ioc 0 T ∧ ring n r.2.2 r.1 ∧ (r.2.2 = r.2.1 ∨ r.2.2 = r.2.1 + 1) ∧
      mergeAt p q r.1 r.2.1)

/-- At a nonempty instant the test is set to false. At a fresh instant
both paths are optimized anew in the field with the one extra departure. -/
def test (n : Counts) (T : Time) (A B : Sources) (o : Cut) (j : ℤ) : Prop :=
  let t := T - o.1.toNNReal
  o.1 ∈ Ioo 0 (T : ℝ) ∧ (∀ i, ¬ ring n i t) ∧
    ∃ p q, rightPair (Ages.Insert.addRing j t n) T A B p q ∧ mergeAt p q t o.2

def Y (n : Counts) (T : Time) (A B : Sources) (o : Cut) : ℝ :=
  (if test n T A B o o.2 then 1 else 0) +
  (if test n T A B o (o.2 + 1) then 1 else 0)

/-- A version on the whole product, correct on good counts simultaneously
at every valid age and every price. No measurability of good is assumed. -/
def Version (T : Time) (f : Counts → ℝ → ℝ → ℝ) : Prop :=
  ∃ g : Counts × ℝ × ℝ → ℝ, Measurable g ∧
    ∀ n, good n → ∀ s ∈ Icc 0 (T : ℝ), ∀ b, g (n,s,b) = f n s b

/-- Vacancies and values are read separately since offers can be negative. -/
def ScoreVersion (T : Time) (f : Counts → ℝ → ℝ → WithBot ℝ) : Prop :=
  Version T (fun n s b => if f n s b = ⊥ then 1 else 0) ∧
  Version T (fun n s b => (f n s b).unbotD 0)

def suffixSum (D : Rows) (b : ℝ) := ∑' i, (last D b i - base D b)
def prefixSum (D : Rows) (b : ℝ) := ∑' i, (first D b i - base D b)
def gainSum (D : Rows) (b : ℝ) := ∑' z, gain D z b

def Joint (T : Time) (A B : Sources) : Prop :=
  let D := fun n s => atAge n T A B s
  (∀ i : ℤ,
    ScoreVersion T (fun n s _ => (D n s).A i) ∧
    ScoreVersion T (fun n s _ => (D n s).B i) ∧
    ScoreVersion T (fun n s _ => (D n s).H i) ∧
    ScoreVersion T (fun n s b => hat (D n s) b i) ∧
    Version T (fun n s b => first (D n s) b i) ∧
    Version T (fun n s b => last (D n s) b i) ∧
    Version T (fun n s b => gain (D n s) i b) ∧
    Version T (fun n s _ => X n T A B (s,i)) ∧
    Version T (fun n s _ => Y n T A B (s,i))) ∧
  Version T (fun n s => base (D n s)) ∧
  Version T (fun n s => suffixSum (D n s)) ∧
  Version T (fun n s => prefixSum (D n s)) ∧
  Version T (fun n s => generator (D n s)) ∧
  Version T (fun n s => gainSum (D n s))

variable {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts)
  (T : Time) (A B : Sources)

def meanBase (s b : ℝ) : ℝ := ∫ ω, base (atAge (N ω) T A B s) b ∂P

def integralOn (F : Rows → ℝ → ℝ) (a d b : ℝ) : ℝ :=
  ∫ s in Ioo a d, ∫ ω, F (atAge (N ω) T A B s) b ∂P

/-- Both signed sums and the paired sum have finite absolute integrals
on bounded price intervals. -/
def LocalIntegral (F : Rows → ℝ → ℝ) : Prop :=
  let μ := (volume.restrict (Ioo 0 (T : ℝ))).prod P
  (∀ᵐ b : ℝ, Integrable (fun q => F (atAge (N q.2) T A B q.1) b) μ) ∧
  ∀ l r : ℝ, Integrable (fun q => F (atAge (N q.2.2) T A B q.2.1) q.1)
    ((volume.restrict (Icc l r)).prod μ)

/-- The price-null set is common to all age subintervals. -/
def AgeLaw : Prop :=
  let g := meanBase P N T A B
  let I := integralOn P N T A B
  (∀ s ∈ Icc 0 (T : ℝ),
    (∀ b : ℝ, Integrable (fun ω => base (atAge (N ω) T A B s) b) P) ∧
    ∀ l r : ℝ, IntegrableOn (g s) (Icc l r)) ∧
  LocalIntegral P N T A B suffixSum ∧ LocalIntegral P N T A B prefixSum ∧
  LocalIntegral P N T A B generator ∧ LocalIntegral P N T A B gainSum ∧
  (∀ᵐ b : ℝ, ∀ a d : ℝ, 0 ≤ a → a ≤ d → d ≤ (T : ℝ) →
    g a b - g d b = I generator a d b ∧ I generator a d b = I gainSum a d b) ∧
  ∀ a d : ℝ, 0 ≤ a → a ≤ d → d ≤ (T : ℝ) → ∀ l r : ℝ,
    (∫ b in Icc l r, g a b - g d b) = (∫ b in Icc l r, I generator a d b) ∧
    (∫ b in Icc l r, I generator a d b) = ∫ b in Icc l r, I gainSum a d b

def mass (F : Counts → Time → Sources → Sources → Cut → ℝ) : ℝ :=
  ∫ o, ∫ ω, F (N ω) T A B o ∂P ∂cuts 1 T

def PriceLaw : Prop :=
  let D := fun ω => delta (N ω) T A B
  let D' := fun ω => delta (N ω) T (left A) B
  MemLp D 2 P ∧ MemLp D' 2 P ∧ (∫ ω, D' ω ∂P) = (∫ ω, D ω ∂P) ∧
  Integrable (fun q => X (N q.2) T A B q.1) ((cuts 1 T).prod P) ∧
  mass P N T A B X = ((∫ ω, (D' ω)^2 ∂P) - ∫ ω, (D ω)^2 ∂P) / 2

def MeetingLaw : Prop :=
  NullMeasurableSet {ω | meets (N ω) T A B} P ∧
  Integrable (fun q => Y (N q.2) T A B q.1) ((cuts 1 T).prod P) ∧
  mass P N T A B Y = P.real {ω | meets (N ω) T A B}

/-- The two possible anchors for column i, with zero offers. -/
def pair (i : ℤ) : Sources :=
  ⟨2, by decide, fun k => i - 1 + (k.val : ℤ), fun _ => 0⟩

def column (n : Counts) (t : Time) (i : ℤ) : ℝ :=
  ((flow raise n (fun _ => (10, false)) 0 0 t i : ℕ) : ℝ)

def gap (n : Counts) (t : Time) (i : ℤ) : ℝ := column n t 0 - column n t i

def physical (i : ℤ) : ℝ := (∫ ω, (gap (N ω) T i)^2 ∂P) / 2

def PhysicalLaw : Prop :=
  ∀ i : ℤ, 2 ≤ i →
    let A₀ := pair 0
    let Bᵢ := pair i
    (∀ᵐ ω ∂P, delta (N ω) T A₀ Bᵢ = gap (N ω) T i / 2) ∧
    IdentDistrib (fun ω => delta (N ω) T (left A₀) Bᵢ)
      (fun ω => gap (N ω) T (i+1) / 2) P P ∧
    MemLp (fun ω => gap (N ω) T i) 2 P ∧
    mass P N T A₀ Bᵢ X = (physical P N T (i+1) - physical P N T i) / 4

end Vacancy

open Vacancy

def AnchorVacancyLaws : Prop :=
  FirstMerger ∧
  (∀ T : Time, 0 < T → ∀ A B : Sources, Separated A B →
    Joint T A B ∧ ∀ n, good n → ∀ o : Cut, o.1 ∈ Ioo 0 (T : ℝ) →
      0 ≤ X n T A B o ∧ 0 ≤ Y n T A B o ∧ Y n T A B o ≤ 2) ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ T : Time, 0 < T →
    PhysicalLaw P N T ∧ ∀ A B : Sources, Separated A B →
      AgeLaw P N T A B ∧ PriceLaw P N T A B ∧ MeetingLaw P N T A B

end TetrominoDeposition.Sh
