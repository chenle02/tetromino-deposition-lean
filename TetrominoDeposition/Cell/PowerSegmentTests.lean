/-
Le Chen. L:power-segment, the depth and straight tests at scale r (Chapter 15): one local test
on the word of a box, what a field outside it satisfies, and its probability.
-/
module

public import TetrominoDeposition.Cell.PowerSegmentStraight
public import TetrominoDeposition.Cell.ComparisonLaw
public import TetrominoDeposition.Cell.LocalTests

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Cell

open Graphical Competition SpatialTest

universe v

namespace Traced

/-- The score of slope u read from a word, with the line removed at y. -/
def wordScore (W : List Letter) (u : ℝ) (y : ℤ) : ℝ := W.foldr readRow (initialLine u) y - u * y

/-- A failure read from the word of the last r units near i: a deep search, a
low flat score, or a high score at slope h or −h. -/
def StraightBad (i : ℤ) (k : ℕ) (h lo hi : ℝ) (W : List Letter) : Prop :=
  deep k i W ∨ wordScore W 0 i < lo ∨ hi < wordScore W h i ∨ hi < wordScore W (-h) i

/-- The test of the fields whose word fails. -/
def straightTest (t r : Time) (i : ℤ) (k : ℕ) (h lo hi : ℝ) (A : Tag → Set Time) :
    Set ClockField :=
  {x | StraightBad i k h lo hi
    (boxLetters (t-r) t (Finset.Icc (i - 4*k) (i + 4*k)) (region A x))}

theorem straightTest_local (t r : Time) (i : ℤ) (k : ℕ) (h lo hi : ℝ) (A : Tag → Set Time) :
    IsLocal A (straightTest t r i k h lo hi A) :=
  words_local A (t-r) t (Finset.Icc (i - 4*k) (i + 4*k)) (t-r) t (Finset.Icc (i - 4*k) (i + 4*k))
    fun W _ => StraightBad i k h lo hi W

variable {n : Counts} {b : Bits} {t r : Time} {i : ℤ} {k : ℕ} {h lo hi : ℝ}
  {A : Tag → Set Time}

/-- What a failing word means for the realization. -/
theorem straight_reads (hn : good n)
    (hA : ∀ p : Tag, p.1 ∈ Finset.Icc (i - 4*k) (i + 4*k) → Ioc (t-r) t ⊆ A p)
    (hx : fieldOf n b ∈ straightTest t r i k h lo hi A) :
    chain n (t-r) k i (Ioc (t-r) t) ∨
      flow realStep n (marks b) (t-r) (initialLine 0) t i < lo ∨
      hi < flow realStep n (marks b) (t-r) (initialLine h) t i - h * i ∨
      hi < flow realStep n (marks b) (t-r) (initialLine (-h)) t i - (-h) * i := by
  have hst : t - r ≤ t := tsub_le_self
  obtain ⟨L, h₁, _⟩ := schedule_exists hn.1 (t-r) t (Finset.Icc (i - 4*k) (i + 4*k))
  have hx' : StraightBad i k h lo hi
      (boxLetters (t-r) t (Finset.Icc (i - 4*k) (i + 4*k)) (region A (fieldOf n b))) := hx
  rw [word_read hn.1 b hst hA h₁] at hx'
  by_cases hc : chain n (t-r) k i (Ioc (t-r) t)
  · exact .inl hc
  refine .inr ?_
  have e : ∀ u : ℝ, wordScore (Competition.letters b L) u i =
      flow realStep n (marks b) (t-r) (initialLine u) t i - u * i := fun u => by
    rw [wordScore, ← flow_word hn hst b h₁ (Finset.Subset.refl _) hc]
  rcases hx' with g | g | g | g
  · exact absurd ((depth_word hn.1 b h₁ (Finset.Subset.refl _)).2 g) hc
  · rw [e 0] at g
    exact .inl (by simpa using g)
  · rw [e h] at g
    exact .inr (.inl g)
  · rw [e (-h)] at g
    exact .inr (.inr g)

/-- Conversely, each of the four failures puts the field in the test. -/
theorem straight_covers (hn : good n)
    (hA : ∀ p : Tag, p.1 ∈ Finset.Icc (i - 4*k) (i + 4*k) → Ioc (t-r) t ⊆ A p)
    (hbad : chain n (t-r) k i (Ioc (t-r) t) ∨
      flow realStep n (marks b) (t-r) (initialLine 0) t i < lo ∨
      hi < flow realStep n (marks b) (t-r) (initialLine h) t i - h * i ∨
      hi < flow realStep n (marks b) (t-r) (initialLine (-h)) t i - (-h) * i) :
    fieldOf n b ∈ straightTest t r i k h lo hi A := by
  have hst : t - r ≤ t := tsub_le_self
  obtain ⟨L, h₁, _⟩ := schedule_exists hn.1 (t-r) t (Finset.Icc (i - 4*k) (i + 4*k))
  change StraightBad i k h lo hi
    (boxLetters (t-r) t (Finset.Icc (i - 4*k) (i + 4*k)) (region A (fieldOf n b)))
  rw [word_read hn.1 b hst hA h₁]
  by_cases hc : chain n (t-r) k i (Ioc (t-r) t)
  · exact .inl ((depth_word hn.1 b h₁ (Finset.Subset.refl _)).1 hc)
  have e : ∀ u : ℝ, wordScore (Competition.letters b L) u i =
      flow realStep n (marks b) (t-r) (initialLine u) t i - u * i := fun u => by
    rw [wordScore, ← flow_word hn hst b h₁ (Finset.Subset.refl _) hc]
  rcases hbad with g | g | g | g
  · exact absurd g hc
  · refine .inr (.inl ?_)
    rw [e 0]
    simpa using g
  · exact .inr (.inr (.inl (by rw [e h]; exact g)))
  · exact .inr (.inr (.inr (by rw [e (-h)]; exact g)))

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {κ ε : ℝ}

/-- The probability of the test. The means are within ε r / 2 below the
speeds times r, and the speeds at ± h are at most κ above the flat one. -/
theorem straight_prob (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) (hrt : r ≤ t)
    (hk : 73 * (r:ℝ) ≤ k) (hr : 0 < (r:ℝ)) (hh : |h| ≤ 1/2) (hε : 0 ≤ ε)
    (hA : ∀ p : Tag, p.1 ∈ Finset.Icc (i - 4*k) (i + 4*k) → Ioc (t-r) t ⊆ A p)
    (m₁ : ∀ u ∈ ({0, h, -h} : Finset ℝ),
      0 ≤ r * velocity P N (marks ∘ B) u - ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 r ω ∂P ∧
      r * velocity P N (marks ∘ B) u - ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 r ω ∂P ≤
        ε * r / 2)
    (hκ : ∀ u ∈ ({h, -h} : Finset ℝ),
      velocity P N (marks ∘ B) u ≤ velocity P N (marks ∘ B) 0 + κ) :
    P.real {ω | fieldOf (N ω) (B ω) ∈ straightTest t r i k h
      (velocity P N (marks ∘ B) 0 * r - ε * r) (r * (velocity P N (marks ∘ B) 0 + κ + ε)) A} ≤
      Real.exp (-(r:ℝ)) + 3 * (2 * Real.exp
        (-(min ((ε * r / 2)^2 / (1 + (r:ℝ))) (ε * r / 2)) / (4 * (gainBound α (1/2))^2))) := by
  classical
  have hst : t - r ≤ t := tsub_le_self
  have hd : t - (t - r) = r := tsub_tsub_cancel_of_le hrt
  let v := velocity P N (marks ∘ B)
  let ρ := ε * r / 2
  have hρ : 0 ≤ ρ := by positivity
  let D : Set Ω := {ω | chain (N ω) (t-r) k i (Ioc (t-r) t)}
  let R : ℝ → Set Ω := fun u => {ω | ρ ≤
    |lineScore (N ω) (marks (B ω)) i ⟨(t-r,t),hst⟩ .output u -
      ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 r ω ∂P|}
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | fieldOf (N ω) (B ω) ∈ straightTest t r i k h
      (v 0 * r - ε * r) (r * (v 0 + κ + ε)) A} → ω ∈ D ∪ (R 0 ∪ (R h ∪ R (-h))) := by
    filter_upwards [(depth_and_good hc.1).2] with ω hn hE
    have hs : ∀ u : ℝ, flow realStep (N ω) (marks (B ω)) (t-r) (initialLine u) t i - u * i =
        lineScore (N ω) (marks (B ω)) i ⟨(t-r,t),hst⟩ .output u :=
      fun u => run_score hn (marks (B ω)) hst i u
    rcases straight_reads hn hA hE with g | g | g | g
    · exact .inl g
    · refine .inr (.inl ?_)
      have e := hs 0
      rw [zero_mul, sub_zero] at e
      rw [e] at g
      have b := m₁ 0 (by simp)
      change ρ ≤ |_ - _|
      refine le_trans ?_ (neg_le_abs _)
      simp only [ρ]
      nlinarith
    · refine .inr (.inr (.inl ?_))
      rw [hs h] at g
      have b := m₁ h (by simp)
      have c := hκ h (by simp)
      change ρ ≤ |_ - _|
      refine le_trans ?_ (le_abs_self _)
      have : (r:ℝ) * velocity P N (marks ∘ B) h ≤ r * (v 0 + κ) :=
        mul_le_mul_of_nonneg_left c hr.le
      simp only [ρ]
      nlinarith [mul_nonneg hε hr.le]
    · refine .inr (.inr (.inr ?_))
      rw [hs (-h)] at g
      have b := m₁ (-h) (by simp)
      have c := hκ (-h) (by simp)
      change ρ ≤ |_ - _|
      refine le_trans ?_ (le_abs_self _)
      have : (r:ℝ) * velocity P N (marks ∘ B) (-h) ≤ r * (v 0 + κ) :=
        mul_le_mul_of_nonneg_left c hr.le
      simp only [ρ]
      nlinarith [mul_nonneg hε hr.le]
  have dD : P.real D ≤ Real.exp (-(r:ℝ)) := by
    refine depth_tail hc hst i (T := r) ?_ hr hk
    rw [← NNReal.coe_sub hst, hd]
  have dR : ∀ u : ℝ, |u| ≤ 1/2 → P.real (R u) ≤ 2 * Real.exp
      (-(min (ρ^2 / (1 + (r:ℝ))) ρ) / (4 * (gainBound α (1/2))^2)) := by
    intro u hu
    have := window_tail hc hα hst i hu hρ
    rwa [hd] at this
  have hh' : |(-h)| ≤ 1/2 := by rwa [abs_neg]
  have h0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  refine (real_event_le hsub).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  have u₁ := measureReal_union_le (μ := P) (R 0) (R h ∪ R (-h))
  have u₂ := measureReal_union_le (μ := P) (R h) (R (-h))
  linarith [dR 0 h0, dR h hh, dR (-h) hh']

end Traced

end TetrominoDeposition.Cell
