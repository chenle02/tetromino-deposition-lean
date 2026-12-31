/-
Le Chen. T:sh-order. Applying the scalar recursion to every marked test. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Expect
public import TetrominoDeposition.Sh.Contacts.AbsorbInduct

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

universe u

/-- All data after the constants, excluding the allowance. -/
structure Sample where
  Ω : Type u
  space : MeasurableSpace Ω
  P : Measure Ω
  prob : IsProbabilityMeasure P
  N : Ω → Counts
  hc : Clocks P N
  t : Time
  ht : 0 < t
  A : Sources
  B : Sources
  sep : Separated A B

attribute [local instance] Sample.space Sample.prob

def Sample.M (X : Sample) : ℕ → ℝ → ℝ≥0∞ :=
  moment X.P X.N X.t X.A X.B

/-- The cutoffs and polynomial in the recursion are chosen before the sample.
Only the direct counting bound carries the particular duration. -/
lemma of_recurrence (hp : PathMaxima) (hs : ScoreMaxima)
    (step : ∀ j : ℕ, 1 ≤ j → ∃ ρcap : ℝ, 0 < ρcap ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < ρcap → ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      ∀ ω : ℝ, 0 < ω → ω < lam / 4 →
      ∃ K A D c H : ℝ, 1 ≤ K ∧ 0 < A ∧ 0 < D ∧ 0 < c ∧ 1 ≤ H ∧
      ∀ (X : Sample.{u}) (x : ℝ), H ≤ x →
        X.M j x ≤ ENNReal.ofReal (K * (1 + x)^K * Real.exp (K * x ^ (1 - lam))) *
          X.M (j - 1) (K * x ^ (1 + ρ)) + Cell.FixedCount.tail (X.M j) A D c (1 - ω) x) :
    AnchorContacts.{u} := by
  have hzero : ∀ (X : Sample.{u}) (h : ℝ), 1 ≤ h → X.M 0 h = 1 :=
    fun X h _ => moment_zero (P := X.P) (N := X.N) X.t X.A X.B h
  have hmono : ∀ (X : Sample.{u}) (j : ℕ), Monotone (X.M j) :=
    fun X j => moment_mono X.P X.N X.t X.A X.B j
  have hcap : ∀ X : Sample.{u}, ∃ t : ℝ, 0 ≤ t ∧ ∀ (j : ℕ) (x : ℝ), 1 ≤ x →
      X.M j x ≤ ENNReal.ofReal ((2 * x + 1) * t) ^ j := by
    intro X
    exact ⟨X.t, X.t.coe_nonneg, fun j _ hx =>
      moment_bound hp hs X.hc X.t X.sep j (zero_le_one.trans hx)⟩
  intro j _
  obtain ⟨η,C,hη,he,hC,h⟩ := Absorb.all_orders Sample.M hzero hmono hcap step j
  refine ⟨η,C,hη,he,zero_lt_one.trans_le hC,?_⟩
  intro Ω m P hP N hc t ht A B hAB x hx
  exact ⟨contact_null hp hs hc t A B x, contactTime_ae hp hs hc t A B x,
    h ⟨Ω,m,P,hP,N,hc,t,ht,A,B,hAB⟩ x hx⟩

end TetrominoDeposition.Sh.Contacts
