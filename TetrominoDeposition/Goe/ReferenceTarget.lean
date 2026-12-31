/- Le Chen. A hypothesis of an earlier route to T:goe-flat, statement only: a random field of
rewards on the plane, the limit of the exponential model, whose flat value is 4^(-1/3) X_GOE. Then
T:goe-flat with this input as its only hypothesis. Book, Chapter 18 (the field, agreement on
rectangles, the stationary pair, the flat value). -/
module

public import TetrominoDeposition.Goe.FlatTarget
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Goe

universe u

/-! ### Brownian motion on the whole line -/

/-- B is a two-sided Brownian motion of variance rate V, pinned at zero, with every path
continuous. -/
structure LineBrownian {S : Type*} [MeasurableSpace S] (P : Measure S) (V : ℝ≥0)
    (B : S → ℝ → ℝ) : Prop where
  measurable : Measurable B
  continuous : ∀ ω, Continuous (B ω)
  pinned : ∀ ω, B ω 0 = 0
  independent : HasIndepIncrements (fun (x : ℝ) ω => B ω x) P
  gaussian : ∀ x y : ℝ, x ≤ y →
    HasLaw (fun ω => B ω y - B ω x) (gaussianReal 0 (V * (y - x).toNNReal)) P

/-! ### The field -/

/-- K s x t y is the reward from the site x at time s to the site y at time t. -/
abbrev Field := ℝ → ℝ → ℝ → ℝ → ℝ

/-- The field on the closed time slab [a,b], and zero elsewhere. -/
def slab (a b : ℝ) (K : Field) : Field := fun s x t y => if a ≤ s ∧ t ≤ b then K s x t y else 0

/-- The step of duration h from time zero, as a function of the input and the output site. -/
def step (h : ℝ) (K : Field) : ℝ → ℝ → ℝ := fun x y => K 0 x h y

/-- The forward action, a maximum over the input site. -/
def forward (k : ℝ → ℝ → ℝ) (H : ℝ → ℝ) : ℝ → ℝ := fun y => ⨆ x, H x + k x y

/-- The reverse action, a minimum over the output site. -/
def backward (k : ℝ → ℝ → ℝ) (H : ℝ → ℝ) : ℝ → ℝ := fun x => ⨅ y, H y - k x y

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The strip bound: K is close to the parabola -(y - x)² / (t - s), at all inputs and at the
outputs in a given interval, off an event of exponentially small probability. -/
def StripBound (P : Measure Ω) (K : Ω → Field) : Prop :=
  ∃ k : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∃ C : ℝ, 0 < C ∧
    ∀ s h c u : ℝ, 0 < h → 1 ≤ u →
      P {ω | ¬ ∀ y ∈ Icc c (c + h ^ (2 / 3 : ℝ)), ∀ x : ℝ,
          |K ω s x (s + h) y + (y - x) ^ 2 / h| ≤
            ε * ((y - x) ^ 2 / h) + C * h ^ (1 / 3 : ℝ) * u ^ k}
        ≤ ENNReal.ofReal (C * Real.exp (-u))

/-- Agreement on rectangles: near up to three separated output intervals the step of duration h
agrees with independent copies of itself, one for each interval, off an event of small
probability. -/
def Agreement (P : Measure Ω) (K : Ω → Field) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ h M R : ℝ, 0 < h → h ≤ 1 → 1 ≤ M → 1 ≤ R →
    ∀ (n : ℕ) (a b : Fin n → ℝ), n ≤ 3 →
      (∀ i, a i ≤ b i ∧ b i - a i ≤ M * h ^ (2 / 3 : ℝ)) →
      (Pairwise fun i j => Disjoint
        (Icc (a i - R * h ^ (2 / 3 : ℝ)) (b i + R * h ^ (2 / 3 : ℝ)))
        (Icc (a j - R * h ^ (2 / 3 : ℝ)) (b j + R * h ^ (2 / 3 : ℝ)))) →
      ∃ (T : Type) (_ : MeasurableSpace T) (Q : Measure T) (_ : IsProbabilityMeasure Q)
        (k : T → ℝ → ℝ → ℝ) (copy : Fin n → T → ℝ → ℝ → ℝ),
        IdentDistrib k (fun ω => step h (K ω)) Q P ∧
        (∀ i, IdentDistrib (copy i) (fun ω => step h (K ω)) Q P) ∧
        iIndepFun copy Q ∧
        Q {τ | ¬ ∀ i, ∀ y ∈ Icc (a i) (b i), ∀ x : ℝ,
            |x - y| ≤ R ^ (1 / 2 : ℝ) * h ^ (2 / 3 : ℝ) → k τ x y = copy i τ x y}
          ≤ ENNReal.ofReal (C * (M + 1) * Real.exp (-(c * R ^ c)))

/-- The stationary pair: a Brownian input of rate two with its forward output has the law of the
reverse output of a Brownian profile with that profile. Both pairs are taken up to a common
constant, by setting the input to zero at zero. -/
def StationaryPair (P : Measure Ω) (K : Ω → Field) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (B : S → ℝ → ℝ), LineBrownian Q 2 B →
    IdentDistrib
      (fun p : Ω × S => (B p.2, forward (step h (K p.1)) (B p.2)))
      (fun p : Ω × S =>
        let H := backward (step h (K p.1)) (B p.2)
        ((fun x => H x - H 0), fun y => B p.2 y - H 0))
      (P.prod Q) (P.prod Q)

/-- The properties of the field used in the proof of T:goe-flat, without its flat value. -/
structure ReferenceField (P : Measure Ω) (K : Ω → Field) : Prop where
  measurable : Measurable K
  /-- Only s < t matters. -/
  off : ∀ ω s x t y, t ≤ s → K ω s x t y = 0
  continuous : ∀ ω, ContinuousOn (fun p : (ℝ × ℝ) × ℝ × ℝ => K ω p.1.1 p.1.2 p.2.1 p.2.2)
    {p | p.1.1 < p.2.1}
  translation : ∀ a b : ℝ, IdentDistrib (fun ω s x t y => K ω (s + a) (x + b) (t + a) (y + b)) K P P
  slabs : ∀ (n : ℕ) (r : Fin (n + 1) → ℝ), Monotone r →
    iIndepFun (fun (i : Fin n) ω => slab (r i.castSucc) (r i.succ) (K ω)) P
  composition : ∀ s r t : ℝ, s < r → r < t → ∀ᵐ ω ∂P, ∀ x y : ℝ,
    IsGreatest (range fun w => K ω s x r w + K ω r w t y) (K ω s x t y)
  transpose : ∀ h : ℝ, 0 < h →
    IdentDistrib (fun ω x y => step h (K ω) y x) (fun ω => step h (K ω)) P P
  strip : StripBound P K
  agreement : Agreement P K
  pair : StationaryPair P K

/-! ### The named input -/

/-- **The reference law.** Some field with these properties has, from the flat start and after
one unit of time, the value 4^(-1/3) X at zero, where X has law ρ. -/
def ReferenceLaw (ρ : Measure ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (K : Ω → Field), ReferenceField P K ∧
    IdentDistrib (fun ω => forward (step 1 (K ω)) (fun _ => 0) 0)
      (fun x : ℝ => (4 : ℝ) ^ (-(1 / 3) : ℝ) * x) P ρ

/-- **A hypothesis of an earlier route to T:goe-flat.** The law of X_GOE exists and is a reference
law. The final proof, `Goe.flatLawAndVariance`, does not use it. -/
def ReferenceInput : Prop :=
  ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ IsGoeLaw ρ ∧ ReferenceLaw ρ

/-- **T:goe-flat, conditional form.** `ReferenceInput` gives the theorem. -/
def FlatFromReference : Prop := ReferenceInput → FlatLawTarget.{u}

end TetrominoDeposition.Goe
