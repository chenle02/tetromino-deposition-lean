/-
Le Chen. P:sh-chord, one strict chord, step 1: the interval of slopes. Statement only. Book,
Chapter 20, for Chapter 14 P:power-chord (margin, width, scales). The speed g need not be
even. The interval J = (-a₋, a₊) is centred by moving the tilt, so that statements on a
symmetric interval apply to x ↦ g (m + x).
-/
module

public import TetrominoDeposition.Sh.ChordTarget
public import TetrominoDeposition.Cell.ScoreEnvelopeTarget

@[expose] public section
noncomputable section

open Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Link

open Cell Cell.Chord

/-- The speed as a function of the tilt measured from m. -/
def centred (g : ℝ → ℝ) (m x : ℝ) : ℝ := g (m + x)

/-- The outward rate at the left end: minus the right derivative of v at -a. -/
def mirrorRate (v : ℝ → ℝ) (a : ℝ) : ℝ := leftRate (fun x => v (-x)) a

/-- Slopes on [-a,a] have size at most ν, and the rate grows quadratically beyond both ends. -/
structure Margin (v : ℝ → ℝ) (a ν c : ℝ) : Prop where
  right : leftRate v a ≤ ν
  left : mirrorRate v a ≤ ν
  right_grows : ∀ h ∈ Ioc (0:ℝ) 1, leftRate v a + c*h^2 ≤ leftRate v (a+h)
  left_grows : ∀ h ∈ Ioc (0:ℝ) 1, mirrorRate v a + c*h^2 ≤ mirrorRate v (a+h)

/-- The two ends of J. The constants depend only on D, z and ω. Zero tilt stays at a distance
at least ω z / 16 from both ends. -/
def SlopeMargin : Prop :=
  ∀ D z ω : ℝ, 0 ≤ D → ∃ A c : ℝ, 0 < c ∧ ∀ g : ℝ → ℝ, ConvexOn ℝ univ g →
    (∀ u u' : ℝ, |g u - g u'| ≤ |u - u'|) → 0 ≤ g 0 → g 0 ≤ D → (∀ u : ℝ, |u| - D ≤ g u) →
    ChordSecants g z ω →
      ∃ m a : ℝ, |m| + ω*z/16 ≤ a ∧ a ≤ A ∧ Margin (centred g m) a (1-ω/2) c

/-- The interval of displacements and its width, for any convex v with slopes of size at most ν. -/
def SlopeWidth : Prop :=
  ∀ v : ℝ → ℝ, ConvexOn ℝ univ v → ∀ a w ν : ℝ, 0 < a → |w| < a →
    leftRate v a ≤ ν → mirrorRate v a ≤ ν →
      let W := fun s e => width v a s w e
      ∀ s e : ℝ, 0 < s → 0 < e →
        let S := allowed v a s w e
        S = Icc (sInf S) (sSup S) ∧
        (∀ X ∈ S, |X| ≤ ν*s + e/edgeDist a w) ∧
        e/a ≤ W s e ∧ W s e ≤ 2*ν*s + 2*e/edgeDist a w ∧
        (∀ k : ℝ, 0 < k → W (k*s) (k*e) = k*W s e) ∧
        (∀ t d : ℝ, s ≤ t → e ≤ d → W s e ≤ W t d) ∧
        ConcaveOn ℝ (Ioi 0) (W s)

/-- `Cell.ScaleRatios` without evenness. -/
def SlopeScales : Prop :=
  ∀ P : TailParameters, P.Valid → ∀ v : ℝ → ℝ, ConvexOn ℝ univ v →
    ∀ a w : ℝ, 0 < a → |w| < a →
    let B := envelope P v a w
    let S := heightScale P v a w
    let W := widthScale P v a w
    ∀ s r : ℝ, 1 ≤ s → 1 ≤ r →
      (∀ x k : ℝ, 0 < x → 1 ≤ k →
        1 ≤ B s x ∧ B s x ≤ B s (k*x) ∧ B s (k*x) ≤ k^P.ε * B s x) ∧
      1 ≤ S s r ∧ S s r = r*B s (S s r) ∧
      (∀ x : ℝ, 0 < x → x = r*B s x → x = S s r) ∧
      0 < W s r ∧
      (∀ k : ℝ, 1 ≤ k →
        k*S s r ≤ S s (k*r) ∧ S s (k*r) ≤ k^(1/(1-P.ε))*S s r) ∧
      (∀ T : ℝ, s ≤ T →
        (s/T)^((1:ℝ)/2+P.δ+P.ε) ≤ S s r/S T r ∧
        S s r/S T r ≤ (s/T)^((1:ℝ)/2-P.δ) ∧
        s/T ≤ W s r/W T r ∧ W s r/W T r ≤ S s r/S T r) ∧
      ∀ k q : ℝ, 1 ≤ k → 0 < q →
        (B s (k*S s r)/(k*S s r))^q ≤ r^(-q)*k^(-q*(1-P.ε))

/-- **Step 1.** All three parts are deterministic. -/
def SlopeInterval : Prop := SlopeMargin ∧ SlopeWidth ∧ SlopeScales

end TetrominoDeposition.Sh.Link
