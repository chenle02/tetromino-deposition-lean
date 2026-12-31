/-
Le Chen. Meetings and separation at many radii around a cut with weight. Book, Chapter 16
(P:tt-many), with the scales. Statement only.
-/
module

public import TetrominoDeposition.Exchange.WindowsDefs
public import TetrominoDeposition.Exchange.WitnessTarget
public import TetrominoDeposition.Shells.Variables.Target
public import TetrominoDeposition.Shells.Interior.Cylinder
public import TetrominoDeposition.Shells.Count.Bound
public import TetrominoDeposition.Cell.FilmSpeed

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

open Graphical (Counts)
open Shells
open Shells.Variables (Scales)

namespace System

variable (s : System)

/-- An ordinary path of the class J, of slack at most e, within K of the cut
at every layer up to time distance T. -/
def Tame (J : Bool) (e T K : ℝ) (p : History) : Prop :=
  ∃ c : ℝ, s.Runs none J p c ∧ s.best J - e ≤ c + p.reward ∧
    ∀ a, p.On none a → |time a| ≤ T → |(p.site a : ℝ)| ≤ K

/-- P:tt-many at one radius r with space unit W and cost unit b, for each
class. Two tame paths of slack ξ b meet in every interval of length r/16 in
[-4r,4r]. Two of slack ξ' b are within w₀ W/10 of each other at the cut. -/
def MeetsMany (r W b D₀ ξ ξ' w₀ : ℝ) : Prop :=
  ∀ (J : Bool) (p q : History),
    (s.Tame J (ξ*b) (8*r) (D₀*W) p → s.Tame J (ξ*b) (8*r) (D₀*W) q →
      Interior.MeetIn (-(4*r)) (8*r) (r/16) p q) ∧
    (s.Tame J (ξ'*b) (8*r) (D₀*W) p → s.Tame J (ξ'*b) (8*r) (D₀*W) q →
      ∀ a, p.On none a → q.On none a → time a = 0 →
        |(p.site a : ℝ) - q.site a| ≤ w₀*W/10)

end System

open scoped Classical in
/-- P:tt-many, from the shell estimates S1 and the interior S4 (H13), the count
of meetings S7 (H14) and the paths of X04 with their power b. S1 is used on the
clock space of films, where a map that keeps the law keeps the good set of S1 up to a
null set: the proof moves the origin and puts new clocks in a box. The tolerance ξ
comes before w₀, and ξ' ≤ ξ after it. For the chosen constants one event E of
the clocks is discarded, and one measurable set Z of pairs that is null at almost
every cut off E. Outside both, at every bulk cut with weight, all dyadic radii
except a fraction ε have the meetings and the separation. -/
def ManySupply.{u} : Prop :=
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let h := Cell.stored N B
      let f := Prod.map h h
      let Q := P.map h
      let v := Cell.velocity P N (Cell.marks ∘ B)
      ∀ S : Scales, S.Physical v →
        (∀ (ρ : Measure Cell.Chord.Film) [IsProbabilityMeasure ρ],
          MarkedClocks α ρ Cell.Chord.frames Cell.Chord.flags →
          ∀ d e p : ℝ, 0 < d → d < e → e < p → Variables.Conclusion ρ
            (Cell.stored Cell.Chord.frames Cell.Chord.flags) S (v 0) d e p) →
        Interior.Inside (Q.prod Q) S →
        Count.Estimate.{u} (P.prod P) f (Q.prod Q) S (v 0) →
        ∀ (b ρ ζ g η : ℝ) (good : Set Ω), 0 < b →
          0 < ρ → ρ < 1/2 → 0 < ζ → ζ ≤ ρ → 0 < η → η ≤ S.a → η ≤ 1 - 2*S.b →
          0 ≤ g → g ≤ η*ρ/16 → g ≤ η*ζ/8 → GoodSet P N B ζ good →
          let F := priceFamily N B α (fun n => S.W n) ζ g good
          (∀ J : ℝ, 0 < J → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
            ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g →
              P {ω | ¬ ∀ᵐ o ∂F.ν n, 0 < (F.sample n l).weight o ω →
                PathsAt (N ω) (B ω) (F.N n) l o (5 * Real.log (2+n) ^ b + 5)} ≤
                ENNReal.ofReal (K * (n : ℝ) ^ (-J))) →
          ∀ D₀ ε : ℝ, 1 ≤ D₀ → 0 < ε → ε < 1 → ∃ ξ : ℝ, 0 < ξ ∧
            ∀ w₀ : ℝ, 0 < w₀ → ∃ ξ' : ℝ, 0 < ξ' ∧ ξ' ≤ ξ ∧
              ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
                ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g →
                  ∃ (E : Set Ω) (Z : Set (Cut × Ω)),
                    MeasurableSet E ∧ P E ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-c)) ∧
                    MeasurableSet Z ∧ (∀ᵐ o ∂(F.ν n).restrict (bulk n (F.N n) ρ),
                      P {ω | (o,ω) ∈ Z ∧ ω ∉ E} = 0) ∧
                    ∀ ω ∉ E, ∀ o ∈ bulk n (F.N n) ρ, (o,ω) ∉ Z →
                      0 < (F.sample n l).weight o ω →
                        ∀ X, let s : System := ⟨N ω, B ω, F.N n, l, o, X⟩
                          s.Admissible →
                            let D := Variables.indices (1-ρ/2) (1-ρ/4) n
                            ((D.filter fun j => let r := Variables.radius j
                              ¬ s.MeetsMany r (S.W r) (S.B r) D₀ ξ ξ' w₀).card : ℝ) ≤
                              ε * (D.card : ℝ)

end TetrominoDeposition.Exchange
