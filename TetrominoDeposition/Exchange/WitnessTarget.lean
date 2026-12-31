/-
Le Chen. Gradients and paths at a cut of positive weight. Book, Chapter 16
(L:tt-gradients, P:tt-witness). Statement only.
-/
module

public import TetrominoDeposition.Exchange.PriceSampleDefs
public import TetrominoDeposition.Shells.Diameter.Intervals

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

open Graphical (Counts)
open Shells
open Shells.Variables (Scales)

/-- E:tt-gradients at one horizon: the free continuations H at every cut,
at sites up to C hor + 5 and at most three apart, differ by at most R. -/
def GradientsAt (n : Counts) (b : Cell.Bits) (hor C R : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < hor → ∀ x x' : ℤ, |(x : ℝ)| ≤ C*hor + 5 → |x' - x| ≤ 3 →
    let H := PriceSample.hMax n b (hor-t).toNNReal
    H x' ≤ H x + (R : WithBot ℝ) ∧ H x ≤ H x' + (R : WithBot ℝ)

/-- The paths of P:tt-witness at the cut o, one per list, through z and z+1,
in the notation of `PriceSample.countedAt`. Both prefixes are best arrivals,
both continuations are optimal, the prefixes are apart through the cut and the
slacks are at most s, stated first for the best values and then for the paths.
Some price gives the strict labels A at z and j at z+1. -/
def PathsAt (n : Counts) (b : Cell.Bits) (hor : ℝ) (l : Ordered.Offers) (o : Cut)
    (s : ℝ) : Prop :=
  let ax : Cell.AxisZ := (0, Cell.storeField (Cell.fieldOf n b))
  let r : Graphical.Time := (hor-o.1).toNNReal
  let top := Shells.before (-hor)
  let lay := Shells.before (-(hor-o.1))
  let bot := Shells.before (0 : ℝ)
  (PriceSample.priceSet n b r hor.toNNReal l o).Nonempty ∧
  PriceSample.mABot n b hor.toNNReal l ≤
    PriceSample.dA n b r hor.toNNReal l o.2 + PriceSample.hMax n b r o.2 + (s : WithBot ℝ) ∧
  PriceSample.mJBot n b hor.toNNReal l ≤
    PriceSample.dJ n b r hor.toNNReal l (o.2 + 1) + PriceSample.hMax n b r (o.2 + 1) +
      (s : WithBot ℝ) ∧
  ∃ (k : Fin l.size) (p q : History),
    p.Across ax none top bot ∧ q.Across ax none top bot ∧
    l.site k = p.start ∧ q.start = l.j ∧ p.site lay = o.2 ∧ q.site lay = o.2 + 1 ∧
    (p.restrict top lay).Apart (q.restrict top lay) none ∧
    ((l.offer k + ((p.restrict top lay).reward : ℝ) : ℝ) : WithBot ℝ) =
      PriceSample.dA n b r hor.toNNReal l o.2 ∧
    (((q.restrict top lay).reward : ℝ) : WithBot ℝ) =
      PriceSample.dJ n b r hor.toNNReal l (o.2 + 1) ∧
    (((p.restrict lay bot).reward : ℝ) : WithBot ℝ) = PriceSample.hMax n b r o.2 ∧
    (((q.restrict lay bot).reward : ℝ) : WithBot ℝ) = PriceSample.hMax n b r (o.2 + 1) ∧
    PriceSample.mAVal n b hor.toNNReal l - (l.offer k + (p.reward : ℝ)) ≤ s ∧
    PriceSample.mJVal n b hor.toNNReal l - (q.reward : ℝ) ≤ s

/-- X04 from the ordinary intervals (H09). The price cap needs no estimate.
The power b of the gradients is chosen before ζ, the gap and the good event,
and R = log^b(2+n) throughout. The tails of X03 bound the sites reached in
the last two clauses. -/
def WitnessSupply.{u} : Prop :=
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let h := Cell.stored N B
      let f := Prod.map h h
      let v := Cell.velocity P N (Cell.marks ∘ B)
      ∀ S : Scales, S.Physical v → Diameter.Ordinary (P.prod P) f S (v 0) →
        ∃ b : ℝ, 0 < b ∧ ∀ (ζ g η : ℝ) (good : Set Ω), 0 < ζ → ζ < 1/2 →
          0 < η → η ≤ S.a → η ≤ 1 - 2*S.b → 0 ≤ g → g ≤ η/4 → GoodSet P N B ζ good →
          let F := priceFamily N B α (fun n => S.W n) ζ g good
          let R := fun n : ℕ => Real.log (2+n) ^ b
          (∀ C J : ℝ, 1 ≤ C → 0 < J → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
            P {ω | ¬ GradientsAt (N ω) (B ω) (F.N n) C (R n)} ≤
              ENNReal.ofReal (K * (n : ℝ) ^ (-J))) ∧
          F.PriceCap P ∧ (F.SizeTails P → F.Witness P b ∧
            ∀ J : ℝ, 0 < J → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
              ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g →
                P {ω | ¬ ∀ᵐ o ∂F.ν n, 0 < (F.sample n l).weight o ω →
                  PathsAt (N ω) (B ω) (F.N n) l o (5 * R n + 5)} ≤
                  ENNReal.ofReal (K * (n : ℝ) ^ (-J)))

end TetrominoDeposition.Exchange
