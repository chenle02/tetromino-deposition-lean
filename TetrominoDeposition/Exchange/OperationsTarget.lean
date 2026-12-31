/-
Le Chen. Second statement. Exchanges and fillings at a pair of cuts. Book, Chapter 16.
Statement only.
-/
module

public import TetrominoDeposition.Exchange.WindowsDefs
public import TetrominoDeposition.Ordered.DeterminantTarget
public import TetrominoDeposition.Shells.Ordinary
public import TetrominoDeposition.Cell.HalfSwapLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Exchange

open Shells
open Cell (AxisZ Copies Horizon exchangeAt fillAt refill)
open Graphical (Counts)

/-- The chosen clock space, with the coordinate sigma algebra. -/
abbrev Clock := {X : AxisZ // RegularAxis X}

/-- Two cuts and two clocks, grouped as in the exchange reduction. -/
abbrev Pairs := Ordered.Joint Cut Clock

/-- Both clocks in coordinates about their own cuts. The cut at book time t is
the point t-A of the clock axis, so for A = N one pair of clocks serves all sizes. -/
def view (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) (z : Pairs) : Copies :=
  (C (z.1.1.1-A) z.1.1.2 z.2.1,C (z.1.2.1-A) z.1.2.2 z.2.2)

def values (v : Clock × Clock) : Copies := (v.1,v.2)

/-- Equality of both copies off the hole. -/
def SameOutside (b : Horizon) (X Y : Copies) : Prop := fillAt b X 0 = fillAt b Y 0

/-- Two views about cuts at the clock times a and a': no launch at the old time
zero of either copy, and no launch time common to the two copies. -/
def Clean (a a' : ℝ) (W : Copies) : Prop :=
  (∀ k, ¬ Launch W.1 (-a) k ∧ ¬ Launch W.1 (-a') k ∧
    ¬ Launch W.2 (-a) k ∧ ¬ Launch W.2 (-a') k) ∧
  ∀ t k k', Launch W.1 t k → ¬ Launch W.2 t k'

/-- Exchanges and fillings of all holes, as maps defined at every point.
G is the set where the translations lose no launch. Off G nothing changes.
At one radius the exchange has the hole C_r and the filling the smaller I_r. -/
structure Operations (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) (G : Set Pairs)
    (swap : Horizon → Pairs → Pairs) (fill : Horizon → Pairs → Clock × Clock → Pairs) :
    Prop where
  good : MeasurableSet G
  clean : ∀ z, z ∈ G ↔ (∀ k, ¬ Launch z.2.1 (z.1.1.1-A) k ∧ ¬ Launch z.2.2 (z.1.2.1-A) k) ∧
    Clean (z.1.1.1-A) (z.1.2.1-A) (view C A z)
  swap_meas : ∀ b, Measurable (swap b)
  fill_meas : ∀ b, Measurable (uncurry (fill b))
  cuts : ∀ b z v, (swap b z).1 = z.1 ∧ (fill b z v).1 = z.1
  off : ∀ b z, z ∉ G → swap b z = z ∧ ∀ v, fill b z v = z
  swap_good : ∀ b z, z ∈ G → swap b z ∈ G ∧ view C A (swap b z) = exchangeAt b (view C A z)
  fill_good : ∀ b z v, z ∈ G → fill b z v ∈ G ∧
    ∃ v', view C A (fill b z v) = fillAt b (view C A z) (values v')
  exact : ∀ b z z' v, z ∈ G → z' ∈ G → z.1 = z'.1 →
    view C A z' = fillAt b (view C A z) (values v) → fill b z v = z'
  faithful : ∀ z z', z ∈ G → z' ∈ G → z.1 = z'.1 → view C A z = view C A z' → z = z'
  twice : ∀ b, Involutive (swap b)
  overwrite : ∀ b z v w, fill b (fill b z v) w = fill b z w
  commute : ∀ b c, b ≤ c → ∀ z v, fill b (swap c z) v.swap = swap c (fill b z v)
  swaps : ∀ b c, Function.Commute (swap b) (swap c)
  inside : ∀ b c, c ≤ b → ∀ z v, fill b (swap c z) v = fill b z v
  outside : ∀ b z z', (∀ v, fill b z v = fill b z' v) ↔
    z = z' ∨ (z ∈ G ∧ z' ∈ G ∧ z.1 = z'.1 ∧ SameOutside b (view C A z) (view C A z'))

/-- No launch at the cuts of a good pair. -/
lemma Operations.quiet {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {G : Set Pairs}
    {swap : Horizon → Pairs → Pairs} {fill : Horizon → Pairs → Clock × Clock → Pairs}
    (h : Operations C A G swap fill) :
    ∀ z ∈ G, ∀ k, ¬ Launch z.2.1 (z.1.1.1-A) k ∧ ¬ Launch z.2.2 (z.1.2.1-A) k :=
  fun z hz => ((h.clean z).mp hz).1

/-- Laws for one clock law on the chosen space and any law of the cuts. -/
structure OperationLaws (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) (G : Set Pairs)
    (swap : Horizon → Pairs → Pairs) (fill : Horizon → Pairs → Clock × Clock → Pairs)
    (μ : Measure Clock) (τ : Measure Cut) : Prop where
  full : ∀ᵐ z ∂Ordered.jointLaw τ μ, z ∈ G
  swap_law : ∀ b, MeasurePreserving (swap b) (Ordered.jointLaw τ μ) (Ordered.jointLaw τ μ)
  fill_law : ∀ b, MeasurePreserving (uncurry (fill b))
    ((Ordered.jointLaw τ μ).prod (μ.prod μ)) (Ordered.jointLaw τ μ)
  fresh : ∀ b, ∀ᵐ w ∂(Ordered.jointLaw τ μ).prod (μ.prod μ),
    view C A (fill b w.1 w.2) = fillAt b (view C A w.1) (values w.2)

/-- One translation serves all horizons A. For each A one family of operations serves
all clock laws, all laws of the cuts and all holes, fixed before the clocks. -/
def OperationsSupply.{u} : Prop :=
  ∃ C : ℝ → ℤ → AxisZ → AxisZ,
    Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2) ∧
    (∀ a d X, RegularAxis X → RegularAxis (C a d X) ∧
      ∀ t i e, Launch (C a d X) t (i,e) ↔ t ≠ 0 ∧ Launch X (t+a) (i+d,e)) ∧
    ∀ A : ℝ, ∃ G swap fill, Operations C A G swap fill ∧
      ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
        let Q := P.map (Cell.stored N B)
        ∃ μ : Measure Clock, IsProbabilityMeasure μ ∧ μ.map Subtype.val = Q.prod Q ∧
          ∀ (τ : Measure Cut) [IsProbabilityMeasure τ], OperationLaws C A G swap fill μ τ

end TetrominoDeposition.Exchange
