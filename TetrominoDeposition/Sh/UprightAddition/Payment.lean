/-
Le Chen. T:sh-order, I11c. Free segments with integer payments in quarters. Book, Chapter 20.
Adapts Shells.Uses and Shells.Common.Requirements.
-/
module

public import TetrominoDeposition.Shells.Common.PathRequirements
public import TetrominoDeposition.Shells.Transfers.Proof

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Interior (stayAt)

/-- The payment in quarter units is unchanged by retiming or by moving
the departure site. Inserting a required stay cannot decrease the score. -/
structure Payment where
  points : Decision → ℤ
  fixed : ∀ d e, d.move = e.move → d.tag.map Prod.snd = e.tag.map Prod.snd →
    points d = points e
  stay : ∀ t z, 0 ≤ points (stayAt t z)

def Payment.total (A : Payment) (p : History) : ℤ := (p.steps.map A.points).sum

def score (A : Payment) (v : ℝ) (p : History) : ℝ :=
  (A.total p : ℝ) / 4 - v*p.duration

/-- The word may start and finish on either face of the same launch. -/
def High (A : Payment) (v a b r x y : ℝ) (X : AxisZ) (p : History) : Prop :=
  p.Valid X none ∧ before a ≤ p.first ∧ p.last ≤ after b ∧
    p.Confined none (siteWindow y r) ∧ x ≤ score A v p

def Separate (A : Payment) (v a b r x y z : ℝ) (X : AxisZ) : Prop :=
  ∃ p q, High A v a b r x y X p ∧ High A v a b r x z X q ∧ p.SeparateUses q

def Comparison (A : Payment) (μ : Measure AxisZ) (v : ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∀ (r x y : ℝ), 0 ≤ r → 0 < x →
    ∃ B, Reads (fun X => ∃ p, High A v a b r x y X p) B ∧
      ∀ i j : ℤ, ∃ E, Reads (Separate A v a b r x (y+i) (y+j)) E ∧ μ E ≤ (μ B)^2

def Reaches (A : Payment) (v u b W x y : ℝ) (X : AxisZ) :=
  ∃ p, High A v u (u+b) W x y X p

def Requirements (A : Payment) (v B W m u y b L h : ℝ) (X : AxisZ) : Prop :=
  Reaches A v u b (W+1) h y X ∧
  (∀ p, Segment u b y (3*W) X p → score A v p ≤ L) ∧
  ¬ Separate A v u (u+b) (3*W) (h-m*B) y y X ∧
  ∀ p, Segment u b y (3*W) X p →
    W ≤ |(p.displacement : ℝ)| → score A v p ≤ -4*L

variable {A : Payment} {v a b r x y t : ℝ} {X : AxisZ} {p : History}

lemma total_eq (A : Payment) {p q : History} (h : p.steps = q.steps) : A.total p = A.total q := by
  rw [Payment.total, Payment.total, h]

lemma empty_score (hp : p.Valid X none) (hv : 0 ≤ v) (hn : p.steps = []) : score A v p ≤ 0 := by
  have hd : 0 ≤ p.duration := sub_nonneg.mpr (Prod.Lex.monotone_fst _ _ hp.2.2.1)
  simpa [score, Payment.total, hn] using mul_nonneg hv hd

lemma steps_ne_nil (hv : 0 ≤ v) (hx : 0 < x) (hp : High A v a b r x y X p) :
    p.steps ≠ [] :=
  fun hn => hx.not_ge (hp.2.2.2.2.trans (empty_score hp.1 hv hn))

lemma High.cell (hp : High A v a b r x y X p) (u : ℝ) :
    Success u a b r (p.centered u) y X p :=
  ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,le_rfl⟩

end TetrominoDeposition.Sh.A3
