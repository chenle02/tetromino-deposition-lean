/-
Le Chen. Construct an ordinary path into a specified output. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerConnectionArms
public import TetrominoDeposition.Cell.PowerConnectionProbe
public import TetrominoDeposition.Cell.PowerConnectionSplit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.PowerConnection

open Graphical SpatialTest

variable {α : unitInterval} {S : Scale α} {a b : Time} {i x y : ℤ}

def price (S : Scale α) (a b : Time) : ℝ :=
  S.v * ((b : ℝ) - a + 2) - S.ε * S.L

def earns (n : Counts) (M : Bits) (a b : Time) (x y : ℤ) (u : ℝ) : Prop :=
  ∃ (q : ℤ) (cs : List ℤ), Route n (marks M) a y (Ioc a b) cs x q ∧ u ≤ q

/-- The last part determines the intermediate site. Every possible site
in the range has already been covered on the first part. -/
lemma connect {n : Counts} {M : Bits} (H : Span S a b)
    (hx : |(x : ℝ) - i| ≤ S.W) (hy : |(y : ℝ) - i| ≤ S.W)
    (hn : good n) (he : arms α a (middle S a b) i S.L n M)
    (hl : resumeAt (middle S a b) (n, marks M) ∈
      offers S.v S.τ (b - middle S a b) y) :
    earns n M a b x y (price S a b) := by
  obtain ⟨z, q, cs, hz, hq, hr⟩ := route_of_offer hn M H.split.2 hl
  have zi : |(z : ℝ) - i| ≤ 2 * S.L := by
    linarith only [abs_sub_le (z : ℝ) y i, hz, H.range, hy, S.narrow]
  have xz : |(x : ℝ) - z| ≤ (α : ℝ) * ((middle S a b : ℝ) - a) / 2 := by
    rw [abs_sub_comm]
    have hix := hx
    rw [abs_sub_comm] at hix
    linarith only [abs_sub_le (z : ℝ) y x, abs_sub_le (y : ℝ) i x, hz, hy, hix, H.start_room]
  obtain ⟨p, _, e, hp⟩ := optimal_weight hn H.split.1 (arms_reach hn H.split.1 he zi xz)
  refine ⟨p + q, cs ++ e, join_route H.split.1 H.split.2 hr hp, ?_⟩
  have ep : (0 : ℝ) ≤ p := by exact_mod_cast (cell_size hp).2.1
  unfold price
  rw [Int.cast_add]
  linarith only [H.last_price, hq, ep]

/-- Failure on one grid interval. No independence between the two
events or regularity outside the almost sure set is needed. -/
lemma missing_route {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Bits} (hc : MarkedClocks α P N M)
    (H : Span S a b) (hx : |(x : ℝ) - i| ≤ S.W) (hy : |(y : ℝ) - i| ≤ S.W)
    {p : ℝ} (hp : 0 ≤ p)
    (hb : let t := b - middle S a b
          P {ω | Traced.Strayed (N ω) (M ω) S.v t t y S.τ} ≤ ENNReal.ofReal p) :
    P.real {ω | ¬ earns (N ω) (M ω) a b x y (price S a b)} ≤
      14 * S.L * Real.exp (-(rate * ((α : ℝ) * ((middle S a b : ℝ) - a)))) + p := by
  let d := middle S a b
  let E := {ω | ¬ arms α a d i S.L (N ω) (M ω)}
  let F := {ω | resumeAt d (N ω, marks (M ω)) ∉ offers S.v S.τ (b - d) y}
  refine (real_event_le (r := E ∪ F) ?_).trans ((measureReal_union_le E F).trans ?_)
  · filter_upwards [(depth_and_good hc.1).2] with ω hn h
    by_cases he : arms α a d i S.L (N ω) (M ω)
    · exact Or.inr fun hl => h (connect H hx hy hn he hl)
    · exact Or.inl he
  · exact add_le_add (arms_fail S.ha hc H.split.1 i S.large) (no_offer hc d hp hb)

end TetrominoDeposition.Cell.PowerConnection
