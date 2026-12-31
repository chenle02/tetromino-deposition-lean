/- Le Chen. T:sh-order, I14d, J1. The recentered axes read the launches of the four systems.
Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightFirstTarget
public import TetrominoDeposition.Sh.Swap.First
public import TetrominoDeposition.Sh.Swap.Density
public import TetrominoDeposition.Shells.AxisShift.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Matching

open Graphical Shells Anchor
open Exchange (Pairs System Cut view)
open Shells.Variables (radius side)

lemma zero_field : (0 : Cell.ClockField) = Cell.fieldOf 0 full := by
  funext p t
  simp [Cell.fieldOf, Cell.stream, Cell.splitAt, Cell.splitCount, Cell.hits]

/-- The recentered axis is regular at every cut. Only the launch at the
cut itself is lost. -/
lemma system_axis {d : Cuts.Data} {m : Counts} (hm : regular m) (o : Cut) :
    RegularAxis (Refill.system d m o).axis ∧
    ∀ t i e, Launch (Refill.system d m o).axis t (i,e) ↔
      t ≠ 0 ∧ Launch (axis m) (t+(o.1-d.H)) (i+o.2,e) := by
  have hr : RegularAxis (axis m) := axis_regular hm
  have h := AxisShift.motion (o.1-d.H) o.2 (0, Cell.fieldOf m full) (by
    rw [zero_field]; exact hr)
  rw [show (Cell.storeField (0 : Cell.ClockField), Cell.storeField (Cell.fieldOf m full)) =
    axis m by rw [zero_field]; rfl] at h
  exact h

variable {t : Swap.Trial} {x : Pairs} {G : Set Pairs}

lemma time_nonneg (t : Swap.Trial) : 0 ≤ t.T := Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma time_coe (t : Swap.Trial) : ((t.T.toNNReal : Time) : ℝ) = t.T :=
  Real.coe_toNNReal _ (time_nonneg t)

/-- The clock of the copy k has only marked launches in its past. -/
def Pure (x : Pairs) : Prop :=
  ∀ k, (side k x.2).1.2 = Cell.storeField (Cell.fieldOf (Swap.counts (side k x.2)) full)

lemma pure_ae {M : Swap.Space} (hM : M.Law) (o : Cut × Cut) : ∀ᵐ x ∂M.fixed o, Pure x := by
  have hm := hM.1
  have h := (Swap.Space.reads hM).half
  have h1 : ∀ᵐ v ∂M.fresh, ∀ k : Bool, (side k v).1.2 =
      Cell.storeField (Cell.fieldOf (Swap.counts (side k v)) full) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with v h1 h2
    intro k
    cases k
    · exact h2
    · exact h1
  exact Measure.quasiMeasurePreserving_snd.ae h1

lemma sees (hx : Pure x) (k : Bool) : Sees (side k (t.viewAt x)) (original t x k) := by
  rintro s ⟨i,e⟩ - h2
  let o := side k x.1
  let c := side k x.2
  have hv : side k (t.viewAt x) = t.M.C (o.1-t.T) o.2 c.1 := by cases k <;> rfl
  have hs : s < t.T - o.1 := by
    have : s < ((t.T.toNNReal : Time) : ℝ) - o.1 := h2
    rwa [time_coe] at this
  rw [hv, (t.M.translates _ _ _ c.2).2]
  refine Iff.trans ?_ ((system_axis (d := data t k) (Swap.regular_counts c) o).2 s i e).symm
  have hH : ((data t k).H : ℝ) = t.T := time_coe t
  rw [hH]
  refine and_congr_right fun _ => ?_
  have hn : ¬ 0 < s + (o.1 - t.T) := by linarith
  have hc : c.1.2 = (axis (Swap.counts c)).2 := hx k
  simp only [Launch, ite_eq_right hn, hc]

lemma view_assigned (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hx : x ∈ G) (j : ℕ) (k l : Bool) :
    side k (t.viewAt (if k = l then x else t.M.swap t.T (t.B.box j) x)) =
      Exchange.Match.assigned t.B.S (radius j) t.B.D (t.viewAt x) k l := by
  unfold Exchange.Match.assigned
  split
  · rfl
  · exact congrArg (side k) (op.swap_good _ _ hx).2

/-- Almost every pair of fresh clocks reads all four systems at every
radius, for any pair of fixed cuts. -/
theorem link_at (hM : t.M.Law) (o : Cut × Cut) (j : ℕ) : ∀ᵐ x ∂t.M.fixed o, ∀ k l,
    Sees (Exchange.Match.assigned t.B.S (radius j) t.B.D (t.viewAt x) k l)
      (assigned t j x k l) := by
  obtain ⟨G,op,laws⟩ := hM.2.2.2.2 t.T
  have law := Swap.Space.at_pair hM.1 op laws o
  have hp := pure_ae hM o
  filter_upwards [law.full, hp, (law.swap (t.B.box j)).quasiMeasurePreserving.ae hp]
    with x hx h1 h2 k l
  rw [← view_assigned op hx]
  refine sees ?_ k
  split
  · exact h1
  · exact h2

theorem link (hM : t.M.Law) : Link t := fun o _ j => link_at hM o j

end TetrominoDeposition.Sh.Upright.Matching
