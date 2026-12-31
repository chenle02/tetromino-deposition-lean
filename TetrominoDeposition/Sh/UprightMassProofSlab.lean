/-
Le Chen. T:sh-order, I12d. P:sh-bar-exchange, B4. Transport the priced contenders without
changing the normalized payment. The layer translation is Exchange.CommonSlab. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.UprightMassProofCells
public import TetrominoDeposition.Sh.Gradients.Pieces
public import TetrominoDeposition.Exchange.LateCut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

namespace Mass

open Graphical (Counts Time Clocks good)
open Shells.Variables (Scales)
open Exchange (Cut cuts)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {d : Data} {m : Counts} {o : Cut}
  {C₀ c₀ C₅ P₅ D₀ p ε J ζ : ℝ}

open Shells
open Anchor (pre)
open Exchange (Whole toSlab toSlab_site moveLayer)
open Witness (ticket)

variable {Y : Cell.AxisZ} {H r : Time} {p q : History} {l : Ordered.Offers}
  {y x : ℤ} {W β s t : ℝ}

/-- Translation is needed only from the initial layer through time zero.
The unused half of the new slab can be sampled independently. -/
def Moves (m : Counts) (H : Time) (Y : Cell.AxisZ) : Prop :=
  Exchange.SameLaunches H (pre H) (after 0) (Exchange.pastAxis m full) Y

open Exchange (movePath_across extend_end slab_layers of_moved endAt shrink_end)

lemma on_slab (h : Moves m H Y) (hp : Whole m full H p) :
    Diameter.slab 0 H Y (toSlab H p) := by
  have := movePath_across (extend_end hp) h
  rwa [slab_layers.1,slab_layers.2] at this

lemma from_slab (h : Moves m H Y) (hq : Diameter.slab 0 H Y q) :
    ∃ p, Whole m full H p ∧ q = toSlab H p := by
  unfold Diameter.slab at hq
  rw [← (slab_layers (hor := H)).1,← slab_layers.2] at hq
  obtain ⟨p,hp,rfl⟩ := of_moved h hq
  have h0 : before (-(H:ℝ)) ≤ before 0 := by
    rw [before,before,Prod.Lex.toLex_le_toLex]
    rcases (neg_nonpos.mpr H.coe_nonneg).lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h,le_rfl⟩
  refine ⟨endAt (before 0) p,shrink_end h0 hp,?_⟩
  obtain ⟨-,-,hl⟩ := hp
  unfold toSlab endAt
  rw [← hl]

lemma whole : Whole m full H p ↔ path m (pre H) (pre 0) p := by
  rw [Exchange.whole_iff, path, Anchor.path, Gradient.axis_eq]
  rfl

lemma toSlab_pay : pay (toSlab H p) = pay p := by
  simp only [pay, Bar.historyReward, toSlab, Exchange.movePath, Exchange.endAt, List.map_map]
  rfl

lemma slab_price {a : ℝ} :
    scored (ticket l) (toSlab H p) a ↔ scored (ticket l) p a := by
  rw [Witness.ticket_iff, Witness.ticket_iff, toSlab_pay]
  rfl

lemma slab_totals (h : Moves m H Y) (l : Ordered.Offers) :
    {a | ∃ p, Diameter.slab 0 H Y p ∧ scored (ticket l) p a} =
    totals m (pre H) (pre 0) (ticket l) := by
  ext a
  constructor
  · rintro ⟨q, hq, hs⟩
    obtain ⟨p, hp, rfl⟩ := from_slab h hq
    exact ⟨p, whole.mp hp, slab_price.mp hs⟩
  rintro ⟨p, hp, hs⟩
  exact ⟨_, on_slab h (whole.mpr hp), slab_price.mpr hs⟩

lemma near_iff (h : Moves m H Y) (hp : Whole m full H p) :
    Trace.Near Y 0 H (ticket l) β (toSlab H p) ↔
      contender m (pre H) (pre 0) (ticket l) β p := by
  simp only [Trace.Near, contender, slab_totals h, slab_price, on_slab h hp,
    whole.mp hp]

def middle (H : Time) : Time := ⟨0.55*(H:ℝ), by positivity⟩

lemma mid_bounds (hh : 0 < (H:ℝ)) : 0 < middle H ∧ middle H ≤ H := by
  change (0:ℝ) < 0.55*(H:ℝ) ∧ 0.55*(H:ℝ) ≤ H
  constructor <;> linarith

lemma centre_eq : moveLayer (H:ℝ) (pre (middle H)) = Trace.centre H :=
  Exchange.meetLayer_move

end Mass

end TetrominoDeposition.Sh.Upright.Cuts
