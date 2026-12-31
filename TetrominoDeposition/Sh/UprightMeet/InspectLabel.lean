/-
Le Chen. I10i V.2. Disjoint observations on all axes. Book, Chapter 20. Adapts
Shells.Selected.InspectLabel and Shells.Selected.Trace to the bar.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.InspectChosen

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Cell (AxisZ)
open Shells
open Diameter (slab_on)

variable {ι : Type} [Countable ι] {m : ℕ} {T : ℝ} {site : Fin m → ℤ}
  {offer : Fin m → ℝ} {right : Bool}

lemma front_coincide {X : AxisZ} {p q : History}
    (hp : Chosen T site offer right X p) (hq : Chosen T site offer right X q)
    (c : Layer) (hc : p.On none c) : p.site c = q.site c := by
  have h := hp.2 q hq.1 c hc
  have k := hq.2 p hp.1 c ((slab_on hq.1.1).mpr ((slab_on hp.1.1).mp hc))
  cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h k
  · exact le_antisymm h k
  · exact le_antisymm k h

/-- Remove all overlaps of the measurable representatives. No record
with a regular axis and a chosen winner loses its label. -/
lemma chosen_labels (label : History → ι)
    (hv : ∀ p, Diameter.Observed id p →
      ∀ b, Diameter.Visible id (fun X => label (p X) = b))
    (hu : ∀ X, RegularAxis X → ∀ p q, Chosen T site offer right X p →
      Chosen T site offer right X q → label p = label q) :
    ∃ A : ι → Set AxisZ, (∀ b, MeasurableSet (A b)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      ∀ X, RegularAxis X → ∀ q, Chosen T site offer right X q →
        ∀ b, X ∈ A b ↔ label q = b := by
  have H (b : ι) : Diameter.Visible id
      (fun X => ∃ q, Chosen T site offer right X q ∧ label q = b) :=
    inspect_chosen fun p hp => hv p hp b
  choose E he h using H
  let A (b : ι) := E b ∩ ⋂ c : ι, {X | X ∈ E c → b = c}
  refine ⟨A,fun b => (he b).inter (MeasurableSet.iInter fun c =>
    (he c).imp (MeasurableSet.const _)),?_,?_⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun X hi hj => hij (Set.mem_iInter.mp hi.2 j hj.1)
  intro X hX q hq b
  constructor
  · intro hx
    obtain ⟨p,hp,hb⟩ := (h b X hX).mp hx.1
    exact (hu X hX q p hq hp).trans hb
  · rintro rfl
    refine ⟨(h _ X hX).mpr ⟨q,hq,rfl⟩,Set.mem_iInter.mpr fun c hc => ?_⟩
    obtain ⟨p,hp,he'⟩ := (h c X hX).mp hc
    exact (hu X hX q p hq hp).trans he'

end TetrominoDeposition.Sh.Upright.Trace.Meet
