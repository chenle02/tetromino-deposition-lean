/-
Le Chen. Disjoint measurable labels for a chosen winner. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Trace
public import TetrominoDeposition.Shells.Selected.InspectChosen

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

variable {ι : Type} [Countable ι] {m : ℕ} {T : ℝ} {site : Fin m → ℤ}
  {offer : Fin m → ℝ} {right : Bool}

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

end TetrominoDeposition.Shells.Selected
