/-
Le Chen. S6 insertion. Finite collections of compatible additions. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.PlantShift
public import TetrominoDeposition.Shells.Common.PointProof
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {I : Type} {r : I → Request} {o : I → Origin}
  {J : Finset I} {X : AxisZ} {d : I → Code}

private lemma plant_insert [DecidableEq I] {i : I} (hi : i ∉ J) :
    update o (insert i J) X d =
      Common.plant (o i).1 (plantShift (o i).2 (d i)) (update o J X d) := by
  rw [Common.plant_count]
  apply Prod.ext <;> funext z s <;>
    simp only [update,Finset.sum_insert hi,plant_shift_increment (o i)] <;> abel

/-- Every fresh launch in the selected collection is added to the same
signed record. Unselected requests do not affect the update. -/
lemma plant_collection (hx : RegularAxis X) (hd : ∀ i, Proper (r i).band (d i))
    (hf : ∀ i ∈ J, ∀ t z, Added (o i) (d i) t z →
      t ≠ 0 ∧ Inside (r i).band (o i) t z.1 ∧ (∀ w, ¬ Launch X t w) ∧
      ∀ j ∈ J, ∀ w, Added (o j) (d j) t w → i = j ∧ z = w) :
    RegularAxis (update o J X d) ∧
      ∀ t z, Launch (update o J X d) t z ↔ Launch X t z ∨ ∃ i ∈ J, Added (o i) (d i) t z := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa [update] using hx
  | @insert i J hi ih =>
    have hmem := Finset.mem_insert_self i J
    have hsub : ∀ j ∈ J, j ∈ insert i J := fun _ hj => Finset.mem_insert_of_mem hj
    obtain ⟨hr,he⟩ := ih (by
      intro j hj t z hz
      obtain ⟨ht,ha,hq,hu⟩ := hf j (hsub j hj) t z hz
      exact ⟨ht,ha,hq,fun k hk => hu k (hsub k hk)⟩)
    have hq (t : ℝ) (z : Tag) (hz : Added ((o i).1,0) (plantShift (o i).2 (d i)) t z)
        (w : Tag) : ¬ Launch (update o J X d) t w := by
      have h := hf i hmem t z ((plant_shift_added (o i) (d i) t z).mp hz)
      intro hw
      rcases (he t w).mp hw with hw|⟨j,hj,hjw⟩
      · exact h.2.2.1 w hw
      · have hij := (h.2.2.2 j (hsub j hj) w hjw).1
        exact hi (hij.symm ▸ hj)
    rw [plant_insert hi]
    obtain ⟨hy,hs⟩ := Common.plant_spec hr (plant_shift_proper (o i).2 (hd i)) hq
    refine ⟨hy,fun t z => ?_⟩
    rw [hs,he,plant_shift_added (o i)]
    constructor
    · rintro ((hw|⟨j,hj,hjz⟩)|⟨_,hz⟩)
      · exact .inl hw
      · exact .inr ⟨j,hsub j hj,hjz⟩
      · exact .inr ⟨i,hmem,hz⟩
    · rintro (hw|⟨j,hj,hjz⟩)
      · exact .inl (.inl hw)
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact .inr ⟨(hf _ hmem t z hjz).1,hjz⟩
      · exact .inl (.inr ⟨j,hj,hjz⟩)

end TetrominoDeposition.Shells.Insertion
