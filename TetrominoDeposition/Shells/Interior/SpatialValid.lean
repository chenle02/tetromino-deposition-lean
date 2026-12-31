/-
Le Chen. Preserve validity in both directions under spatial shifts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.SpatialPath
public import TetrominoDeposition.Shells.Diameter.SplicePersist

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

variable {p : History} {X : AxisZ} {a b : Layer}

lemma shift_launch (d i : ℤ) (t : ℝ) (e : Bool) :
    Launch (shiftAxis d X) t (i,e) ↔ Launch X t (i+d,e) := by
  unfold Launch
  split <;> rfl

lemma shift_valid (h : p.Valid X none) (d : ℤ) :
    (shiftPath d p).Valid (shiftAxis d X) none := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_,?_,?_⟩
  · exact List.pairwise_map.mpr h.2.2.2.1
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    obtain ⟨hh,he,c,hc,hq⟩ := h.2.2.2.2.1 v hv
    obtain ⟨t,e,ht,rfl,ha,hz⟩ := Diameter.splice_required.mp hq
    refine ⟨(shift_allowed d v).mpr hh,he,_,hc,Diameter.splice_required.mpr ?_⟩
    refine ⟨t,e,?_,rfl,ha,?_⟩
    · rwa [shift_launch,shift_site,sub_add_cancel]
    · simp [shiftDecision,hz,shift_site]
  · intro c u z hc hu hr
    obtain ⟨t,e,ht,rfl,rfl,rfl⟩ := Diameter.splice_required.mp hr
    rw [shift_launch,shift_site,sub_add_cancel] at ht
    obtain ⟨v,hv,hpost,hz⟩ := h.2.2.2.2.2 _ _ _ hc hu
      (Diameter.splice_required.mpr ⟨t,e,ht,rfl,rfl,rfl⟩)
    exact ⟨shiftDecision d v,List.mem_map_of_mem hv,hpost,by simp [shiftDecision,hz,shift_site]⟩

lemma shift_across (d : ℤ) :
    (shiftPath d p).Across (shiftAxis d X) none a b ↔ p.Across X none a b := by
  refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨shift_valid h.1 d,h.2⟩⟩
  simpa only [shift_undo,shift_inverse] using shift_valid h.1 (-d)

end TetrominoDeposition.Shells.Interior
