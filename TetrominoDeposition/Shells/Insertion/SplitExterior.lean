/-
Le Chen. S6 insertion. A replacement changes exactly one selected code. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.SplitCount
public import TetrominoDeposition.Shells.Common.PointExt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag RecordZ)
open Graphical (Time)

namespace Split

variable {b : Band} {o : Origin} {read : Reader} {X Y Z : AxisZ}

/-- The new record takes its interior from Y and everything else from X. -/
def Exchange (b : Band) (o : Origin) (X Y Z : AxisZ) : Prop :=
  ∀ t (z : Tag), (Inside b o t z.1 → (Launch Z t z ↔ Launch Y t z)) ∧
    (¬ Inside b o t z.1 → (Launch Z t z ↔ Launch X t z))

lemma read_eq (he : Extraction read) (hb : 0 < b.span)
    (hz : RegularAxis Z) (hy : RegularAxis Y)
    (h : ∀ t (z : Tag), Inside b o t z.1 → (Launch Z t z ↔ Launch Y t z)) :
    read b o Z = read b o Y := by
  obtain ⟨h₁,h₂,_⟩ := (he b hb).2 o Z hz
  obtain ⟨h₃,h₄,_⟩ := (he b hb).2 o Y hy
  refine Common.proper_ext h₁ h₃ fun t z => ?_
  rw [h₂,h₄]
  refine and_congr_right fun ht => and_congr_right fun hi => h _ _ ?_
  exact ⟨⟨lt_add_of_pos_right _ ht.1,add_lt_add_right ht.2 _⟩,
    by simpa only [add_sub_cancel_left] using hi⟩

lemma outside_count (he : Extraction read) (hb : 0 < b.span)
    (hx : RegularAxis X) (o : Origin) (e : Bool) (z : Tag) (s : Time) :
    side X e z s - increment o (read b o X) e z s =
      (((times X e z s \ {t | Inside b o t z.1}).ncard) : ℤ) := by
  have hi : selected o (read b o X) e z s =
      times X e z s ∩ {t | Inside b o t z.1} := by
    ext t
    simp only [selected,times,mem_ofPred_eq,mem_inter_iff,added_read he hb hx]
    exact ⟨fun ⟨a,b,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,b⟩,c⟩ => ⟨a,c,b⟩⟩
  obtain ⟨hf,hc⟩ := side_count hx e z s
  rw [hc,inc_count ((he b hb).2 o X hx).1,hi,← Set.cast_ncard_sdiff inter_subset_left hf]
  rw [inter_comm,Set.sdiff_inter_self_eq_sdiff]

lemma Exchange.count (h : Exchange b o X Y Z) (he : Extraction read) (hb : 0 < b.span)
    (hx : RegularAxis X) (hz : RegularAxis Z) (e : Bool) (z : Tag) (s : Time) :
    side Z e z s - increment o (read b o Z) e z s =
    side X e z s - increment o (read b o X) e z s := by
  rw [outside_count he hb hz,outside_count he hb hx]
  have hs : times Z e z s \ {t | Inside b o t z.1} =
      times X e z s \ {t | Inside b o t z.1} := by
    ext t
    simp only [Set.mem_sdiff,mem_ofPred_eq,times]
    by_cases hi : Inside b o t z.1
    · simp [hi]
    · rw [(h t z).2 hi]
  rw [hs]

end Split

end TetrominoDeposition.Shells.Insertion
