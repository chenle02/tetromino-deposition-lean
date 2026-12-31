/-
Le Chen. S6 insertion. Identify every added time, site and mark. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.ActualCount
public import TetrominoDeposition.Shells.Insertion.PlantProof
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {I : Type} {μ : Measure AxisZ} {read : Reader} {k : Request → Rule}
  {r : I → Request} {o : I → Origin} {J : Finset I}
variable {X : AxisZ} {d : I → Code}

lemma added_inside {b : Band} {u : Origin} {x : Code} {t : ℝ} {z : Tag}
    (hx : Proper b x) (hz : Added u x t z) : Inside b u t z.1 := by
  obtain ⟨⟨h₁,h₂⟩,hz⟩ := proper_holds hx hz
  exact ⟨⟨sub_pos.mp h₁,by linarith⟩,hz⟩

lemma actual_disjoint (hx : RegularAxis X) (hd : ∀ i, Proper (r i).band (d i))
    (hs : SimpleCounts (update o J X d)) (ha : Clear r o d) :
    ∀ i ∈ J, ∀ t z, Added (o i) (d i) t z →
      t ≠ 0 ∧ Inside (r i).band (o i) t z.1 ∧
      (∀ w, ¬ Launch X t w) ∧
      ∀ j ∈ J, ∀ w, Added (o j) (d j) t w → i = j ∧ z = w := by
  intro i hi t z hz
  have ht : t ≠ 0 := by rintro rfl; exact (ha i).1 z hz
  obtain ⟨hq,hu⟩ := simple_update hx hs hi ht hz
  refine ⟨ht,added_inside (hd i) hz,hq,?_⟩
  intro j hj w hw
  obtain rfl := hu j hj w hw
  have he := proper_tag (hd i) hz hw
  have he' : z.1 - (o i).2 = w.1 - (o i).2 := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  exact ⟨rfl,Prod.ext (by omega) hb⟩

lemma quiet_result (hq : Quiet r o X) (ha : Clear r o d)
    (he : ∀ t z, Launch (update o J X d) t z ↔ Launch X t z ∨
      ∃ i ∈ J, Added (o i) (d i) t z) : Quiet r o (update o J X d) := by
  intro j z
  rw [he,he]
  exact ⟨fun h => h.elim (hq j z).1 (fun ⟨i,_,hi⟩ => ((ha i).2 j).1 z hi),
    fun h => h.elim (hq j z).2 (fun ⟨i,_,hi⟩ => ((ha i).2 j).2 z hi)⟩

end TetrominoDeposition.Shells.Insertion
