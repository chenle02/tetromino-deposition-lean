/-
Le Chen. Select local weighted lists together with their exterior reward tables. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.BandRead
public import TetrominoDeposition.Shells.Interior.BandSelect
public import TetrominoDeposition.Shells.Interior.BandTable

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

abbrev BandData := (l : Label) × (Fin l.1 → CylTable)

lemma data_countable : Countable BandData := inferInstance

structure Wing (s t a b : ℝ) (f g : Layer → Layer) : Prop where
  order : a < b
  left : s ≤ a
  right : b ≤ t
  extent : ∀ c, ProbeIn a b c → s ≤ time (f c) ∧ time (g c) ≤ t

def Match (a b v d : ℝ) (f g : Layer → Layer) (J : Set ℤ) (k : ℕ)
    (u : BandData) (X : AxisZ) : Prop :=
  u.1.Fits a b J k ∧ u.1.Covers a b v d J X ∧
    ∀ j, let c := u.1.cut a b j
         outerTable (f c) (g c) J X (u.2 j)

variable {s t a b : ℝ} {f g : Layer → Layer} {J : Set ℤ} {k : ℕ}

lemma Wing.data (h : Wing s t a b f g) (J : Set ℤ) (v d : ℝ) (k : ℕ) (u : BandData) :
    ∃ E, LocalSet s t E ∧ Reads (Match a b v d f g J k u) E := by
  by_cases hf : u.1.Fits a b J k
  · obtain ⟨A,ha,hA⟩ := label_reads u.1 a b v d J
    choose B hb ht using fun j =>
      outer_cells (h.extent _ (hf.1 j).1).1 (h.extent _ (hf.1 j).1).2 J
    let E := A ∩ ⋂ j, B j (u.2 j)
    have hm : MeasurableSet E :=
      ha.1.inter (MeasurableSet.iInter fun j => ((hb j).1 _).1)
    refine ⟨E,⟨hm,?_⟩,hm,?_⟩
    · intro X Y hX hY he
      have h₁ : (X ∈ A) = (Y ∈ A) :=
        hA.2 X Y hX hY fun r hr z _ =>
          he r ⟨h.left.trans hr.1,hr.2.trans h.right⟩ z trivial
      have h₂ (j) : (X ∈ B j (u.2 j)) = (Y ∈ B j (u.2 j)) :=
        ((hb j).1 _).2 X Y hX hY he
      change (X ∈ E) = (Y ∈ E)
      simp only [E,mem_inter_iff,mem_iInter,h₁,h₂]
    · intro X hX
      simp only [E,mem_inter_iff,mem_iInter,ha.2 X hX,fun j => (ht j (u.2 j)).2 X hX,
        Match,hf,true_and]
  · exact ⟨∅,⟨MeasurableSet.empty,fun _ _ _ _ _ => rfl⟩,
      MeasurableSet.empty,fun _ _ => iff_of_false id (fun h => hf h.1)⟩

end TetrominoDeposition.Shells.Interior
