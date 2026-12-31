/-
Le Chen. Unrestricted exterior rewards from a finite list of starting sites. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylTables
public import TetrominoDeposition.Shells.Interior.LocalWide

import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (Visible splice_persist)

/-- All possible rewards for each start in the window. Only the
starting site is restricted, with no constraint along the segment. -/
def outerTable (a b : Layer) (J : Set ℤ) (X : AxisZ) (U : CylTable) : Prop :=
  ∀ z, z ∈ U ↔ ∃ p : History, p.Across X none a b ∧ p.start ∈ J ∧
    (p.start,p.finish,p.reward) = z

variable {a b : Layer} {J : Set ℤ} {X : AxisZ}

lemma outer_exists (hf : FiniteSearch X) (hj : J.Finite) :
    ∃ U, outerTable a b J X U := by
  let Z := {z | ∃ p : History, p.Across X none a b ∧ p.start ∈ J ∧
    (p.start,p.finish,p.reward) = z}
  have hz : Z.Finite := by
    refine (hj.biUnion fun i _ => (hf none a b i).image
      (fun p => (p.start,p.finish,p.reward))).subset ?_
    rintro _ ⟨p,hp,hi,rfl⟩
    exact mem_iUnion₂.mpr ⟨_,hi,p,⟨hp,rfl⟩,rfl⟩
  exact ⟨hz.toFinset,fun _ => hz.mem_toFinset⟩

lemma outer_reads (a b : Layer) (J : Set ℤ) (U : CylTable) :
    ∃ E, Reads (fun X => outerTable a b J X U) E := by
  have he : Visible id (fun X : AxisZ => outerTable a b J X U) := by
    refine Visible.all fun z => ?_
    have h₀ : Visible id (fun _ : AxisZ => z ∈ U) := Visible.const _
    have h₁ : Visible id (fun X : AxisZ =>
        ∃ p : History, p.Across X none a b ∧ p.start ∈ J ∧
          (p.start,p.finish,p.reward) = z) := by
      refine Visible.path measurable_id fun p hp => ?_
      have hr : Measurable (fun w => (p w).reward) := by
        simpa only [Int.floor_intCast] using hp.reward.floor
      exact Visible.of_meas (((Set.to_countable J).measurableSet.preimage hp.start).inter
        (measurableSet_eq_fun (hp.start.prodMk (hp.finish.prodMk hr)) measurable_const))
    exact ((h₀.imp h₁).and (h₁.imp h₀)).congr fun _ _ => iff_iff_implies_and_implies.symm
  obtain ⟨E,hm,hr⟩ := he
  exact ⟨E,hm,hr⟩

lemma outer_cells {s t : ℝ} (hl : s ≤ time a) (hr : time b ≤ t) (J : Set ℤ) :
    ∃ A, Cells s t A ∧ ∀ U : CylTable, Reads (fun X => outerTable a b J X U) (A U) := by
  choose A hA using outer_reads a b J
  refine ⟨A,⟨fun U => ⟨(hA U).1,?_⟩,?_⟩,hA⟩
  · intro X Y hX hY he
    apply propext
    change X ∈ A U ↔ Y ∈ A U
    rw [(hA U).2 X hX,(hA U).2 Y hY]
    have hh (p : History) : p.Across X none a b ↔ p.Across Y none a b := by
      have e (u) (h₁ : a ≤ before u) (h₂ : after u ≤ b) (z : Cell.Tag) :=
        he u ⟨hl.trans (time_mono h₁),(time_mono h₂).trans hr⟩ z trivial
      exact ⟨fun hp => splice_persist hp fun _ h₁ h₂ _ => e _ h₁ h₂ _,
        fun hp => splice_persist hp fun _ h₁ h₂ _ => (e _ h₁ h₂ _).symm⟩
    simp only [outerTable,hh]
  intro X hX i j hi hj
  exact Finset.ext fun z => (((hA i).2 X hX).mp hi z).trans (((hA j).2 X hX).mp hj z).symm

end TetrominoDeposition.Shells.Interior
