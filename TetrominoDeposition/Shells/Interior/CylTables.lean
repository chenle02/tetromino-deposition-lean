/-
Le Chen. The countable exterior reward tables. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylRead
import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

/-- Retain all possible integer rewards for each accessible pair.
This avoids any measurable choice of best exterior paths. -/
abbrev CylTable := Finset (ℤ × ℤ × ℤ)

def tableAt (a b : Layer) (J : Set ℤ) (X : AxisZ) (U : CylTable) : Prop :=
  ∀ z, z ∈ U ↔ ∃ p, InBand a b J X p ∧ (p.start,p.finish,p.reward) = z

variable {X Y : AxisZ} {a b : Layer} {J : Set ℤ}

lemma table_exists (hc : Cutting X) (hf : FiniteSearch X) (hj : J.Finite) :
    ∃ U, tableAt a b J X U := by
  let Z := {z | ∃ p, InBand a b J X p ∧ (p.start,p.finish,p.reward) = z}
  have hz : Z.Finite := by
    have he := hj.biUnion (fun i _ => (hf none a b i).image
      (fun p => (p.start,p.finish,p.reward)))
    refine he.subset ?_
    rintro _ ⟨p,hp,rfl⟩
    have hi := hp.2 p.first ⟨hp.1.1.1,le_rfl,hp.1.1.2.2.1⟩
    rw [← splice_start hc hp.1.1] at hi
    exact mem_iUnion.mpr ⟨p.start,mem_iUnion.mpr ⟨hi,p,⟨hp.1,rfl⟩,rfl⟩⟩
  exact ⟨hz.toFinset,fun _ => hz.mem_toFinset⟩

lemma table_reads (a b : Layer) (J : Set ℤ) (U : CylTable) :
    ∃ E, Reads (fun X => tableAt a b J X U) E := by
  have he : Visible id (fun X : AxisZ => tableAt a b J X U) := by
    apply Visible.all
    intro z
    have h₀ : Visible id (fun _ : AxisZ => z ∈ U) := Visible.const _
    have h₁ : Visible id (fun X : AxisZ =>
        ∃ p, InBand a b J X p ∧ (p.start,p.finish,p.reward) = z) := by
      apply cyl_visible measurable_id
      intro p hp
      have hr : Measurable (fun w => (p w).reward) := by
        simpa only [Int.floor_intCast] using hp.reward.floor
      exact Visible.of_meas (measurableSet_eq_fun
        (hp.start.prodMk (hp.finish.prodMk hr)) measurable_const)
    exact ((h₀.imp h₁).and (h₁.imp h₀)).congr fun _ _ => iff_iff_implies_and_implies.symm
  obtain ⟨E,hm,hr⟩ := he
  exact ⟨E,hm,hr⟩

lemma table_cells {s t : ℝ} (hl : s ≤ time a) (hr : time b ≤ t)
    (J : Set ℤ) :
    ∃ A, Cells s t A ∧ ∀ U : CylTable, Reads (fun X => tableAt a b J X U) (A U) := by
  choose A hA using table_reads a b J
  refine ⟨A,⟨fun U => ⟨(hA U).1,?_⟩,?_⟩,hA⟩
  · intro X Y hX hY he
    apply propext
    change X ∈ A U ↔ Y ∈ A U
    rw [(hA U).2 X hX,(hA U).2 Y hY]
    have hh : InBand a b J X = InBand a b J Y := by
      funext p
      apply propext
      constructor
      · rintro ⟨hp,hc⟩
        exact ⟨cyl_persist hp hc (fun u hu z _ =>
          he u ⟨hl.trans hu.1,hu.2.trans hr⟩ z trivial),hc⟩
      rintro ⟨hp,hc⟩
      exact ⟨cyl_persist hp hc (fun u hu z _ =>
        (he u ⟨hl.trans hu.1,hu.2.trans hr⟩ z trivial).symm),hc⟩
    simp only [tableAt,hh]
  intro X hX i j hi hj
  exact Finset.ext fun z => (((hA i).2 X hX).mp hi z).trans (((hA j).2 X hX).mp hj z).symm

end TetrominoDeposition.Shells.Interior
