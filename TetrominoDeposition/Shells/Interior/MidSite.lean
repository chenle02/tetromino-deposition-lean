/-
Le Chen. Measurability of one site in the set of middle positions. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.LocalWide

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (Layout Visible WideAt)

def single (i j : ℤ) : Layout 1 := .pairs fun _ => (i,j)

variable {a t y w d : ℝ} {X : AxisZ} {i j z : ℤ}

lemma single_ends {p : History} {s : ℝ}
    (h : Scores (slab a t X) ((single i j).price 0) p s) :
    i = p.start ∧ j = p.finish := by
  obtain ⟨_,_,⟨_,he,_⟩,_⟩ := h
  exact Prod.mk.inj he

lemma mid_iff : z ∈ Mid a t y w d X ↔
    ∃ i ∈ siteWindow y w, ∃ j ∈ siteWindow y w, ∃ s : ℝ,
      Maximum (slab a t X) ((single i j).price 0) ↑s ∧
      ∃ p u, Scores (slab a t X) ((single i j).price 0) p u ∧ s-u ≤ d ∧
        p.site (middle a t) = z := by
  constructor
  · rintro ⟨p,⟨hi,hj,g,⟨s,u,hs,hu,rfl⟩,hd⟩,hz⟩
    exact ⟨_,hi,_,hj,s,hs,p,u,hu,hd,hz⟩
  · rintro ⟨i,hi,j,hj,s,hs,p,u,hu,hd,hz⟩
    obtain ⟨rfl,rfl⟩ := single_ends hu
    exact ⟨p,⟨hi,hj,_,⟨s,u,hs,hu,rfl⟩,hd⟩,hz⟩

lemma mid_reads (a t y w d : ℝ) (z : ℤ) :
    ∃ E, Reads (fun X => z ∈ Mid a t y w d X) E ∧ LocalSet a (a+t) E := by
  have h : Visible id (fun X => z ∈ Mid a t y w d X) := by
    simp only [mid_iff]
    refine Visible.ex fun i => (Visible.const _).and (Visible.ex fun j =>
      (Visible.const _).and ?_)
    refine Visible.maximum measurable_id (measurable_const (a := (0 : Fin 1 → ℝ)))
      fun s hs => Visible.score measurable_id measurable_const fun p u hp hu => ?_
    exact Visible.of_meas ((measurableSet_le (hs.sub hu) measurable_const).inter
      (measurableSet_eq_fun (hp.site _ (Diameter.layer_const _)) measurable_const))
  obtain ⟨E,hE,hr⟩ := h
  refine ⟨E,⟨hE,hr⟩,hE,fun X Y hX hY hs => propext ?_⟩
  change X ∈ E ↔ Y ∈ E
  simp only [hr _ hX,hr _ hY,mid_iff,same_slab hs]

end TetrominoDeposition.Shells.Interior
