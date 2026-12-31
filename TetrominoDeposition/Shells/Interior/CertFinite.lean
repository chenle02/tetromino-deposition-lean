/-
Le Chen. Only finitely many extra stays are needed along a given trajectory. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertLoose
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

open Diameter (streams streams_regular)
open Graphical (Time ring)

variable {a b : ℝ} {X : AxisZ}

lemma cert_sites_finite (p : History) : (Set.range p.site).Finite := by
  refine ((Set.finite_Iic p.steps.length).image (Cell.tracedSites p.word p.start)).subset ?_
  rintro _ ⟨c,rfl⟩
  refine ⟨(p.steps.takeWhile (fun d => decide (d.post ≤ c))).length,?_,rfl⟩
  exact (List.takeWhile_prefix _).length_le

lemma cert_launch_finite (hX : RegularAxis X) (z : Tag) :
    {t ∈ Icc a b | Launch X t z}.Finite := by
  let S (e : Bool) := {s : Time | s ≤ (|a|+|b|).toNNReal ∧ ring (streams e z.2 X) z.1 s}
  have hf (e) : (S e).Finite := (streams_regular hX e z.2 z.1).2.2.2.1 _
  refine (((hf true).image (fun s : Time => (s:ℝ))).union
    ((hf false).image (fun s : Time => -(s:ℝ)))).subset ?_
  rintro t ⟨⟨ha,hb⟩,ht⟩
  have hu : |t|.toNNReal ≤ (|a|+|b|).toNNReal :=
    Real.toNNReal_le_toNNReal (abs_le.mpr ⟨by linarith [neg_le_abs a,abs_nonneg b],
      by linarith [le_abs_self b,abs_nonneg a]⟩)
  by_cases h : 0 < t
  · refine .inl ⟨_,⟨hu,?_⟩,?_⟩
    · rw [Launch,ite_eq_left h] at ht
      exact ht
    · change (|t|.toNNReal:ℝ) = t
      rw [Real.coe_toNNReal _ (abs_nonneg _),abs_of_pos h]
  · refine .inr ⟨_,⟨hu,?_⟩,?_⟩
    · rw [Launch,ite_eq_right h] at ht
      exact ht
    · change -(|t|.toNNReal:ℝ) = t
      rw [Real.coe_toNNReal _ (abs_nonneg _),abs_of_nonpos (le_of_not_gt h),neg_neg]

lemma owed_finite (hX : RegularAxis X) (p : History) : (owed X a b p).Finite := by
  have h (i : ℤ) : (⋃ e, {t ∈ Icc a b | Launch X t (i,e)}).Finite :=
    Set.finite_iUnion fun e => cert_launch_finite hX (i,e)
  refine ((cert_sites_finite p).biUnion (fun i _ => h i)).subset ?_
  rintro t ⟨ht,e,hr⟩
  exact mem_iUnion₂.mpr ⟨_,⟨before t,rfl⟩,mem_iUnion.mpr ⟨e,ht,hr⟩⟩

end TetrominoDeposition.Shells.Interior
