/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Encoding a
checked list by its length, with zero tail.
-/
module

public import TetrominoDeposition.Sh.UprightBandsProofLists
public import TetrominoDeposition.Sh.UprightBandsProofPacking

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior.BarBand

open Cell (AxisZ)

open Diameter (Region)
open Sh.Upright.Bands (Weights mass weight face site Covers)

namespace Code

def output (l : Code) (a b : ℝ) (J : Set ℤ) (X : AxisZ) : Weights :=
  (l.1,fun i => if h : i < l.1 then
      let j := (⟨i,h⟩ : Fin l.1)
      ((l.node j).instant a b J X,(l.node j).2,l.pos j,l.wt j)
    else (0,false,0,0))

lemma output_meas (l : Code) (a b : ℝ) (J : Set ℤ) : Measurable (l.output a b J) := by
  refine measurable_const.prodMk (Measurable.of_eval fun i => ?_)
  by_cases h : i < l.1
  · simp only [dite_eq_left h]
    exact ((l.node ⟨i,h⟩).measurable a b J).prodMk measurable_const
  · simp only [dite_eq_right h]
    exact measurable_const

lemma output_local (l : Code) (a b : ℝ) (J : Set ℤ) :
    (Region.mk a b J).Local (l.output a b J) := by
  intro X Y hx hy h
  have he := times_local a b J X Y hx hy h
  simp only [output,fun j => (l.node j).instant_eq he]

variable {a b v d : ℝ} {J : Set ℤ} {X : AxisZ} {k : ℕ} {l : Code}

lemma output_face (j : Fin l.1) :
    face (l.output a b J X) j = (l.node j).layer a b J X := by
  simp only [output,face,dite_eq_left j.isLt,Fin.eta,Node.layer]

lemma output_site (j : Fin l.1) : site (l.output a b J X) j = l.pos j := by
  simp only [output,site,dite_eq_left j.isLt,Fin.eta]

lemma output_weight (j : Fin l.1) : weight (l.output a b J X) j = l.wt j := by
  simp only [output,weight,dite_eq_left j.isLt,Fin.eta]

lemma output_spec (hx : RegularAxis X) (ht : l.test a b v d J k X) :
    Covers a b v d J X (l.output a b J X) ∧ mass (l.output a b J X) < k := by
  obtain ⟨hw,hj,hp⟩ := (l.test_iff hx).mp ht
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    let j : Fin l.1 := ⟨i,hi⟩
    change Vertex _ _ _ _ (face _ j) (site _ j) ∧ 0 ≤ weight _ j
    rw [output_face j,output_site j,output_weight j]
    exact ⟨(l.node j).vertex hx (hj j).2.1 (hj j).1,(hj j).2.2⟩
  · intro p h hc
    rw [← Fin.sum_univ_eq_sum_range]
    exact (hp p ⟨⟨h.1,hc⟩,h.2⟩).trans_eq (Finset.sum_congr rfl fun j _ => by
      rw [output_face (l := l) j,output_site (l := l) j,output_weight (l := l) j])
  · rw [mass,← Fin.sum_univ_eq_sum_range]
    exact lt_of_eq_of_lt (Finset.sum_congr rfl fun j _ => output_weight (l := l) j) hw

end Code

theorem flow : Sh.Upright.Bands.Flow := by
  intro X hx hc a b hab J hj v d k hk
  rcases alternative X hx hc a b hab J hj v d k hk with h | h
  · obtain ⟨l,hl⟩ := Code.of_light hx hj h
    exact .inl ⟨_,Code.output_spec hx hl⟩
  · exact .inr h

end TetrominoDeposition.Shells.Interior.BarBand
