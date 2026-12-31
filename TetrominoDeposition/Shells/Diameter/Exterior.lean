/-
Le Chen. Exterior witnesses persist under insertions in the test region. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Threshold
public import TetrominoDeposition.Shells.Diameter.SplicePersist

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

variable {X Y : AxisZ} {S : Scales} {U : Region} {I : Set ℤ} {f : Price}
  {a T b z t u s d v A H D : ℝ} {floor : Option ℝ} {p q : History}

lemma Clears.mono (h : Clears a T f U floor X s) (hs : s ≤ d) :
    Clears a T f U floor X d :=
  ⟨fun _ hy => (h.1 _ hy).trans hs,fun p r hp hu => (h.2 p r hp hu).trans hs⟩

lemma Clears.persist {j : ℝ} {w : Cell.Tag}
    (h : Clears a T f U floor X s)
    (hj : j ∈ Icc U.lo U.hi) (hw : w.1 ∈ U.sites)
    (hnew : ∀ r z, Launch Y r z ↔ Launch X r z ∨ (r = j ∧ z = w)) :
    Clears a T f U floor Y s := by
  refine ⟨h.1,?_⟩
  rintro p x ⟨hp,hx⟩ hu
  refine h.2 p x ⟨splice_persist hp ?_,hx⟩ hu
  intro r _ _ e
  rw [hnew]
  refine ⟨fun h => h.resolve_right ?_,Or.inl⟩
  rintro ⟨rfl,rfl⟩
  apply hu (before r) (Or.inl rfl) _ hw
  constructor
  · rcases hj.1.eq_or_lt with he|he
    · rw [he]
    · exact (show before U.lo < before r from Prod.Lex.lt_iff.mpr (.inl he)).le
  · rcases hj.2.eq_or_lt with he|he
    · rw [he]
      exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,show (0:Fin 3) ≤ 2 by decide⟩)
    · exact (show before r < after U.hi from Prod.Lex.lt_iff.mpr (.inl he)).le

lemma Bridge.persist {j : ℝ} {w : Cell.Tag}
    (h : Bridge a T f U floor b u t I s X)
    (hj : j ∈ Icc U.lo U.hi) (hw : w.1 ∈ U.sites)
    (hr : j ∈ Ioo u (u+t))
    (hnew : ∀ r z, Launch Y r z ↔ Launch X r z ∨ (r = j ∧ z = w)) :
    Bridge a T f U floor b u t I s Y := by
  obtain ⟨p,q,hp,hq,hi,hj',r,hf,hc⟩ := h
  refine ⟨p,q,splice_unaffected hnew hp ?_,splice_unaffected hnew hq ?_,
    hi,hj',r,hf,hc.persist hj hw hnew⟩
  · exact fun _ h => ((show before u < after j from Prod.Lex.lt_iff.mpr (.inl hr.1)).not_ge h).elim
  · exact fun h => ((show before j < before (u+t) from
      Prod.Lex.lt_iff.mpr (.inl hr.2)).not_ge h).elim

end TetrominoDeposition.Shells.Diameter
