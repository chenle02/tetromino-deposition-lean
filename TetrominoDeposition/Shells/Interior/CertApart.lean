/-
Le Chen. Disjoint paths have disjoint requests at every sufficiently fine resolution.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertGap

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

variable {p q : History} {X : AxisZ} {a b : ℝ} {n : ℕ} {J : Finset ℤ}

lemma certTimes_disjoint (hx : RegularAxis X) (hp : p.Valid X none) (hq : q.Valid X none)
    (ha : p.Apart q none) : Disjoint (certTimes p) (certTimes q) := by
  refine Set.disjoint_left.mpr ?_
  rintro t ⟨d,hd,rfl⟩ ⟨e,he,ht⟩
  exact Selected.apart_times hx hp hq ha d e hd he ht.symm

lemma pathCert_disjoint (hx : RegularAxis X) (hp : p.Valid X none) (hq : q.Valid X none)
    (ha : p.Apart q none) (hab : a < b)
    (hg : CertGap (certTimes p ∪ certTimes q) ((b-a)/n)) (c : GridCoord n J)
    (h₁ : pathCert a b n J p c ≠ none) (h₂ : pathCert a b n J q c ≠ none) : False := by
  obtain ⟨_,ht,d,hd,rfl,_⟩ := pathCert_flagged h₁
  obtain ⟨_,hs,e,he,rfl,_⟩ := pathCert_flagged h₂
  exact Selected.apart_times hx hp hq ha d e hd he
    (hg.same hab c.1 (.inl (certTimes_mem hd)) (.inr (certTimes_mem he)) ht hs)

end TetrominoDeposition.Shells.Interior
