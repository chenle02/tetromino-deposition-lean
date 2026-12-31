/- Le Chen. X1b. Joint versions for the priced arrays. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.Scripts

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open Exchange.PriceIdentity MeasureTheory
namespace Observe

variable {E : Type*} [MeasurableSpace E] {G : Set E}

structure Scan (G : Set E) (D : E → Rows) where
  a : ∀ i, RWbMeas G (fun z => (D z).A i)
  b : ∀ i, RWbMeas G (fun z => (D z).B i)
  h : ∀ i, RWbMeas G (fun z => (D z).H i)
  fa : ∀ z ∈ G, (live (D z).A).Finite
  fb : ∀ z ∈ G, (live (D z).B).Finite

variable {D : E → Rows} {r : E → ℝ} {F : E → Scores}

def realW (hr : Measurable r) : RWbMeas G (fun z => ↑(r z)) :=
  ⟨∅,r,MeasurableSet.empty,hr,by simp,by simp⟩

def launchW (hF : ∀ i, RWbMeas G (fun z => F z i)) (j i : ℤ) :
    RWbMeas G (fun z => launch j (F z) i) := by
  let p := (hF j).addW (RWbMeas.constW 1)
  by_cases e : i = j
  · exact p.congr (fun _ _ => by simp [launch,e])
  by_cases he : i = j-1 ∨ i = j+1
  · exact ((hF i).maxW p).congr (fun _ _ => by simp [launch,e,he])
  exact (hF i).congr (fun _ _ => by simp [launch,e,he])

def backwardW (hF : ∀ i, RWbMeas G (fun z => F z i)) (j i : ℤ) :
    RWbMeas G (fun z => backward j (F z) i) := by
  by_cases e : i = j
  · exact (((hF j).addW (.constW 1)).maxW (((hF (j-1)).addW (.constW 1)).maxW
      ((hF (j+1)).addW (.constW 1)))).congr (fun _ _ => by simp [backward,e])
  exact (hF i).congr (fun _ _ => by simp [backward,e])

lemma finite_after {f : Scores} (h : (live f).Finite) (j : ℤ) : (live (launch j f)).Finite := by
  refine (h.union (show ({j-1,j,j+1} : Set ℤ).Finite by simp)).subset ?_
  intro i hi
  by_cases e : i ∈ ({j-1,j,j+1} : Set ℤ)
  · exact .inr e
  left
  simp at e
  simpa [live,launch,e.1,e.2.1,e.2.2] using hi

def Scan.up (s : Scan G D) (j : ℤ) : Scan G (fun z => update (D z) j) :=
  ⟨launchW (F := fun z => (D z).A) s.a j,launchW (F := fun z => (D z).B) s.b j,
   s.h,fun z hz => finite_after (s.fa z hz) j,fun z hz => finite_after (s.fb z hz) j⟩

def Scan.mix (s : Scan G D) (hr : Measurable r) (i : ℤ) :
    RWbMeas G (fun z => combined (D z) (r z) i) :=
  (s.a i).maxW ((s.b i).addW (realW hr))

lemma Scan.left (s : Scan G D) (hr : Measurable r) (i : ℤ) :
    RelMeas G (fun z => label (D z) (r z) i = some true) := by
  apply ((s.mix hr i).neBotRel.and ((s.a i).ltRel ((s.b i).addW (realW hr))).not).congr
  intro z _
  unfold label
  split_ifs <;> simp_all

def Scan.shift (s : Scan G D) (hr : Measurable r) (i : ℤ) :
    RWbMeas G (fun z => hat (D z) (r z) i) :=
  RelJM.shiftArrRW (F := fun z => combined (D z) (r z)) (lab := fun z => label (D z) (r z))
    (s.mix hr) (s.left hr) i

lemma Scan.finite (s : Scan G D) (z : E) (hz : z ∈ G) (b : ℝ) : (live (hat (D z) b)).Finite := by
  have hf := (s.fa z hz).union (s.fb z hz)
  apply (hf.union (hf.image (fun i => i-1))).subset
  apply shiftArr_support_subset (F := combined (D z) b) (lab := label (D z) b)
  intro i hi
  simp [combined] at hi
  simp [live]
  tauto

def Scan.valueW (s : Scan G D) (hr : Measurable r) {H : E → Scores}
    (hH : ∀ i, RWbMeas G (fun z => H z i)) :
    RWbMeas G (fun z => value (hat (D z) (r z)) (H z)) :=
  gSupRW (F := fun z => hat (D z) (r z)) (H := H) (s.shift hr) hH fun z hz =>
    ⟨(s.finite z hz (r z)).toFinset,fun _ hi => (s.finite z hz _).mem_toFinset.mpr hi⟩

def Scan.baseW (s : Scan G D) (hr : Measurable r) :=
  s.valueW hr (H := fun z => (D z).H) s.h

def Scan.lastW (s : Scan G D) (hr : Measurable r) (j : ℤ) :=
  s.valueW hr (H := fun z => backward j (D z).H)
    (backwardW (F := fun z => (D z).H) s.h j)

end Observe

end TetrominoDeposition.Sh.Vacancy
