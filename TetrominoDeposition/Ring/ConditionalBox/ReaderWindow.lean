/-
Le Chen. Reading one confined path bound from an enclosing window. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalBox.ReaderRoute
public import TetrominoDeposition.Ring.DyadicBox.Charge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Box

open Graphical Confined Lift

open scoped Classical in
def clipData (J : Set ℤ) (a b : Time) (D : Data) (o : Cell.Observation) : ℕ :=
  let (p,u,v) := o
  if u ≤ v ∧ Ioc u v ⊆ (if p.1 ∈ J then Ioc a b else ∅) then D o else 0

lemma clipData_meas (J : Set ℤ) (a b : Time) : Measurable (clipData J a b) := by
  apply Measurable.of_eval
  rintro ⟨p,u,v⟩
  classical
  by_cases h : u ≤ v ∧ Ioc u v ⊆ (if p.1 ∈ J then Ioc a b else ∅)
  · simp only [clipData,h,true_and,↓reduceIte]
    exact measurable_pi_apply _
  · simp only [clipData,h,↓reduceIte]
    exact measurable_const

lemma clipData_local {s t a b : Time} (hs : s ≤ a) (ht : b ≤ t) (J : Set ℤ)
    (n : Counts) (m : Cell.Bits) :
    clipData J a b (localData J s t id n m) = localData J a b id n m := by
  classical
  funext o
  rcases o with ⟨p,u,v⟩
  have hsub : (if p.1 ∈ J then Ioc a b else ∅) ⊆ (if p.1 ∈ J then Ioc s t else ∅) := by
    split
    · exact Ioc_subset_Ioc hs ht
    · exact Subset.refl _
  dsimp only [clipData,localData,Cell.region]
  by_cases h : u ≤ v ∧ Ioc u v ⊆ (if p.1 ∈ J then Ioc a b else ∅)
  · have he := And.intro h.1 (h.2.trans hsub)
    simp only [h,he,true_and,↓reduceIte]
  · simp only [h,↓reduceIte]

def paidTest (J : Set ℤ) (v d E : ℝ) (a b : Time) : Set Data :=
  clipData J a b ⁻¹' (routeTest J a b (fun x y q _ => ¬ bound v d E a b x y q))ᶜ

lemma paidTest_meas (J : Set ℤ) (v d E : ℝ) (a b : Time) :
    MeasurableSet (paidTest J v d E a b) :=
  clipData_meas J a b (routeTest_meas _ _ _ _).compl

lemma paidTest_iff {s t a b : Time} (hs : s ≤ a) (ht : b ≤ t) (J : Set ℤ)
    (v d E : ℝ) (n : Counts) (m : Cell.Bits) (hn : regular n) :
    localData J s t id n m ∈ paidTest J v d E a b ↔ paid n m J v d a b E := by
  rw [paidTest,mem_preimage,clipData_local hs ht,mem_compl_iff,routeTest_iff _ _ _ _ _ _ hn]
  constructor
  · rintro h x y q _ hv ⟨cs,hr,rfl⟩
    by_contra he
    exact h ⟨x,y,q,cs,hv,hr,he⟩
  · rintro h ⟨x,y,q,cs,hv,hr,he⟩
    exact he (h x y q _ hv ⟨cs,hr,rfl⟩)

end TetrominoDeposition.Ring.Box
