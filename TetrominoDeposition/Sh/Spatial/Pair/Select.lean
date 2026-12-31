/-
Le Chen. E:sh-variance-6, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Spatial.Gains.Peak
public import TetrominoDeposition.Sh.Spatial.Gains.Reader
public import TetrominoDeposition.Sh.Contacts.Time

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.AnchorMoment.PairBound

open Graphical
universe u

open Contacts.Reader

private lemma pick (A : ℤ → Set Counts) (hm : ∀ i, MeasurableSet (A i)) :
    ∃ W : Counts → ℤ, Measurable W ∧ ∀ x, (∃ i, x ∈ A i) → x ∈ A (W x) := by
  classical
  obtain ⟨f,hf⟩ := exists_surjective_nat ℤ
  let p (x : Counts) (k : ℕ) := x ∈ A (f k) ∨ ¬∃ i, x ∈ A i
  have hp (x : Counts) : ∃ k, p x k := by
    by_cases he : ∃ i, x ∈ A i
    · obtain ⟨i,hi⟩ := he
      obtain ⟨k,rfl⟩ := hf i
      exact ⟨k,.inl hi⟩
    exact ⟨0,.inr he⟩
  have h : Measurable (fun x => Nat.find (hp x)) :=
    measurable_find hp fun k => (hm (f k)).union (test_exists hm).compl
  exact ⟨fun x => f (Nat.find (hp x)),(measurable_of_countable f).comp h,
    fun x hx => (Nat.find_spec (hp x)).resolve_right (not_not.mpr hx)⟩

def seam (x : Counts) (t s : Time) (n : ℕ) (a k : ℤ) : Prop :=
  Contacts.opposite (arrival x t s n a k) (arrival x t s n a (k+1))

/-- Fix the two measurable choices before charging any site. -/
lemma choices {s t : Time} (hst : s ≤ t) (n : ℕ) (a : ℤ) :
    ∃ K W : Counts → ℤ, Measurable K ∧ Measurable W ∧
      (∀ x, good x → (∃ k, seam x t s n a k) → seam x t s n a (K x)) ∧
      ∀ x, good x → total x t s n a (W x) = ↑(optimum x t n a) := by
  let l := labels t [(0,0)] [(n,0)] a
  let v := value t [(0,0)] [(n,0)] a
  let r := fun x : Counts => (x,(s:ℝ))
  have mr : Measurable r := measurable_id.prodMk measurable_const
  let A := fun k : ℤ => {z : Record | Contacts.opposite (l k z) (l (k+1) z)}
  let B := fun k : ℤ => {z : Record | ∀ i, v i z ≤ v k z}
  have mA (k : ℤ) : MeasurableSet (A k) :=
    (labels_read t [(0,0)] [(n,0)] a k) (fun z p => Contacts.opposite p (l (k+1) z))
      fun p => (labels_read t [(0,0)] [(n,0)] a (k+1))
        (fun _ q => Contacts.opposite p q) fun _ => test_const _
  have mB (k : ℤ) : MeasurableSet (B k) :=
    test_forall fun i => (value_read t [(0,0)] [(n,0)] a i) (fun z u => u ≤ v k z)
      fun u => (value_read t [(0,0)] [(n,0)] a k) (fun _ y => u ≤ y) fun _ => test_const _
  obtain ⟨K,mK,hK⟩ := pick (fun i => r ⁻¹' A i) (fun i => mr (mA i))
  obtain ⟨W,mW,hW⟩ := pick (fun i => r ⁻¹' B i) (fun i => mr (mB i))
  have hl (x) (hx : good x) (i) : l i (r x) = arrival x t s n a i := by
    simp only [l,r,labels,arrive,arrival,Contacts.priced,Contacts.arrivalScore,
      Real.toNNReal_coe,read_best_eq pathMaxima hx hst le_rfl]
  have hv (x) (hx : good x) (i) : v i (r x) = total x t s n a i := by
    unfold v value
    rw [show labels t [(0,0)] [(n,0)] a i (r x) = _ from hl x hx i]
    simp only [r,Real.toNNReal_coe,read_free_eq pathMaxima scoreMaxima hx hst]
    rfl
  refine ⟨K,W,mK,mW,?_,?_⟩
  · intro x hx he
    specialize hK x
    simp only [mem_preimage,A,mem_ofPred_eq,hl x hx] at hK
    exact hK he
  · intro x hx
    specialize hW x
    simp only [mem_preimage,B,mem_ofPred_eq,hv x hx] at hW
    obtain ⟨⟨k,hk⟩,hu⟩ := Gains.peak hx hst n a
    refine le_antisymm (hu (mem_range_self (W x))) ?_
    have he := hW ⟨k,fun i => (hu (mem_range_self i)).trans_eq hk.symm⟩ k
    exact hk.symm.trans_le he

lemma contact_set {s t : Time} (hs : 0 < s) (hst : s ≤ t) (n : ℕ) (a : ℤ) (h : ℝ) :
    ∃ E : Set Counts, MeasurableSet E ∧ ∀ x, good x → (x ∈ E ↔ contact x t s n a h) := by
  obtain ⟨V,mV,hV⟩ := Contacts.contact_reader pathMaxima scoreMaxima t [(0,0)] [(n,0)] a h
  have m : Measurable (fun x : Counts => (x,(s:ℝ))) := measurable_id.prodMk measurable_const
  refine ⟨_,m mV,fun x hx => ?_⟩
  simpa only [mem_preimage,contact,Real.toNNReal_coe] using hV x hx s ⟨hs,hst⟩

end TetrominoDeposition.Sh.AnchorMoment.PairBound
