/- Le Chen. X1b. Joint readers and the two bounds, Chapter 20. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.Gains
public import TetrominoDeposition.Sh.VacancyLaws.Tests

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open Observe Exchange

lemma balance_at (ha : AnchorVacancy) {T : Time} (ht : 0 < T) {A B : Sources}
    (sep : Separated A B) {n : Counts} (hn : good n) (s : ℝ) :
    Balance (atAge n T A B s) :=
  ((ha.2 n hn T ht A B sep).1 _ (face_span T s).1 (face_span T s).2).2.2.2

theorem joint (ha : AnchorVacancy) (T : Time) (ht : 0 < T)
    (A B : Sources) (sep : Separated A B) :
    Joint T A B ∧ ∀ n, good n → ∀ o : Cut, o.1 ∈ Ioo 0 (T : ℝ) →
      0 ≤ X n T A B o ∧ 0 ≤ Y n T A B o ∧ Y n T A B o ≤ 2 := by
  let w := scan T A B sep ht ha
  have suf : Version T (fun n a => suffixSum (atAge n T A B a)) := by
    refine sumVersion (f := fun i n a b =>
      last (atAge n T A B a) b i - base (atAge n T A B a) b)
      (fun i => subVersion (lastVersion w i) (baseVersion w)) ?_
    intro z hz
    obtain ⟨S,hS⟩ := (balance_at ha ht sep hz.1 z.2.1).1
    exact ⟨S,fun i hi => sub_eq_zero.mpr (hS _ i hi).1⟩
  have pref : Version T (fun n a => prefixSum (atAge n T A B a)) := by
    refine sumVersion (f := fun i n a b =>
      first (atAge n T A B a) b i - base (atAge n T A B a) b)
      (fun i => subVersion (firstVersion w i) (baseVersion w)) ?_
    intro z hz
    obtain ⟨S,hS⟩ := (balance_at ha ht sep hz.1 z.2.1).1
    exact ⟨S,fun i hi => sub_eq_zero.mpr (hS _ i hi).2.1⟩
  refine ⟨⟨fun i => ?_,baseVersion w,suf,pref,subVersion suf pref,?_⟩,?_⟩
  · exact ⟨toScore (w.a i),toScore (w.b i),toScore (w.h i),
      toScore (w.shift measurable_price i),firstVersion w i,lastVersion w i,
      gainVersion w i,xVersion w i,yVersion T A B i⟩
  · refine sumVersion (f := fun i n a b => gain (atAge n T A B a) i b)
      (gainVersion w) ?_
    intro z hz
    obtain ⟨S,hS⟩ := (balance_at ha ht sep hz.1 z.2.1).1
    exact ⟨S,fun i hi => (hS _ i hi).2.2⟩
  · intro n hn o _
    refine ⟨((balance_at ha ht sep hn o.1).2.2.1 o.2).2,?_⟩
    unfold Y
    split_ifs <;> norm_num

end TetrominoDeposition.Sh.Vacancy
