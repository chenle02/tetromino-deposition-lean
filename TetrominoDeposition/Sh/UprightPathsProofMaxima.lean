/-
Le Chen. I10a. Missing pairs and finite lists of free or paired offers, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPathsProofGeometry

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.PathProof

open Graphical Shells CuttingPlanarity
open Anchor (pre post axis Span)

variable {n m : Counts} {a b c : Layer} {p q : History} {s t : Time}

variable {k : ℕ} {pairs : Bool} {A : Tickets k} {r : ℝ}

lemma entry_iff : scored (price pairs A) p r ↔
    ∃ i, p.start = (A.1 i).1 ∧ (pairs → p.finish = (A.1 i).2) ∧ r = A.2 i + pay p := by
  cases pairs
  · constructor
    · rintro ⟨_,⟨s,t,⟨i,hs,he⟩,ht,rfl⟩,rfl⟩
      obtain rfl := WithBot.coe_inj.mp ht
      exact ⟨i,hs.symm,by simp,by rw [he,add_zero]⟩
    · rintro ⟨i,hs,_,rfl⟩
      exact ⟨_,⟨_,0,⟨i,hs.symm,rfl⟩,rfl,(add_zero _).symm⟩,rfl⟩
  · constructor
    · rintro ⟨_,⟨i,h,rfl⟩,rfl⟩
      exact ⟨i,congrArg Prod.fst h.symm,fun _ => congrArg Prod.snd h.symm,rfl⟩
    · rintro ⟨i,hs,hf,rfl⟩
      exact ⟨_,⟨i,Prod.ext hs.symm (hf rfl).symm,rfl⟩,rfl⟩

lemma free_iff : scored (price false A) p r ↔
    ∃ i, p.start = (A.1 i).1 ∧ r = A.2 i + pay p := by
  simp [entry_iff]

lemma offered_finite (hn : good n) (a b : Layer) (pairs : Bool) (A : Tickets k) :
    {p | path n a b p ∧ ∃ r, scored (price pairs A) p r}.Finite := by
  apply (Set.finite_iUnion (fun i => Anchor.paths_finite hn a b (A.1 i).1)).subset
  rintro p ⟨hp,r,hr⟩
  obtain ⟨i,hs,_⟩ := entry_iff.mp hr
  exact mem_iUnion.mpr ⟨i,hp,hs⟩

lemma totals_finite (hn : good n) (a b : Layer) (pairs : Bool) (A : Tickets k) :
    (totals n a b (price pairs A)).Finite := by
  apply (Set.finite_iUnion (fun i =>
    (Anchor.paths_finite hn a b (A.1 i).1).image (fun p => A.2 i + pay p))).subset
  rintro r ⟨p,hp,hr⟩
  obtain ⟨i,hs,_,rfl⟩ := entry_iff.mp hr
  exact mem_iUnion.mpr ⟨i,p,⟨hp,hs⟩,rfl⟩

lemma best_top {S : Set ℝ} (h : S.Finite) : Best S (Anchor.top S) := by
  rcases S.eq_empty_or_nonempty with e|e
  · exact .inl ⟨e,by simp [e,Anchor.top]⟩
  · have h' := e.isGreatest_csSup h
    exact .inr ⟨_, h', Anchor.top_max h'⟩

lemma free_max (hn : good n) (hab : Span a b) (A : Tickets k) (hk : 0 < k) :
    ∃ M, IsGreatest (totals n a b (price false A)) M := by
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨p,hp,hs⟩ := Anchor.path_exists hn hab (A.1 i).1
  have he : (totals n a b (price false A)).Nonempty :=
    ⟨_,p,hp,free_iff.mpr ⟨i,hs,rfl⟩⟩
  exact ⟨_,he.isGreatest_csSup (totals_finite hn a b false A)⟩

lemma wins_iff {f : Price} : contender n a b f 0 p ↔
    path n a b p ∧ ∃ v, scored f p v ∧ IsGreatest (totals n a b f) v := by
  constructor
  · rintro ⟨hp,r,M,hs,hm,hd⟩
    have e := le_antisymm (hm.2 ⟨p,hp,hs⟩) (sub_nonpos.mp hd)
    exact ⟨hp,r,hs,e.symm ▸ hm⟩
  · rintro ⟨hp,r,hs,hm⟩
    exact ⟨hp,r,r,hs,hm,by simp⟩

theorem maxima : Maxima := by
  intro n hn a b _
  constructor
  · intro y x v
    let S := {r | ∃ p, path n a b p ∧ p.start = x ∧ p.finish = y ∧ pay p = r}
    have hs : S.Finite := ((Anchor.paths_finite hn a b x).image pay).subset (by
      rintro r ⟨p,hp,hi,_,rfl⟩
      exact ⟨p,⟨hp,hi⟩,rfl⟩)
    rcases best_top hs with ⟨he,ht⟩|⟨r,hr,ht⟩
    · change passage n a b y x = ⊥ at ht
      refine .inl ⟨by rw [least,ht]; rfl,ht,?_⟩
      rintro ⟨p,hp,hi,hf⟩
      exact (notMem_empty (pay p)) (he ▸ (show pay p ∈ S from ⟨p,hp,hi,hf,rfl⟩))
    · obtain ⟨p,hp,hi,hf,rfl⟩ := hr.1
      change passage n a b y x = ↑(pay p) at ht
      refine .inr ⟨p,hp,hi,hf,ht,?_,fun q hq h₁ h₂ => hr.2 ⟨q,hq,h₁,h₂,rfl⟩⟩
      rw [least,ht,cost,History.duration,hp.2.1,hp.2.2]
      rfl
  · intro k pairs A
    refine ⟨best_top (totals_finite hn a b pairs A),?_⟩
    intro c _ _ l
    apply ((offered_finite hn a b pairs A).image (fun p => p.site c)).subset
    rintro _ ⟨p,⟨hp,r,M,hs,_⟩,rfl⟩
    exact ⟨p,⟨hp,r,hs⟩,rfl⟩

end TetrominoDeposition.Sh.Upright.PathProof
