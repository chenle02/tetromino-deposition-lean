/- Le Chen. X1b. Unique merging launch of the rightmost optimizers, Chapter 20. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.First

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open CuttingPlanarity
variable {n : Counts} {A B : Sources} {T t u : Time} {p q : History} {c : Layer}

lemma ring_unique (hn : good n) {i j : ℤ} (hi : ring n i t) (hj : ring n j t) : i = j := by
  by_contra e
  exact hj.2.ne ((hn.1 i).2.2.2.2 t hi |>.2 j (Ne.symm e)).symm

lemma last_jump (hn : good n) (hp : path n (pre T) (post 0) p) (t : Time)
    (he : p.site (pre t) ≠ p.site (post t)) :
    ring n (p.site (pre t)) t ∧ p.site (pre t) - 1 ≤ p.site (post t) ∧
      p.site (post t) ≤ p.site (pre t) + 1 := by
  obtain ⟨e,h,a,b⟩ := change_launch (t := -(t:ℝ)) hp.1 he
  exact ⟨((launch_pre hn.1 t _ e).mp h).1,a,b⟩

lemma merger_exists (hn : good n) (hs : Separated A B) (h : rightPair n T A B p q)
    (he : meets n T A B) :
    ∃ r : Time × ℤ × ℤ, r.1 ∈ Ioc 0 T ∧ ring n r.2.2 r.1 ∧
      (r.2.2 = r.2.1 ∨ r.2.2 = r.2.1 + 1) ∧ mergeAt p q r.1 r.2.1 := by
  obtain ⟨t,ht,hlt,eq⟩ := first_step hn hs h he
  by_cases ep : p.site (pre t) = p.site (post t)
  · obtain ⟨hr,hlo,_⟩ := last_jump hn h.2.1.1 t (by omega)
    have line : q.site (pre t) = p.site (pre t) + 1 := by omega
    exact ⟨(t,p.site (pre t),q.site (pre t)),ht,hr,.inr line,rfl,line,eq⟩
  obtain ⟨hr,_,hhi⟩ := last_jump hn h.1.1.1 t ep
  have eq' : q.site (pre t) = q.site (post t) :=
    by_contra fun ne => hlt.ne (ring_unique hn hr (last_jump hn h.2.1.1 t ne).1)
  exact ⟨(t,p.site (pre t),p.site (pre t)),ht,hr,.inl rfl,rfl,by dsimp; omega,eq⟩

lemma meet_post (h : rightPair n T A B p q) (ht : t ≤ T) {i : ℤ} (hi : mergeAt p q t i) :
    p.MeetsAt q none (post t) :=
  CuttingPlanarity.meets h.1.1.1 h.2.1.1 (post_layer _ _)
    ⟨(span_pre ht).2.2.1.trans (pre_le_post _),post_zero _⟩ hi.2.2

lemma merger_order (hn : good n) (h : rightPair n T A B p q) (ht : t ≤ T)
    {i j : ℤ} (hi : mergeAt p q t i) (hj : mergeAt p q u j) : t ≤ u := by
  by_contra! e
  have le : post t ≤ pre u :=
    Prod.Lex.toLex_le_toLex.mpr (.inl (neg_lt_neg (show (u:ℝ) < t by exact_mod_cast e)))
  have eq := tail_eq hn (whole T) h.1 h.2 (meet_post h ht hi) (d := pre u)
    (pre_layer _ _) ⟨le,(pre_le_post _).trans (post_zero _)⟩
  rw [hj.1,hj.2.1] at eq
  omega

theorem firstMerger : FirstMerger := by
  intro n hn T _ A B hs p q h
  constructor
  · intro he
    obtain ⟨⟨t,i,j⟩,ht,hr,hj,hi⟩ := merger_exists hn hs h he
    refine ⟨(t,i,j),⟨ht,hr,hj,hi⟩,?_⟩
    rintro ⟨u,x,y⟩ ⟨hu,hy,_,hx⟩
    change mergeAt p q t i at hi
    change mergeAt p q u x at hx
    have et : t = u := le_antisymm (merger_order hn h ht.2 hi hx) (merger_order hn h hu.2 hx hi)
    subst u
    exact Prod.ext rfl (Prod.ext (hx.1.symm.trans hi.1) (ring_unique hn hy hr))
  rintro ⟨r,⟨ht,_,_,hm⟩,_⟩
  exact (meet_given h).mpr ⟨_,meet_post h ht.2 hm⟩

end TetrominoDeposition.Sh.Vacancy
