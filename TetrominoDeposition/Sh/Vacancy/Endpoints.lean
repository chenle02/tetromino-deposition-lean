/- Le Chen. X1a. Initial and terminal shifts, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Vacancy.History

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open CuttingPlanarity
variable {n m : Counts} {a c d : Layer} {A B : Sources} {T t : Time} {i j : ℤ}

lemma zero_span (hn : good n) (hs : Span a a) {p : History} (hp : path n a a p) :
    p.finish = p.start ∧ pay p = 0 := by
  have e : p.steps = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d hd
    obtain ⟨t,h₁,h₂,_⟩ := step_info hn.1 hs hp hd
    exact (pre_lt_post _).not_ge (h₂.trans h₁)
  simp [finish_delta hp.1,e,pay,CuttingPlanarity.delta]

lemma initial (hn : good n) (T : Time) (A : Sources) (i : ℤ) :
    arrival n A (pre T) (pre T) i = Anchor.top {r | ∃ k, A.site k = i ∧ r = A.offer k} := by
  have hs := span_pre (le_refl T)
  unfold Anchor.arrival
  congr 1
  ext r
  constructor
  · rintro ⟨p,hp,⟨k,hk,rfl⟩,rfl⟩
    obtain ⟨e,h⟩ := zero_span hn hs hp
    exact ⟨k,hk.symm.trans e.symm,by rw [h,add_zero]⟩
  rintro ⟨k,rfl,rfl⟩
  obtain ⟨p,hp,he⟩ := path_exists hn hs (A.site k)
  obtain ⟨e,h⟩ := zero_span hn hs hp
  exact ⟨p,hp,⟨k,he,by rw [h,add_zero]⟩,e.trans he⟩

lemma terminal (hn : good n) (i : ℤ) : Anchor.continuation n (post 0) (post 0) i = ↑(0:ℝ) := by
  have hs : Span (post 0) (post 0) := ⟨post_layer _ _,post_layer _ _,le_rfl,le_rfl⟩
  obtain ⟨v,hv,hm⟩ := cont_max hn hs i
  obtain ⟨p,hp,_,rfl⟩ := hm.1
  rw [hv,(zero_span hn hs hp).2]

lemma best_total (hn : good n) (A : Sources) (hc : IsLayer none c)
    (hi : c ∈ Icc (pre T) (post 0)) :
    IsGreatest (range fun i => arrival n A (pre T) c i + Anchor.continuation n c (post 0) i)
      (↑(maximum n T A) : WithBot ℝ) := by
  obtain ⟨_,_,M,hm,he⟩ := listMaxima n hn A _ _ (full_span T)
  rw [maximum,hm.csSup_eq]
  exact (he c hc hi).1

lemma endpoint {D : Rows} (h : BoundedRows D) (b u w : ℝ)
    (ha : IsGreatest (range fun i => D.A i + D.H (i-1)) (↑u : WithBot ℝ))
    (hb : IsGreatest (range fun i => D.B i + D.H i) (↑w : WithBot ℝ))
    (hs : ∀ i, D.H (i-1) = D.H i ∨ D.A i = ⊥ ∨ D.B i = ⊥) :
    base D b = max u (w+b) := by
  have eq (i : ℤ) : combined D b i + D.H (dest D b i) =
      max (D.A i + D.H (i-1)) (D.B i + D.H i + ↑b) := by
    unfold combined dest
    rw [← max_add_add_right,add_right_comm (D.B i) (↑b)]
    rcases hs i with e|e|e
    · split <;> rw [e]
    · have ne : label D b i ≠ some true := fun hh => (true_iff.mp hh).2 e
      simp [e,ne]
    · by_cases he : D.A i = ⊥
      · simp [he,e]
      have hw : label D b i = some true := true_iff.mpr ⟨by simp [e],he⟩
      simp [hw,e]
  apply WithBot.coe_inj.mp
  rw [← h.base_eq,WithBot.coe_max,WithBot.coe_add]
  refine le_antisymm ((value_le h b _).mpr fun i => ?_) (max_le ?_ ?_)
  · rw [eq]
    exact max_le_max (ha.2 ⟨i,rfl⟩) (add_le_add_left (hb.2 ⟨i,rfl⟩) _)
  · obtain ⟨i,hi⟩ := ha.1
    have e := (value_le h b _).mp le_rfl i
    dsimp only at hi
    rw [eq,hi] at e
    exact (le_max_left _ _).trans e
  · obtain ⟨i,hi⟩ := hb.1
    have e := (value_le h b _).mp le_rfl i
    dsimp only at hi
    rw [eq,hi] at e
    exact (le_max_right _ _).trans e

lemma start_value (hn : good n) (T : Time) (hs : Separated A B) (b : ℝ) :
    base (rows n T A B (face T 0)) b = max (maximum n T (left A)) (maximum n T B + b) := by
  rw [face,ite_eq_left rfl]
  have hc : IsLayer none (pre T) := pre_layer _ _
  have hi : pre T ∈ Icc (pre T) (post 0) := ⟨le_rfl,(full_span T).2.2.1⟩
  refine endpoint (bounded hn A B hc hi) b _ _ ?_ (best_total hn B hc hi) ?_
  · have e (i : ℤ) : arrival n A (pre T) (pre T) i =
        arrival n (left A) (pre T) (pre T) (i-1) := by
      simp [initial hn,left]
    have hr := best_total hn (left A) hc hi
    constructor
    · obtain ⟨i,hi'⟩ := hr.1
      exact ⟨i+1,by simp only [rows,e,add_sub_cancel_right];exact hi'⟩
    rintro _ ⟨i,rfl⟩
    exact hr.2 ⟨i-1,by simp only [rows,e]⟩
  intro i
  right
  by_cases e : arrival n A (pre T) (pre T) i = ⊥
  · exact .inl e
  right
  by_contra h
  obtain ⟨_,p,_,hp,⟨k,hk,_⟩,hpi⟩ := attained hn A e
  obtain ⟨_,q,_,hq,⟨l,hl,_⟩,hqi⟩ := attained (a := pre T) (c := pre T) (x := i) hn B h
  have he := (zero_span hn (span_pre (le_refl T)) hp).1
  have hf := (zero_span hn (span_pre (le_refl T)) hq).1
  have := hs k l
  omega

lemma end_value (hn : good n) (hT : 0 < T) (A B : Sources) (b : ℝ) :
    base (rows n T A B (face T T)) b = max (maximum n T A) (maximum n T B + b) := by
  rw [face,ite_eq_right hT.ne',tsub_self]
  have hc : IsLayer none (post 0) := post_layer _ _
  have hi : post 0 ∈ Icc (pre T) (post 0) := ⟨(full_span T).2.2.1,le_rfl⟩
  refine endpoint (bounded hn A B hc hi) b _ _ ?_ (best_total hn B hc hi)
    (fun i => .inl ((terminal hn (i-1)).trans (terminal hn i).symm))
  simpa only [rows,terminal hn] using best_total hn A hc hi

end TetrominoDeposition.Sh.Vacancy
