/- Le Chen. X1a. Arrival supports, ordered winners and values at cuts. -/
module

public import TetrominoDeposition.Sh.Vacancy.Integral
public import TetrominoDeposition.Sh.Anchor.Extremes

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open CuttingPlanarity
variable {n m : Counts} {a c d : Layer} {A B : Sources} {T t : Time} {i j : ℤ}

lemma full_span (T : Time) : Span (pre T) (post 0) :=
  ⟨pre_layer _ _,post_layer _ _,(pre_le_post T).trans (post_zero _),le_rfl⟩

lemma attained (hn : good n) (A : Sources) {x : ℤ} (h : arrival n A a c x ≠ ⊥) :
    ∃ (v : ℝ) (p : History), arrival n A a c x = ↑v ∧
      path n a c p ∧ fromList A p v ∧ p.finish = x := by
  rcases arrival_best hn A a c x with ⟨_,e⟩|⟨v,hv,e⟩
  · exact (h e).elim
  obtain ⟨p,hp,hs,hf⟩ := hv.1
  exact ⟨v,p,e,hp,hs,hf⟩

lemma arrival_finite (hn : good n) (A : Sources) (a c : Layer) :
    (live (arrival n A a c)).Finite := by
  apply ((offered_finite hn A a c).image History.finish).subset
  intro x hx
  obtain ⟨v,p,_,hp,hs,hf⟩ := attained hn A hx
  exact ⟨p,⟨hp,v,hs⟩,hf⟩

lemma bounded (hn : good n) (A B : Sources) (hc : IsLayer none c)
    (hi : c ∈ Icc (pre T) (post 0)) : BoundedRows (rows n T A B c) := by
  refine ⟨arrival_finite hn _ _ _,arrival_finite hn _ _ _,?_,?_⟩
  · have hs : Span (pre T) c := ⟨pre_layer _ _,hc,hi.1,hi.2⟩
    obtain ⟨v,hv⟩ := totals_max hn A hs
    obtain ⟨p,hp,hv'⟩ := hv.1
    exact ⟨p.finish,ne_bot_of_gt ((WithBot.bot_lt_coe v).trans_le
      (arrival_le (arrival_best hn A _ _ _) ⟨p,hp,hv',rfl⟩))⟩
  intro i
  obtain ⟨v,hv,_⟩ := cont_max hn (show Span c (post 0) from
    ⟨hc,post_layer _ _,hi.2,le_rfl⟩) i
  change Anchor.continuation n c (post 0) i ≠ ⊥
  simp [hv]

lemma total_at (hn : good n) (A : Sources) (hc : IsLayer none c)
    (hi : c ∈ Icc (pre T) (post 0)) :
    value (arrival n A (pre T) c) (continuation n c (post 0)) = ↑(maximum n T A) := by
  obtain ⟨_,_,M,hm,he⟩ := listMaxima n hn A _ _ (full_span T)
  rw [maximum,hm.csSup_eq]
  exact (he c hc hi).1.csSup_eq

lemma ordered (hn : good n) (hab : Span (pre T) c) (hs : Separated A B) (b : ℝ) :
    Sorted (rows n T A B c) b := by
  intro i j hi hj
  obtain ⟨ei,hnA⟩ := true_iff.mp hi
  have ej := false_iff.mp hj
  change arrival n B (pre T) c i + ↑b ≤ arrival n A (pre T) c i at ei
  change arrival n A (pre T) c j < arrival n B (pre T) c j + ↑b at ej
  have hnB : arrival n B (pre T) c j ≠ ⊥ := by
    intro h; simp [h] at ej
  obtain ⟨u,p,eu,hp,⟨k,hk,rfl⟩,hpi⟩ :=
    attained (a := pre T) (c := c) (x := i) hn A hnA
  obtain ⟨v,q,ev,hq,⟨l,hl,rfl⟩,hqj⟩ := attained hn B hnB
  by_contra! hji
  have g := ((geometry n hn).2 _ _ hab).2 p q hp hq
  obtain ⟨d,hd⟩ := g.1 (by rw [hk,hl]; exact (hs k l).le) (by rwa [hpi,hqj])
  obtain ⟨hp',hq',eq⟩ := g.2 d hd
  obtain ⟨_,hs₁,hf₁,_⟩ := meet_join (geometry n hn).1 hp hq hd
  obtain ⟨_,hs₂,hf₂,_⟩ := meet_join (geometry n hn).1 hq hp (meet_symm hd)
  have hu := arrival_le (arrival_best hn A _ _ j)
    ⟨_,hp',⟨k,hs₁.trans hk,rfl⟩,hf₁.trans hqj⟩
  have hv := arrival_le (arrival_best hn B _ _ i)
    ⟨_,hq',⟨l,hs₂.trans hl,rfl⟩,hf₂.trans hpi⟩
  have hv' := (add_le_add_left hv (↑b : WithBot ℝ)).trans ei
  have hu' := hu.trans_lt ej
  rw [eu,← WithBot.coe_add,WithBot.coe_le_coe] at hv'
  rw [ev,← WithBot.coe_add,WithBot.coe_lt_coe] at hu'
  linarith only [eq,hv',hu']

end TetrominoDeposition.Sh.Vacancy
