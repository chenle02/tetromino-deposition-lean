/- Le Chen. X1a. Offer and continuation tests across an instant. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.VacancyTarget
public import TetrominoDeposition.Sh.Anchor.Lists

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open CuttingPlanarity
variable {n m : Counts} {a c d : Layer} {A B : Sources} {T t : Time} {i j : ℤ}

def edge (n : Counts) (t : Time) (x y : ℤ) (q : ℝ) : Prop :=
  if ring n x t then |y-x| ≤ 1 ∧ q = 1 else y = x ∧ q = 0

lemma edge_iff (hn : good n) (t : Time) (x y : ℤ) (q : ℝ) :
    edge n t x y q ↔ ∃ p, path n (pre t) (post t) p ∧ p.start = x ∧ (y,q) = (p.finish,pay p) := by
  change _ ↔ (y,q) ∈ {w | ∃ p, path n (pre t) (post t) p ∧ p.start = x ∧ w = (p.finish,pay p)}
  rw [instant hn.1]
  unfold edge
  split <;> simp

lemma arrival_step (hn : good n) (ht : t ≤ T) (A : Sources) (y : ℤ) (v : WithBot ℝ) :
    arrival n A (pre T) (post t) y ≤ v ↔
      ∀ x q, edge n t x y q → arrival n A (pre T) (pre t) x + ↑q ≤ v := by
  constructor
  · intro h x q he
    obtain ⟨p,hp,hx,heq⟩ := (edge_iff hn _ _ _ _).mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    rcases arrival_best hn A (pre T) (pre t) x with ⟨_,e⟩|⟨w,hw,e⟩
    · simp [e]
    obtain ⟨r,hr,⟨k,hk,rfl⟩,hf⟩ := hw.1
    obtain ⟨hu,huf,_⟩ := glue hr hp (hf.trans hx.symm)
    rw [e,← WithBot.coe_add]
    apply le_trans _ h
    exact arrival_le (arrival_best hn A _ _ _)
      ⟨_,hu,⟨k,hk,by rw [pay_join,add_assoc]⟩,huf⟩
  intro h
  rcases arrival_best hn A (pre T) (post t) y with ⟨_,e⟩|⟨w,hw,e⟩
  · simp [e]
  obtain ⟨p,hp,⟨k,hk,rfl⟩,hf⟩ := hw.1
  have hc : IsLayer none (pre t) := pre_layer _ _
  have hi : pre t ∈ Icc (pre T) (post t) := ⟨(span_pre ht).2.2.1,pre_le_post _⟩
  obtain ⟨hl,hr,he,hls,hrf⟩ := cut_path hp hc hi
  have hh := h (p.site (pre t)) (pay (p.restrict (pre t) (post t)))
    ((edge_iff hn _ _ _ _).mpr ⟨_,hr,rfl,Prod.ext (hf.symm.trans hrf.symm) rfl⟩)
  have h₁ := arrival_le (arrival_best hn A _ _ _) ⟨_,hl,⟨k,hls.trans hk,rfl⟩,he⟩
  rw [e,pay_split hp (on_path hp hc hi),← add_assoc,WithBot.coe_add]
  exact (add_le_add_left h₁ _).trans hh

lemma cont_step (hn : good n) (t : Time) (x : ℤ) (v : WithBot ℝ) :
    Anchor.continuation n (pre t) (post 0) x ≤ v ↔
      ∀ y q, edge n t x y q → Anchor.continuation n (post t) (post 0) y + ↑q ≤ v := by
  have hc : IsLayer none (post t) := post_layer _ _
  have hi : post t ∈ Icc (pre t) (post 0) := ⟨pre_le_post _,post_zero _⟩
  have hs : Span (post t) (post 0) := ⟨hc,post_layer _ _,post_zero _,le_rfl⟩
  obtain ⟨u,hu,hm⟩ := cont_max hn (show Span (pre t) (post 0) from
    ⟨pre_layer _ _,post_layer _ _,hi.1.trans hi.2,le_rfl⟩) x
  rw [hu]
  constructor
  · intro h y q he
    obtain ⟨p,hp,hx,heq⟩ := (edge_iff hn _ _ _ _).mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    obtain ⟨w,hw,hg⟩ := cont_max hn hs p.finish
    obtain ⟨r,hr,hf,rfl⟩ := hg.1
    obtain ⟨hu',_⟩ := glue hp hr hf.symm
    rw [hw,← WithBot.coe_add,add_comm,← pay_join]
    exact (WithBot.coe_le_coe.mpr (hm.2 ⟨_,hu',hx,rfl⟩)).trans h
  intro h
  obtain ⟨p,hp,hx,rfl⟩ := hm.1
  obtain ⟨hl,hr,he,hls,_⟩ := cut_path hp hc hi
  have hh := h (p.site (post t)) (pay (p.restrict (pre t) (post t)))
    ((edge_iff hn _ _ _ _).mpr ⟨_,hl,hls.trans hx,Prod.ext he.symm rfl⟩)
  obtain ⟨w,hw,hg⟩ := cont_max hn hs (p.site (post t))
  rw [hw,← WithBot.coe_add] at hh
  rw [pay_split hp (on_path hp hc hi),add_comm]
  exact (WithBot.coe_le_coe.mpr (add_le_add_left (hg.2 ⟨_,hr,rfl,rfl⟩) _)).trans hh

end TetrominoDeposition.Sh.Vacancy
