/- Le Chen. X1b. Traversing a layer interval without a departure at the starting site. -/
module

public import TetrominoDeposition.Sh.Anchor.Extremes

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open CuttingPlanarity
namespace Quiet

variable {n : Counts} {a c d e : Layer} {p : History} {A B : Sources} {T : Time} {i : ℤ}

/-- Only departures at i in this span are excluded. -/
def idle (n : Counts) (c d : Layer) (i : ℤ) : Prop :=
  ∀ t : Time, c ≤ pre t → post t ≤ d → ¬ring n i t

lemma still (hn : good n) (hcd : Span c d) (hp : path n c d p) (hq : idle n c d p.start) :
    p.finish = p.start ∧ pay p = 0 := by
  have he : p.steps = [] := by
    by_contra h
    obtain ⟨x,hx,hmin⟩ := Set.exists_min_image {x | x ∈ p.steps} Decision.post
      p.steps.finite_toSet (List.exists_mem_of_ne_nil _ h)
    obtain ⟨t,ht,hu,hr,eq,_⟩ := step_info hn.1 hcd hp hx
    have hs : p.site p.first = p.site (pre t) := by
      refine site_quiet hp.1.2.2.2.1 (hp.2.1.trans_le ht) (fun y hy _ => ?_)
      exact (pre_lt_post _).trans_le (eq.symm.trans_le (hmin y hy))
    rw [← hs,site_initial hp.1] at hr
    exact hq t ht hu hr
  refine ⟨?_,by simp [pay,he]⟩
  rw [History.finish,site_delta hp.1.2.2.2.1,he]
  simp [past,CuttingPlanarity.delta]

lemma bridge (hn : good n) (hcd : Span c d) (hq : idle n c d i) :
    ∃ p, path n c d p ∧ p.start = i ∧ p.finish = i ∧ pay p = 0 := by
  obtain ⟨p,hp,rfl⟩ := path_exists hn hcd i
  exact ⟨p,hp,rfl,still hn hcd hp hq⟩

lemma arrival_eq (hn : good n) (hac : a ≤ c) (hcd : Span c d)
    (hq : ∀ p, path n a c p → ∀ v, fromList A p v → idle n c d p.finish) :
    arrival n A a c = arrival n A a d := by
  funext i
  unfold Anchor.arrival
  congr 1
  ext v
  constructor
  · rintro ⟨p,hp,hv,hf⟩
    obtain ⟨q,hq',hs,he,h0⟩ := bridge hn hcd (hq p hp v hv)
    obtain ⟨hpq,ef,_⟩ := glue hp hq' hs.symm
    obtain ⟨j,hj,ev⟩ := hv
    refine ⟨_,hpq,⟨j,hj,?_⟩,ef.trans (he.trans hf)⟩
    rw [pay_join,h0,add_zero,ev]
  rintro ⟨p,hp,⟨j,hj,hv⟩,hf⟩
  have hc : c ∈ Icc a d := ⟨hac,hcd.2.2.1⟩
  obtain ⟨hl,hr,el,es,er⟩ := cut_path hp hcd.1 hc
  have es' := es.trans hj
  have ho := hq _ hl _ ⟨j,es',rfl⟩
  rw [el] at ho
  obtain ⟨ef,h0⟩ := still hn hcd hr ho
  refine ⟨_,hl,⟨j,es',?_⟩,el.trans (ef.symm.trans (er.trans hf))⟩
  rw [hv,pay_split hp (on_path hp hcd.1 hc),h0,add_zero]

lemma cont_eq (hn : good n) (hcd : Span c d) (hde : d ≤ e) (hq : idle n c d i) :
    continuation n c e i = continuation n d e i := by
  unfold Anchor.continuation
  congr 1
  ext v
  constructor
  · rintro ⟨p,hp,rfl,rfl⟩
    have hd : d ∈ Icc c e := ⟨hcd.2.2.1,hde⟩
    obtain ⟨hl,hr,el,es,_⟩ := cut_path hp hcd.2.1 hd
    obtain ⟨ef,h0⟩ := still hn hcd hl (es.symm ▸ hq)
    refine ⟨_,hr,el.symm.trans (ef.trans es),?_⟩
    rw [pay_split hp (on_path hp hcd.2.1 hd),h0,zero_add]
  rintro ⟨p,hp,hs,rfl⟩
  obtain ⟨q,hq',eq,ef,h0⟩ := bridge hn hcd hq
  exact ⟨_,(glue hq' hp (ef.trans hs.symm)).1,eq,by rw [pay_join,h0,zero_add]⟩

end Quiet

end TetrominoDeposition.Sh.Vacancy
