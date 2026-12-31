/-
Le Chen. T:sh-order, II. Square rewards on the one-cell route geometry. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.PathProof
public import TetrominoDeposition.Cell.PhysicalModulusClosure
public import TetrominoDeposition.Cell.PhysicalStrictDrop.Closure
public import TetrominoDeposition.Sh.PhysicalScale.PartsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical Cell

/-- The record keeps the same mark coordinate as a marked restart.
The square anchor reads only clocks, with full availability. -/
def M : Marks := marks Sh.full

def word (n : Counts) (_b : Marks) (s : Time) (y : ℤ) (w : Set Time)
    (cs : List ℤ) (x q : ℤ) : Prop :=
  (∃ d, Route n M s y w cs x d) ∧ q = cs.length

def prices (n : Counts) (b : Marks) (s t : Time) (x y : ℤ) : Set ℤ :=
  {q | ∃ cs, word n b s y (Ioc s t) cs x q}

variable {n : Counts} {b : Marks} {s r t : Time} {w : Set Time}
  {x y z q d a : ℤ} {cs l e : List ℤ}

lemma word.move (h : word n b s y w cs x q) : moves 1 n Sh.full s y w cs x q :=
  ⟨h.1,by simp [reward,h.2]⟩

lemma word.of_move {v : ℝ} (h : moves 1 n Sh.full s y w cs x v) :
    ∃ q : ℤ, word n b s y w cs x q ∧ v = q :=
  ⟨cs.length,⟨h.1,rfl⟩,by simp [h.2,reward]⟩

lemma split_word (hsr : s ≤ r) (hrt : r ≤ t) (h : word n b s y (Ioc s t) cs x q) :
    ∃ z l e a d, word n b r y (Ioc r t) l z d ∧
      word n b s z (Ioc s r) e x a ∧ cs = l ++ e ∧ q = a + d := by
  obtain ⟨⟨i,hc⟩,rfl⟩ := h
  obtain ⟨p,L,E,A,D,hL,hE,rfl,_⟩ := cut_route hsr hrt hc
  exact ⟨p,L,E,E.length,L.length,⟨⟨_,hL⟩,rfl⟩,⟨⟨_,hE⟩,rfl⟩,rfl,by simp [add_comm]⟩

lemma join_word (hsr : s ≤ r) (hrt : r ≤ t) (later : word n b r y (Ioc r t) l z d)
    (earlier : word n b s z (Ioc s r) e x a) :
    word n b s y (Ioc s t) (l ++ e) x (a + d) := by
  obtain ⟨⟨_,h⟩,rfl⟩ := later
  obtain ⟨⟨_,h'⟩,rfl⟩ := earlier
  exact ⟨⟨_,join_route hsr hrt h h'⟩,by simp [add_comm]⟩

lemma waiting (hn : good n) (b : Marks) (s t : Time) (x : ℤ) :
    ∃ cs q, word n b s x (Ioc s t) cs x q ∧ 0 ≤ q := by
  obtain ⟨l,_,h,_⟩ := self_route (flow_answer reads_raise hn M s 0 t x)
  exact ⟨l,l.length,⟨⟨_,h⟩,rfl⟩,by positivity⟩

lemma run_maximum (hn : good n) (b : Marks) (h : Profile ℝ) (y : ℤ) :
    IsGreatest {v : ℝ | ∃ x q : ℤ, q ∈ prices n b s t x y ∧ v = h x + q}
      (run 1 n Sh.full s h t y) := by
  have hG := run_max (ρ := 1) (b := Sh.full) (s := s) (t := t) (y := y) hn h
  obtain ⟨x,v,l,hl,he⟩ := hG.1
  obtain ⟨q,hq,rfl⟩ := word.of_move (b := b) hl
  refine ⟨⟨x,q,⟨l,hq⟩,he⟩,?_⟩
  rintro _ ⟨i,p,⟨e,hw⟩,rfl⟩
  exact hG.2 ⟨i,p,e,hw.move,rfl⟩

lemma run_meas (s t : Time) (h : Profile ℝ) (y : ℤ) :
    Measurable (fun X : Counts × Marks => run 1 X.1 Sh.full s h t y) := by
  obtain ⟨f,hf,he⟩ := causal 1 s t y
  simp only [run,he]
  exact hf.comp (((measurable_stopped t).comp
    (measurable_fst.prodMk measurable_const)).prodMk measurable_const)

open Cell.PhysicalModulus

lemma word_stopped (b : Marks) (r : Time) (h : t ≤ r) :
    word (stopped n b r).1 (stopped n b r).2 s y (Ioc s t) cs x q ↔
      word n b s y (Ioc s t) cs x q := by
  have hf : ∀ u, 0 < u → u ≤ r → ∀ i g,
      fires (stopped n b r).1 M i u g ↔ fires n M i u g := by
    intro u _ hu i g
    simp only [fires,stopped_ring_iff n b r u i hu,M,marks,Sh.full]
  refine and_congr_left fun _ => exists_congr fun j => ?_
  exact route_congr_of_fires_le_iff hf
    (fun u hu hr i => by simp only [cover,hf u hu hr]) (fun _ ha => ha.1)
    (fun _ ha => ha.2.trans h)

lemma word_restart (hn : regular n) (b : Marks) (w s t : Time) :
    word (resumeAt w (n,b)).1 (resumeAt w (n,b)).2 s y (Ioc s t) cs x q ↔
    word n b (w+s) y (Ioc (w+s) (w+t)) cs x q := by
  refine and_congr_left fun _ => exists_congr fun j => ?_
  exact ⟨fun h => route_restore hn (moved_closed w s t) h,
    fun h => route_resume hn (moved_closed w s t) h⟩

lemma word_slab (hn : good n) (b : Marks) (w D s t : Time) (htD : t ≤ D) :
    word (modSlab n b w (w+D)).1 (modSlab n b w (w+D)).2 s y (Ioc s t) cs x q ↔
    word n b (w+s) y (Ioc (w+s) (w+t)) cs x q := by
  exact (word_restart (regular_stopped hn.1 b (w+D)) _ w s t).trans
    (word_stopped b _ (add_le_add le_rfl htD))

end TetrominoDeposition.Sh.PhysicalScale
