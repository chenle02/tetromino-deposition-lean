/-
Le Chen. On a single decision layer, distinct starting sites cannot reverse. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Interior.FlowVertex
public import TetrominoDeposition.Shells.Diameter.SpliceStay

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

namespace Pack

open Cell (AxisZ)
open Diameter (splice_required splice_before_lt_after)

variable {ι : Type} {X : AxisZ} {p : ι → History}

/-- All decisions that were taken by any of the paths have one common post layer. -/
def OnePost (p : ι → History) : Prop :=
  ∀ i, ∀ d ∈ (p i).steps, ∀ j, ∀ e ∈ (p j).steps, d.post = e.post

lemma one_step {q : History} {d : Decision} (hp : q.Valid X none) (he : q.steps = [d]) :
    (∃ e, Launch X (time d.post) (q.start,e)) ∧
    -1 ≤ d.move ∧ d.move ≤ 1 ∧ q.finish = q.start + d.move := by
  obtain ⟨ha,hb,c,_,hr⟩ := hp.2.2.2.2.1 d (by simp [he])
  obtain ⟨s,e,hs,rfl,hpost,htag⟩ := splice_required.mp hr
  have hlt : before s < d.post := (splice_before_lt_after s).trans_eq hpost.symm
  have hx : q.site (before s) = q.start := by
    simp [History.site,History.word,he,hlt.not_ge,Cell.tracedSites]
  rw [hx] at hs
  refine ⟨⟨e,by rw [hpost]; exact hs⟩,?_⟩
  have hf : q.finish = q.start + d.move := by
    simp [History.finish,History.site,History.word,he,hb,Cell.tracedSites]
  simp only [Decision.Allowed,htag,(Cell.cell_data e).2.1] at ha
  split at ha <;> simp at ha <;> omega

lemma OnePost.cases (h : OnePost p) (hp : ∀ i, (p i).Valid X none) (i : ι) :
    (p i).finish = (p i).start ∨
      ∃ d ∈ (p i).steps, (∃ e, Launch X (time d.post) ((p i).start,e)) ∧
        -1 ≤ d.move ∧ d.move ≤ 1 ∧ (p i).finish = (p i).start+d.move := by
  cases he : (p i).steps with
  | nil => left; simp [History.finish,History.site,History.word,he,Cell.tracedSites]
  | cons d l =>
    cases l with
    | nil => exact .inr ⟨d,List.mem_cons_self,one_step (hp i) he⟩
    | cons e l =>
      have hh := (hp i).2.2.2.1
      rw [he] at hh
      have hlt := (List.pairwise_cons.mp hh).1 e List.mem_cons_self
      exact (hlt.ne (h i d (by simp [he]) i e (by simp [he]))).elim

end Pack

end TetrominoDeposition.Shells.Interior
