/- Le Chen. Composition, time monotonicity and restart at an arbitrary time. -/
module

public import TetrominoDeposition.Sh.SlabPathTarget
public import TetrominoDeposition.Sh.PathProof
public import TetrominoDeposition.Cell.MovedRoute

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Slab
open Graphical Cell Endgame

variable {n : Counts} {b : Bits} {s t u : Time} {x y z q : ℤ} {cs : List ℤ}
  {ρ v r : ℝ} {X : Profile ℝ} {k : Cut}

lemma run_shift (hn : good n) (d : ℝ) :
    run ρ n b s (fun i => X i + d) t y = run ρ n b s X t y + d := by
  have h := run_max (ρ := ρ) (b := b) (s := s) (t := t) (y := y) hn X
  have g := run_max (ρ := ρ) (b := b) (s := s) (t := t) (y := y) hn (fun i => X i + d)
  apply le_antisymm
  · obtain ⟨i,v,l,hl,he⟩ := g.1
    rw [he,add_right_comm]
    exact add_le_add_left (h.2 ⟨i,v,l,hl,rfl⟩) _
  · obtain ⟨i,v,l,hl,he⟩ := h.1
    rw [he,add_right_comm]
    exact g.2 ⟨i,v,l,hl,rfl⟩

lemma run_cut (hn : good n) (hsu : s ≤ u) (hut : u ≤ t) :
    run ρ n b s X t = run ρ n b u (run ρ n b s X u) t :=
  (flow_evolves (reads_step ρ) hn (marks b)).2.1 s u t hsu hut X

lemma nonneg (hρ : ρ ∈ Icc (0 : ℝ) 1) (cs : List ℤ) : 0 ≤ reward ρ cs :=
  (mul_nonneg hρ.1 (Nat.cast_nonneg _)).trans (reward_bounds hρ cs).1

lemma above (hn : good n) (hρ : ρ ∈ Icc (0 : ℝ) 1) : X y ≤ run ρ n b s X t y := by
  obtain ⟨cs,q,hq,_⟩ := self_route (flow_answer reads_raise hn (marks b) s 0 t y)
  exact (le_add_of_nonneg_right (nonneg hρ cs)).trans
    ((run_max hn X).2 ⟨y,_,cs,⟨⟨q,hq⟩,rfl⟩,rfl⟩)

theorem evolution : SlabEvolution := by
  intro ρ hρ n hn b v X s u t hsu hut
  refine ⟨?_,?_,?_⟩
  · funext y
    unfold centred
    rw [run_cut hn hsu hut]
    simp only [sub_eq_add_neg,run_shift hn]
    ring
  · intro d
    funext y
    unfold centred
    rw [run_shift hn]
    ring
  · intro y
    rw [run_cut hn hsu hut]
    exact ⟨above hn hρ,above hn hρ⟩

lemma later_moves (hn : good n) (a : Time) (hst : s ≤ t) :
    moves ρ n b (a+s) y (Ioc (a+s) (a+t)) cs x v ↔
      moves ρ (laterCounts a n) (laterBits a n b) s y (Ioc s t) cs x v :=
  and_congr_left' (exists_congr fun q =>
    ((resume_routes hn a (marks b)).2 ⟨(s,t),hst⟩ y cs x q).symm)

theorem later : LaterSlab := by
  intro ρ _ n hn b a
  have hg : good (laterCounts a n) := (resume_routes hn a (marks b)).1
  refine ⟨hg,?_,?_⟩
  · intro s t x y hst
    have he : valuesAt ρ n b (a+s) (a+t) x y =
        valuesAt ρ (laterCounts a n) (laterBits a n b) s t x y :=
      Set.ext fun _ => exists_congr fun _ => later_moves hn a hst
    unfold best
    rw [he]
  · intro X t
    funext y
    have hm (cs : List ℤ) (i : ℤ) (v : ℝ) :
        moves ρ n b a y (Ioc a (a+t)) cs i v ↔
          moves ρ (laterCounts a n) (laterBits a n b) 0 y (Ioc 0 t) cs i v := by
      simpa only [add_zero] using later_moves (ρ := ρ) (b := b) (y := y) (cs := cs)
        (x := i) (v := v) hn a (show 0 ≤ t from bot_le)
    have h := run_max (ρ := ρ) (b := b) (s := a) (t := a+t) (y := y) hn X
    simp only [hm] at h
    exact h.unique (run_max hg X)

end TetrominoDeposition.Sh.Slab
