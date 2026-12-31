/-
Le Chen. The final launch at or before a finite horizon on the ring. Book, Chapters 4 and 17.
-/
module

public import TetrominoDeposition.Ring.CountLaw

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring

open Graphical

lemma total_mono (L : ℕ) [NeZero L] {n : Counts} (hn : regular n) :
    Monotone (total (sites L n)) := by
  intro s t hst
  unfold total
  exact Finset.sum_le_sum fun i _ => (hn i.val).2.1 hst

/-- The last launch time already realizes the full vector of horizon counts. -/
lemma last_jump {L : ℕ} [NeZero L] {n : Counts} (hn : regular n) {t : Time}
    (hp : 0 < total (sites L n) t) :
    ∃ (u : Time) (i : ZMod L), u ≤ t ∧ ring n i.val u ∧
      ∀ b, sites L n b u = sites L n b t := by
  classical
  let J (i : ZMod L) := {u : Time | u ≤ t ∧ ring n i.val u}
  have hf : (⋃ i, J i).Finite := finite_iUnion fun i => (hn i.val).2.2.2.1 t
  have he : hf.toFinset.Nonempty := by
    by_contra h
    apply hp.ne'
    unfold total
    refine Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_not_pos ?_
    intro hi
    change 0 < n i.val t at hi
    exact h ⟨arrival n i.val t 0, hf.mem_toFinset.mpr
      (mem_iUnion.mpr ⟨i, arrival_horizon _ _ _ _, (arrival_spec hn hi).1⟩)⟩
  obtain ⟨u, hu, hm⟩ := Finset.exists_max_image _ id he
  obtain ⟨i, hut, hr⟩ := mem_iUnion.mp (hf.mem_toFinset.mp hu)
  refine ⟨u, i, hut, hr, fun b => ?_⟩
  change n b.val u = n b.val t
  refine le_antisymm ((hn b.val).2.1 hut) (le_of_not_gt fun hlt => ?_)
  have hl : u < arrival n b.val t (n b.val u) := before_arrival hn hlt le_rfl
  exact hl.not_ge (hm _ (hf.mem_toFinset.mpr
    (mem_iUnion.mpr ⟨b, arrival_horizon _ _ _ _, (arrival_spec hn hlt).1⟩)))

end TetrominoDeposition.Ring
