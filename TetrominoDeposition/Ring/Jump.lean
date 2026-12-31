module

public import TetrominoDeposition.Ring.Rank
public import TetrominoDeposition.Ring.Last

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped Topology

variable {L : ℕ} [NeZero L] {n : Counts} {i : ZMod L} {u : Time}

def prior (c : SiteCounts L) (u : Time) : ℕ :=
  ∑ b, Cell.openCount (c b) u

lemma prior_meas (L : ℕ) [NeZero L] :
    Measurable (fun p : SiteCounts L × Time => prior p.1 p.2) := by
  exact Finset.measurable_fun_sum Finset.univ (f := fun b (p : SiteCounts L × Time) =>
    Cell.openCount (p.1 b) p.2) (fun b _ => Cell.open_meas.comp (f := fun p : SiteCounts L × Time => (p.1 b,p.2))
      (measurable_fst.eval.prodMk measurable_snd))

lemma earlier_vector (L : ℕ) [NeZero L] (hn : regular n) (hu : 0 < u) :
    ∃ s < u, ∀ b : ZMod L, sites L n b s = Cell.openCount (sites L n b) u := by
  have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hu⟩
  have he : ∀ᶠ s in 𝓝[<] u, ∀ b : ZMod L, sites L n b s = Cell.openCount (sites L n b) u := by
    refine eventually_all.mpr fun b => ?_
    have hm := (hn b.val).2.1
    rw [Cell.open_read (x:=sites L n b) (hn b.val).1 hm]
    have hc := hm.tendsto_leftLim u
    rwa [nhds_discrete, tendsto_pure] at hc
  exact ((eventually_mem_set.mpr self_mem_nhdsWithin).and he).exists

lemma vector_jump (hn : regular n) (hf : ring n i.val u) (b : ZMod L) :
    sites L n b u = Cell.openCount (sites L n b) u + if i = b then 1 else 0 := by
  rw [Cell.open_read (x:=sites L n b) (hn b.val).1 (hn b.val).2.1]
  obtain ⟨hs,ho⟩ := (hn i.val).2.2.2.2 u hf
  by_cases he : i = b
  · subst b; simpa [sites] using hs
  · rw [ite_eq_right he, Nat.add_zero]
    exact ho b.val (fun eq => he ((ZMod.val_injective L) (Int.ofNat_inj.mp eq)).symm)

lemma total_jump (hn : regular n) (hf : ring n i.val u) :
    total (sites L n) u = prior (sites L n) u + 1 := by
  simp only [total,vector_jump (i := i) hn hf,Finset.sum_add_distrib,prior]
  simp

lemma anchor_jump (hn : regular n) (hf : ring n i.val u) :
    anchor (sites L n) (prior (sites L n) u) = i := by
  obtain ⟨s,_,hs⟩ := earlier_vector L hn hf.1
  have e : total (sites L n) s = prior (sites L n) u := Finset.sum_congr rfl fun b _ => hs b
  have eq (b : ZMod L) : stateAt (sites L n) (prior (sites L n) u) b =
      Cell.openCount (sites L n b) u := by rw [← e, state_read hn, hs]
  unfold anchor
  refine Graphical.pick_eq _ _ (i:=i) ⟨?_,?_⟩
  · dsimp only
    rw [eq, ← total_jump (i:=i) hn hf, state_read hn, vector_jump (i:=i) hn hf]
    simp
  · intro b hb
    rw [eq, ← total_jump (i:=i) hn hf, state_read hn, vector_jump (i:=i) hn hf] at hb
    by_contra hne
    simp [Ne.symm hne] at hb

end TetrominoDeposition.Ring
