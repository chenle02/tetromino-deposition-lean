module

public import TetrominoDeposition.Ring.CountLaw
public import TetrominoDeposition.Cell.LeftReading

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped Topology

variable {L : ℕ} [NeZero L] {n : Counts}

def stateAt (c : SiteCounts L) (k : ℕ) (i : ZMod L) :=
  ⨆ m, if total c (CountingPath.d m) ≤ k then c i (CountingPath.d m) else 0

/-- A rank is zero-based. Choose the unique site whose count increases. -/
def anchor (c : SiteCounts L) (k : ℕ) :=
  Graphical.pick (fun i => stateAt c k i < stateAt c (k+1) i) id 0

lemma state_meas (k : ℕ) (i : ZMod L) : Measurable (fun c => stateAt c k i) := by
  unfold stateAt
  exact Measurable.iSup fun _ => Measurable.ite
    (measurableSet_le (total_meas L).eval measurable_const)
    (measurable_pi_apply _).eval measurable_const

lemma anchor_meas (L : ℕ) [NeZero L] : Measurable (anchor (L := L)) := by
  refine Measurable.of_eval fun k => ?_
  unfold anchor
  exact Graphical.measurable_pick (fun i => measurableSet_lt
    (state_meas k i) (state_meas (k+1) i)) (fun _ => measurable_const) measurable_const

lemma snapshot_le (hn : regular n) {s t : Time}
    (h : total (sites L n) s ≤ total (sites L n) t) (i : ZMod L) :
    sites L n i s ≤ sites L n i t := by
  rcases le_total s t with hst|hts
  · exact (hn i.val).2.1 hst
  by_contra! hne
  exact h.not_gt (Finset.sum_lt_sum (fun b _ => (hn b.val).2.1 hts)
    ⟨i,Finset.mem_univ _,hne⟩)

lemma sample_right (L : ℕ) [NeZero L] (hn : regular n) (t : Time) :
    ∃ m, ∀ i, sites L n i (CountingPath.d m) = sites L n i t := by
  have he : ∀ᶠ r in 𝓝[>] t, ∀ i : ZMod L, sites L n i r = sites L n i t := by
    refine eventually_all.mpr fun i => ?_
    have hc : Tendsto (n i.val) (𝓝[>] t) (𝓝 (n i.val t)) :=
      (hn i.val).2.2.1.isRightContinuous t
    rwa [nhds_discrete, tendsto_pure] at hc
  obtain ⟨r,hr,htr⟩ := (he.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  obtain ⟨m,hm,hm'⟩ := CountingPath.sample_between (show t < r from htr)
  refine ⟨m,fun i => le_antisymm ?_ ((hn i.val).2.1 hm.le)⟩
  exact ((hn i.val).2.1 hm'.le).trans_eq (hr i)

/-- Equality of two total counts forces equality at every site. -/
lemma state_read (hn : regular n) (t : Time) (i : ZMod L) :
    stateAt (sites L n) (total (sites L n) t) i = sites L n i t := by
  let c := sites L n
  let f := fun m => if total c (CountingPath.d m) ≤ total c t then c i (CountingPath.d m) else 0
  have hb (m : ℕ) : f m ≤ c i t := by
    unfold f
    split
    · exact snapshot_le hn ‹_› i
    · exact Nat.zero_le _
  have hbd : BddAbove (range f) := ⟨_,by rintro _ ⟨m,rfl⟩; exact hb m⟩
  obtain ⟨m,hm⟩ := sample_right L hn t
  have he : total c (CountingPath.d m) = total c t := Finset.sum_congr rfl fun b _ => hm b
  exact le_antisymm (ciSup_le hb) ((show c i t = f m by
    rw [show f m = c i (CountingPath.d m) from ite_eq_left he.le]; exact (hm i).symm).trans_le (le_ciSup hbd m))

end TetrominoDeposition.Ring
