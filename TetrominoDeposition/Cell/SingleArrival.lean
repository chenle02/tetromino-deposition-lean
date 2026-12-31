/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.PhysicalStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {a s t : Time} {u : ℝ} {i j : ℤ} {p : Tag}
  {A K : Finset ℤ} {f : Profile ℝ} {e : Bool}

lemma ring_pos_count (hn : regular n) (ha : ring n i a) (ht : a ≤ t) : 0 < n i t :=
  (Nat.zero_le _).trans_lt (arrival_of_ring hn ha ht).1

lemma no_step (hn : regular n) (b : Bits) (hz : n i t = 0) (h : Profile ℝ) :
    flow realStep n (marks b) 0 h t i = h i := by
  apply Answer.flow_eq _ reads_real hn
  exact .leaf fun _ ha hc => (ring_pos_count hn (cover_iff.mp hc) ha.2).ne' hz

lemma single_step (hn : regular n)
    (hc : n p.1 t = 1) (hb : marks b (p.1,0) = cell p.2)
    (hm : n (p.1-1) t = 0) (hp : n (p.1+1) t = 0) (f : Profile ℝ) (u : ℝ) :
    flow realStep n (marks b) 0 (withSlope u f) t p.1 =
      withSlope u (siteLaunch u p f) p.1 := by
  let a := arrival n p.1 t 0
  have ht : a ≤ t := arrival_horizon _ _ _ _
  have hf := (fires_iff_index hn (marks b) ht (cell p.2)).mpr
    ⟨0,by omega,rfl,hb⟩
  have unique {v} (hv : v ≤ t) (hr : ring n p.1 v) : v = a := by
    obtain ⟨hi,he⟩ := arrival_of_ring hn hr hv
    rw [show leftLim (n p.1) v = 0 by omega] at he
    exact he.symm
  have last : Last n (marks b) p.1 (Ioc 0 t) a p.1 (cell p.2) :=
    ⟨⟨hf.1.1,ht⟩,hf,by simp [(cell_data _).1],
      fun _ hv h => (unique hv.2 (cover_iff.mp h)).le⟩
  have hr (c) (hc : c ∈ readers (cell p.2)) :
      Answer realStep n (marks b) 0 (withSlope u f) (p.1+c) (Ioo 0 a)
        (withSlope u f (p.1+c)) := by
    apply Answer.leaf
    intro v hv hh
    have hg := cover_iff.mp hh
    have hvt := hv.2.le.trans ht
    have hpos := ring_pos_count hn hg hvt
    have hmem : c = -1 ∨ c = 0 ∨ c = 1 := by
      rw [(cell_data _).2.1] at hc
      split at hc
      · simpa using hc
      · exact .inr (.inl (Finset.mem_singleton.mp hc))
    rcases hmem with rfl|rfl|rfl
    · exact hpos.ne' (by simpa [sub_eq_add_neg] using hm)
    · rw [add_zero] at hg
      exact hv.2.ne (unique hvt hg)
    · exact hpos.ne' hp
  have e := (Answer.node last (fun c => withSlope u f (p.1+c)) hr).flow_eq reads_real hn
  rw [sub_self,physical_step] at e
  exact e

end TetrominoDeposition.Cell
