/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.ReadWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {a s t : Time} {u : ℝ} {i j : ℤ} {p : Tag}
  {A K : Finset ℤ} {f : Profile ℝ} {e : Bool}

lemma quiet_eq (hn : good n)
    (hq : resumeAt s (n,marks b) ∈ quietSet (halo A) t) (u : ℝ) :
    EqOn (tiltedProfile n b u (s+t)) (tiltedProfile n b u s) (A : Set ℤ) := by
  intro i hi
  have hzero : elapsed s n i t = 0 := pattern_iff.mp hq i (self_halo A hi)
  have he := congrFun (profile_reset hn b u s t) i
  rw [no_step (elapsed_regular hn.1 s) _ hzero] at he
  exact add_right_cancel (show tiltedProfile n b u (s+t) i + u * i =
    tiltedProfile n b u s i + u * i from he)

lemma at_single (hn : good n) (hi : p.1 ∈ A)
    (hs : resumeAt s (n,marks b) ∈ singleSet (halo A) t p) (u : ℝ) :
    tiltedProfile n b u (s+t) p.1 = siteLaunch u p (tiltedProfile n b u s) p.1 := by
  have hx : ∀ i ∈ halo A, elapsed s n i t = spikeCount p.1 i := pattern_iff.mp hs.1
  have hc : elapsed s n p.1 t = 1 := by rw [hx _ (self_halo A hi)]; simp [spikeCount]
  have hm : elapsed s n (p.1-1) t = 0 := by rw [hx _ (minus_halo hi),spikeCount,ite_eq_right (by omega)]
  have hp : elapsed s n (p.1+1) t = 0 := by rw [hx _ (plus_halo hi)]; simp [spikeCount]
  have hb : marks (futureBits n b s) (p.1,0) = cell p.2 := hs.2
  have he := congrFun (profile_reset hn b u s t) p.1
  rw [single_step (elapsed_regular hn.1 s) hc hb hm hp] at he
  unfold withSlope at he
  exact add_right_cancel he

lemma single_eq (hn : good n)
    (hs : resumeAt s (n,marks b) ∈ singleSet (halo A) t p) (u : ℝ) :
    EqOn (tiltedProfile n b u (s+t)) (siteLaunch u p (tiltedProfile n b u s)) (A : Set ℤ) := by
  intro i hi
  by_cases he : i = p.1
  · subst i
    exact at_single hn hi hs u
  rw [off_site he]
  have hzero : elapsed s n i t = 0 := by
    have h := pattern_iff.mp hs.1 i (self_halo A hi)
    rw [spikeCount,ite_eq_right (Ne.symm he)] at h
    exact h
  have hx := congrFun (profile_reset hn b u s t) i
  rw [no_step (elapsed_regular hn.1 s) _ hzero] at hx
  unfold withSlope at hx
  exact add_right_cancel hx

end TetrominoDeposition.Cell
