/-
Le Chen. The restricted gain depends on the marks and counts in the window. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalGain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {n : Counts} {b : Bits} {s t u : Time} {w : Set Time}
  {x y z i q : ℤ} {cs : List ℤ} {X : Profile ℝ} {r : ℝ} {k : Cut}

lemma valid_local {n' : Counts} {b' : Bits} (p : Trail)
    (he : ∀ i, distance i y ≤ r → n i = n' i ∧ ∀ j, b (i,j) = b' (i,j)) :
    valid .path s y r p n b ↔ valid .path s y r p n' b' := by
  apply and_congr_right
  intro hw
  exact scan_local fun a d had => he _ (hw a d had)

lemma entry_local {n' : Counts} {b' : Bits} {Y : Profile ℝ} (hn : regular n)
    (hr : 0 ≤ r) (he : ∀ i, distance i y ≤ r → n i = n' i ∧ ∀ j, b (i,j) = b' (i,j))
    (hx : ∀ i, distance i y ≤ r → X i - X y = Y i) (p : Trail) :
    entry .path s y r p n b X - X y = entry .path s y r p n' b' Y := by
  classical
  unfold entry
  by_cases hp : valid .path s y r p n b
  · rw [ite_eq_left hp, ite_eq_left ((valid_local p he).mp hp)]
    have hm := ((valid_iff hn _).mp hp).1
    have hw : distance p.2.1 y ≤ r := by
      rw [path_start hm]
      exact hp.1 _ [] (List.append_nil _).symm
    unfold Endgame.offer
    rw [← hx _ hw]
    ring
  · rw [ite_eq_right hp, ite_eq_right (mt (valid_local p he).mpr hp), ← hx y (by simpa [distance] using hr)]

/-- Only the physical record has to be good. Other coordinates of the
second input can be filled arbitrarily. Its profile is relative to y. -/
lemma read_local {n' : Counts} {b' : Bits} {Y : Profile ℝ} (hn : good n)
    (hr : 0 ≤ r) (he : ∀ i, distance i y ≤ r → n i = n' i ∧ ∀ j, b (i,j) = b' (i,j))
    (hx : ∀ i, distance i y ≤ r → X i - X y = Y i) :
    readValue .path s y r n' b' Y = limited .path y r n b s X - X y := by
  have hm := entry_max (k := .path) (s := s) (y := y) (b := b) (X := X) hn hr
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨p,hp⟩ := hm.1
    exact ⟨p,(entry_local (s := s) hn.1 hr he hx p).symm.trans
      (congrArg (fun v => v - X y) hp)⟩
  · rintro _ ⟨p,rfl⟩
    change entry .path s y r p n' b' Y ≤ _
    rw [← entry_local hn.1 hr he hx]
    exact sub_le_sub (hm.2 (mem_range_self p)) le_rfl

end TetrominoDeposition.Endgame
