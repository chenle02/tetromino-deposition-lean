/-
Le Chen. T:sh-order, I12e. All maximizing steps correspond to winning inserted histories,
with ties. Adapted from Exchange.WindowsMeeting. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofWhole

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Anchor (pre post)
universe u

variable {s : System} {J : Bool} {l i x : ℤ} {ρ : ℝ} {g : History}

lemma in_at (s : System) (J : Bool) (i : ℤ) :
    incoming s J s.counts s.rest.toNNReal (i + s.cut.2) = arr s J i := rfl

lemma through_eq (hs : Admissible s) (J : Bool) (i x : ℤ) (ρ : ℝ) :
    through s J s.counts s.rest.toNNReal i x ρ =
      arr s J (i-s.cut.2) + ((ρ+cont s (x-s.cut.2):ℝ):WithBot ℝ) := by
  rw [through,in_cut,out_cut hs,WithBot.coe_add,add_assoc]

lemma wins_top (paths : UprightPaths.{u}) (hs : Admissible s) (hg : Wins s l J g) :
    ∃ ρ, Top (arr s J) (cont s) l (near s g) (far s g) ρ := by
  obtain ⟨h1,h2,h3⟩ := clock_facts hs
  obtain ⟨k,k1,k2,k3⟩ := hg
  obtain ⟨ρ,hc,hle⟩ := insert_le paths hs.good h1 h2 h3 k1 k2
  rw [through_eq hs] at hle
  refine ⟨ρ,cross_shift.mp hc,fun e => ?_,fun i' x' ρ' hc' => ?_⟩
  · rw [e,WithBot.bot_add] at hle
    exact WithBot.coe_ne_bot (le_bot_iff.mp hle)
  · by_cases hb : arr s J i' = ⊥
    · rw [hb,WithBot.bot_add]; exact bot_le
    · rw [← in_at] at hb
      have hc2 : Cross (l+s.cut.2) (i'+s.cut.2) (x'+s.cut.2) ρ' :=
        cross_shift.mpr (by simpa using hc')
      obtain ⟨k',g',j1,j2,j3,-⟩ := insert_build paths hs.good h1 h2 h3 hc2 hb
      have := total_le paths (good_inserted hs l) j1 j2
      rw [j3,← k3,through_eq hs,add_sub_cancel_right,add_sub_cancel_right] at this
      exact this.trans hle

lemma top_wins (paths : UprightPaths.{u}) (hs : Admissible s) (h : Top (arr s J) (cont s) l i x ρ) :
    ∃ g, Wins s l J g ∧ near s g = i ∧ far s g = x := by
  obtain ⟨h1,h2,h3⟩ := clock_facts hs
  obtain ⟨hc,hb,hm⟩ := h
  rw [← in_at] at hb
  have hc2 : Cross (l+s.cut.2) (i+s.cut.2) (x+s.cut.2) ρ := cross_shift.mpr (by simpa using hc)
  obtain ⟨g,k,j1,j2,j3,j4,j5⟩ := insert_build paths hs.good h1 h2 h3 hc2 hb
  refine ⟨g,⟨k,j1,j2,le_antisymm (total_le paths (good_inserted hs l) j1 j2) ?_⟩,
    by rw [near,j4]; ring,by rw [far,j5]; ring⟩
  obtain ⟨g',k',w1,w2,w3⟩ := wins_exist paths hs l J
  obtain ⟨ρ',hc',hle⟩ := insert_le paths hs.good h1 h2 h3 w1 w2
  rw [through_eq hs] at hle
  rw [← w3,j3,through_eq hs,add_sub_cancel_right,add_sub_cancel_right]
  exact hle.trans (hm _ _ _ (cross_shift.mp hc'))

lemma front_finite (hs : Admissible s) (l : ℤ) (J : Bool) :
    (front (arr s J) (cont s) l).Finite :=
  (arrival_finite hs J).subset fun _ ⟨_,_,h⟩ => h.2.1

lemma back_finite (hs : Admissible s) (l : ℤ) (J : Bool) :
    (back (arr s J) (cont s) l).Finite :=
  ((arrival_finite hs J).biUnion fun i _ => finite_Icc (i-1) (i+1)).subset
    fun _ ⟨_,_,h⟩ => mem_biUnion h.2.1 ⟨h.1.near.1,h.1.near.2⟩

lemma front_nonempty (paths : UprightPaths.{u}) (hs : Admissible s) (l : ℤ) (J : Bool) :
    (front (arr s J) (cont s) l).Nonempty := by
  obtain ⟨g,hg⟩ := wins_exist paths hs l J
  obtain ⟨ρ,h⟩ := wins_top paths hs hg
  exact ⟨_,_,_,h⟩

lemma back_nonempty (paths : UprightPaths.{u}) (hs : Admissible s) (l : ℤ) (J : Bool) :
    (back (arr s J) (cont s) l).Nonempty := by
  obtain ⟨g,hg⟩ := wins_exist paths hs l J
  obtain ⟨ρ,h⟩ := wins_top paths hs hg
  exact ⟨_,_,_,h⟩

end TetrominoDeposition.Sh.Upright.Windows
