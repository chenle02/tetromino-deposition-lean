/-
Le Chen. T:sh-order, I12e. Winning sites are exactly visits of maximizing histories. The
physical rightmost rule is applied only after this equivalence. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofSites

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Graphical (Counts good Time)
open Bar (pval edgeMarks)
open Anchor (pre)
open Exchange.Windows (before_iff zero_past)

universe u

variable {s : System} {J : Bool} {w l : ℤ}

lemma win_mem (paths : UprightPaths.{u}) (hs : Admissible s) {v : Time}
    (hv : v ≤ s.hor.toNNReal) : w ∈ sites s J (inserted s l) v ↔
      ∃ g, Wins s l J g ∧ g.site (pre v) = w := by
  set n := inserted s l
  have hn := good_inserted hs l
  rw [sites_iff]
  constructor
  · rintro ⟨y,c,x,ho,he⟩
    have he' := he
    unfold via at he'
    have hb := total_ne hn s J
    rw [← he'] at hb
    obtain ⟨hb1,hb2⟩ := WithBot.add_ne_bot.mp hb
    obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp (WithBot.add_ne_bot.mp hb1).2
    obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp hb2
    obtain ⟨p,hp,hy,hp',ep⟩ := attained paths hn hv hu.symm
    obtain ⟨q,hq,hq',hx,eq⟩ := attained paths hn bot_le hr.symm
    have hq0 : q.Across (Anchor.axis n) none (pre v) (before 0) := by
      rw [zero_past]; exact hq
    obtain ⟨hg,eg,hg'⟩ := join_at (X := Anchor.axis n) (p := p) (q := q)
      ⟨hp,hy,hp'⟩ ⟨hq0,hq',hx⟩
    refine ⟨_,⟨c,hg.1,?_,?_⟩,hg'⟩
    · rw [Starts,hg.2.1]; exact ho
    · rw [← he',← hu,← hr,eg,ep,eq,← WithBot.coe_add,← WithBot.coe_add]
      congr 1; ring
  · rintro ⟨g,⟨c,hg,ho,he⟩,rfl⟩
    obtain ⟨hp,hq,eq⟩ := split_at hg (.inl rfl)
      (before_iff.mpr (neg_le_neg (NNReal.coe_le_coe.mpr hv)))
      (before_iff.mpr (neg_nonpos.mpr v.coe_nonneg))
    refine ⟨g.start,c,g.finish,ho,le_antisymm (via_le hn hv ho) ?_⟩
    have hp' := pay_le paths hn hv hp.1 hp.2.1 hp.2.2
    rw [zero_past] at hq
    have hq' := pay_le paths hn bot_le hq.1 hq.2.1 hq.2.2
    rw [← zero_past] at hq'
    rw [← he,eq,add_comm (pay _) (pay _),← add_assoc,WithBot.coe_add,WithBot.coe_add]
    exact add_le_add (add_le_add le_rfl hq') hp'

lemma win_front (paths : UprightPaths.{u}) (hs : Admissible s) :
    w ∈ sites s J (inserted s l) s.rest.toNNReal ↔ w - s.cut.2 ∈ front (arr s J) (cont s) l := by
  rw [win_mem paths hs (clock_facts hs).2.1]
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨ρ,h⟩ := wins_top paths hs hg
    exact ⟨_,_,h⟩
  · rintro ⟨x,ρ,h⟩
    obtain ⟨g,hg,h1,-⟩ := top_wins paths hs h
    exact ⟨g,hg,by unfold near at h1; omega⟩

end TetrominoDeposition.Sh.Upright.Windows
