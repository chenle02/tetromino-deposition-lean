/- Le Chen. The crossing at origin zero in the square cost. -/
module

public import TetrominoDeposition.Sh.SquareMatchTarget
public import TetrominoDeposition.Exchange.MatchChanges
public import TetrominoDeposition.Exchange.MatchLayers

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Graphical Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

def Follows (S : Scales) (v a r d e s : ℝ) (l : Datum) (X : AxisZ) : Prop :=
  ∃ p : History, p.Across X none (before a) (before (a+d*r)) ∧
    p.start = round (S.W r*l.1) ∧ p.finish = round (S.W r*l.2.1) ∧
    Lines.Near S a r d e l p ∧ Refill.cost v p ≤ (-s+l.2.2+e)*S.B r

def Single (S : Scales) (v a r d e s H : ℝ) {k : ℕ} (l : Fin k → Datum)
    (N : Set (ℝ × Tag)) (X : AxisZ) : Prop :=
  ∀ p : History, p.Valid X none → before a ≤ p.first → p.last ≤ after (a+d*r) →
    (∃ q ∈ N, p.Uses q.1 q.2) → Refill.cost v p ≤ (-s+H)*S.B r →
      time p.first ≤ a+e*r ∧ a+(d-e)*r ≤ time p.last ∧
        ∃ i, Lines.Near S a r d e (l i) p ∧ (-s+(l i).2.2-e)*S.B r ≤ Refill.cost v p

lemma as_lines {S : Scales} {v r d D a e σ H : ℝ} {k : ℕ} {l : Fin k → Datum}
    {U : Set (ℝ × Tag)} {X : AxisZ} (hd : d ≠ 0)
    (h : (Crossing.Strip.mk S v r d D a 0).succeeds l e σ H U X) :
    (∀ j, Follows S v a r d e σ (l j) X) ∧ Single S v a r d e σ H l U X := by
  constructor
  · intro i
    obtain ⟨p,hp,h₁,h₂,ht,hu⟩ := h.1 i
    refine ⟨p,hp,?_,?_,?_,hu⟩
    · simpa only [Crossing.Strip.site,zero_add,Match.at_zero] using h₁
    · simpa only [Crossing.Strip.site,zero_add,Match.at_end _ hd] using h₂
    · simpa only [Lines.Near,Crossing.Strip.tube,Int.cast_zero,sub_zero] using ht
  · intro p hp h₁ h₂ hq hc
    obtain ⟨u,w,i,hi,hc'⟩ := h.2 p hp ⟨h₁,h₂⟩ hq hc
    refine ⟨u,w,i,?_,hc'⟩
    simpa only [Lines.Near,Crossing.Strip.tube,Int.cast_zero,sub_zero] using hi

theorem follows_same {S : Scales} {v a r d e s : ℝ} {l : Datum} {X Y : AxisZ}
    (h : ∀ t ∈ Icc a (a+d*r), ∀ z, Launch X t z ↔ Launch Y t z) (H : Follows S v a r d e s l X) :
    Follows S v a r d e s l Y := by
  obtain ⟨p,hp,hr⟩ := H
  exact ⟨p,Match.persist hp fun t h1 h2 e => h t ⟨Variables.time_mono h1,Variables.time_mono h2⟩ _,hr⟩

/-- So does the bound for the segments in a strip. -/
theorem single_same {S : Scales} {v a r d e s H : ℝ} {k : ℕ} {l : Fin k → Datum}
    {N N' : Set (ℝ × Tag)} {X Y : AxisZ}
    (h : ∀ t ∈ Icc a (a+d*r), ∀ z, Launch X t z ↔ Launch Y t z) (hN : N' ⊆ N)
    (K : Single S v a r d e s H l N X) : Single S v a r d e s H l N' Y := by
  intro p hp h1 h2 ⟨q,hq,hu⟩ hc
  refine K p (Match.persist (a := p.first) (b := p.last) ⟨hp,rfl,rfl⟩ fun t k1 k2 e => ?_).1 h1 h2
    ⟨q,hN hq,hu⟩ hc
  exact (h t ⟨Variables.time_mono (h1.trans k1),Variables.time_mono (k2.trans h2)⟩ _).symm

end TetrominoDeposition.Sh.SquareMatch.Join
