/-
Le Chen. The optimum for one pair of panel endpoints. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinCuts
public import TetrominoDeposition.Shells.Diameter.Prices
public import TetrominoDeposition.Shells.Selected.TraceQuiet

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab spliceFace splicePanel)
open Variables (Scales)

variable {a t v : ℝ} {X : AxisZ} {p q : History}

def sameEnds (p q : History) : Prop := q.start = p.start ∧ q.finish = p.finish

def TwinBest (a t : ℝ) (X : AxisZ) (p q : History) : Prop :=
  panel a t X q ∧ sameEnds p q ∧
    ∀ r, panel a t X r → sameEnds p r → r.reward ≤ q.reward

lemma twin_best (hs : FiniteSearch X) (hp : panel a t X p) :
    ∃ q, TwinBest a t X p q := by
  let U := {q | panel a t X q ∧ sameEnds p q}
  have hf : U.Finite := (hs none (before a) (before (a+t)) p.start).subset
    fun q hq => ⟨hq.1,hq.2.1⟩
  obtain ⟨q,hu,hm⟩ := hf.toFinset.exists_max_image History.reward
    ⟨p,hf.mem_toFinset.mpr ⟨hp,rfl,rfl⟩⟩
  simp only [Set.Finite.mem_toFinset] at hu hm
  exact ⟨q,hu.1,hu.2,fun r h h' => hm r ⟨h,h'⟩⟩

def shut (p : History) (s : ℝ) := {p with last := after s}

lemma shut_panel (hq : ∀ z, ¬ Launch X (a+t) z) (hp : panel a t X p) :
    slab a t X (shut p (a+t)) ∧ (shut p (a+t)).finish = p.finish := by
  have he := hp.2.2
  have hh := Diameter.splice_before_lt_after (a+t)
  refine ⟨⟨⟨hp.1.1,.inr (.inl rfl),hp.1.2.2.1.trans (he.trans_le hh.le),
    hp.1.2.2.2.1,?_,?_⟩,hp.2.1,rfl⟩,?_⟩
  · intro d hd
    obtain ⟨ha,hb,hr⟩ := hp.1.2.2.2.2.1 d hd
    exact ⟨ha,hb.trans (he.trans_le hh.le),hr⟩
  · intro c d z hc hd hr
    refine hp.1.2.2.2.2.2 c d z hc ?_ hr
    obtain ⟨s,e,hs,_,rfl,_⟩ := Diameter.splice_required.mp hr
    have hl : s ≤ a+t := Prod.Lex.monotone_fst _ _ hd
    rcases hl.eq_or_lt with h|h
    · exact (hq _ (h ▸ hs)).elim
    · rw [he]
      exact Prod.Lex.toLex_le_toLex.mpr (.inl h)
  · change p.site (after (a+t)) = p.site p.last
    rw [he]
    apply Eq.symm
    have hu : after (a+t) ∈ Icc (before (a+t)) (after (a+t)) := ⟨hh.le,le_rfl⟩
    refine Selected.trace_idle hu fun d hd hmem => ?_
    obtain ⟨_,hb,c,_,hr⟩ := hp.1.2.2.2.2.1 d hd
    obtain ⟨s,e,_,_,he',_⟩ := Diameter.splice_required.mp hr
    have hs := hmem.1.antisymm (hb.trans_eq he)
    rw [he'] at hs
    exact (show (0 : Fin 3) ≠ 2 by decide) (congrArg (fun x : Layer => (ofLex x).2) hs)

end TetrominoDeposition.Shells.Interior
