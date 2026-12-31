/- Le Chen. V.4. The zero-time layer and the square flat score. -/
module

public import TetrominoDeposition.Sh.Anchor.Agreement
public import TetrominoDeposition.Sh.Anchor.Extremes

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Site

open Graphical Shells Anchor

variable {n : Counts} {T : Time}

lemma full_span (T : Time) : Span (pre T) (post 0) :=
  ⟨(span_instant T).1,(span_instant 0).2.1,(pre_le_post T).trans (post_zero _),le_rfl⟩

def flatPay (n : Counts) (T : Time) (i : ℤ) :=
  Sh.score 1 n full i (Cell.initialWindow T) .output 0

lemma flat_max (hn : good n) (T : Time) (i : ℤ) :
    IsGreatest {v | ∃ p, path n (pre T) (post 0) p ∧ p.start = i ∧ v = pay p}
      (flatPay n T i) := by
  have h₀ : ∀ j, ¬ring n j 0 := fun _ h => (lt_irrefl _) h.1
  obtain ⟨v,he,hm⟩ := cont_max hn (span_pre (bot_le : (0 : Time) ≤ T)) i
  have h : v = flatPay n T i :=
    WithBot.coe_eq_coe.mp (he.symm.trans (continuation_eq hn bot_le i))
  rw [← h]
  constructor
  · obtain ⟨p,hp,hi,hv⟩ := hm.1
    have he := empty_path hn.1 (h₀ p.finish)
    refine ⟨_,(glue hp he rfl).1,hi,?_⟩
    rw [pay_join,hv]
    simp [pay]
  · rintro _ ⟨p,hp,hi,rfl⟩
    have hc : pre 0 ∈ Icc (pre T) (post 0) := ⟨(span_pre bot_le).2.2.1,pre_le_post _⟩
    have hl := (span_instant 0).1
    obtain ⟨hq,hq',_,hs,_⟩ := cut_path hp hl hc
    have hq₀ := instant_only hn.1 hq'
    rw [ite_eq_right (h₀ _)] at hq₀
    rw [pay_split hp (on_path hp hl hc),hq₀.2,add_zero]
    exact hm.2 ⟨_,hq,hs.trans hi,rfl⟩

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Site
