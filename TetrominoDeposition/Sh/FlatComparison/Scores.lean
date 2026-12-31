/- Le Chen. Square M1, P:sh-mixed. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMassTarget
public import TetrominoDeposition.Sh.Anchor.Closure
public import TetrominoDeposition.Sh.AnchorGrowthTarget
public import TetrominoDeposition.Gaussian.FlatMixedTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace TetrominoDeposition.Sh.FlatComparison
open Graphical Shells Anchor Cuts Gaussian
open Shells.Variables (Scales)
universe u

def field {Ω : Type*} (N : Ω → Counts) (T : Time) (ω : Ω) : Profile ℝ :=
  fun i => anchorScore N T 0 i ω

lemma whole (T : Time) : Span (pre T) (post 0) :=
  ⟨(span_pre (s:=0) (t:=T) bot_le).1,(span_instant 0).2.1,
    (pre_le_post _).trans (post_zero _),le_rfl⟩

lemma greatest_score {n : Counts} (hn : good n) (T : Time) (x : ℤ) :
    IsGreatest {v | ∃ p, path n (pre T) (post 0) p ∧ p.start = x ∧ v = pay p}
      (score 1 n full x (Cell.initialWindow T) .output 0) := by
  have ha := span_pre (s:=0) (t:=T) bot_le
  obtain ⟨v,hv,hm⟩ := cont_max hn ha x
  rw [continuation_eq hn (s:=0) (t:=T) bot_le, WithBot.coe_eq_coe] at hv
  change score 1 n full x (Cell.initialWindow T) .output 0 = v at hv
  rw [hv]
  constructor
  · obtain ⟨p,hp,hs,he⟩ := hm.1
    have hq := empty_path (i:=p.finish) (t:=0) hn.1 (fun h => lt_irrefl _ h.1)
    refine ⟨_,(glue hp hq rfl).1,hs,?_⟩
    rw [pay_join,he]
    simp [pay]
  · rintro _ ⟨p,hp,hs,rfl⟩
    have hc := on_path hp ha.2.1 ⟨ha.2.2.1,pre_le_post _⟩
    obtain ⟨hl,hr,_,hs',_⟩ := cut_path hp hc.1 ⟨ha.2.2.1,pre_le_post _⟩
    have h := instant_only hn.1 hr
    rw [ite_eq_right (fun h => lt_irrefl _ h.1)] at h
    rw [pay_split hp hc,h.2,add_zero]
    exact hm.2 ⟨_,hl,hs'.trans hs,rfl⟩

lemma maximum_eq {n : Counts} (hn : good n) (T : Time) (A : Sources) :
    Vacancy.maximum n T A =
      Finset.univ.sup' (show (Finset.univ : Finset (Fin A.size)).Nonempty from
        ⟨⟨0,A.nonempty⟩,Finset.mem_univ _⟩)
        (fun i => score 1 n full (A.site i) (Cell.initialWindow T) .output 0 + A.offer i) := by
  obtain ⟨v,hm⟩ := totals_max hn A (whole T)
  unfold Vacancy.maximum
  rw [hm.csSup_eq]
  apply le_antisymm
  · obtain ⟨p,hp,i,hi,hv⟩ := hm.1
    rw [hv,add_comm]
    exact (add_le_add_left ((greatest_score hn T (A.site i)).2 ⟨p,hp,hi,rfl⟩) _).trans
      (Finset.le_sup' (f:=fun j => score 1 n full (A.site j) (Cell.initialWindow T)
        .output 0 + A.offer j) (Finset.mem_univ i))
  · apply Finset.sup'_le
    intro i _
    obtain ⟨p,hp,hi,hv⟩ := (greatest_score hn T (A.site i)).1
    exact hm.2 ⟨p,hp,i,hi,by rw [hv,add_comm]⟩

lemma delta_eq {Ω : Type*} {N : Ω → Counts} {ω : Ω} (hn : good (N ω))
    (T : Time) (I : Finset ℤ) (hi : I.Nonempty) (f : ℤ → ℝ) (j k : ℤ) :
    Vacancy.delta (N ω) T (ofOffers (FlatSide.experiment I hi f j)) (single k 0) =
      offered I hi f (field N T ω) - field N T ω k := by
  rw [Vacancy.delta, maximum_eq hn, maximum_eq hn]
  congr 1
  · apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      exact Finset.le_sup' (fun z => field N T ω z + f z) (I.orderIsoOfFin rfl i).2
    · apply Finset.sup'_le
      intro z hz
      obtain ⟨i, he⟩ := (I.orderIsoOfFin rfl).surjective ⟨z,hz⟩
      have hi' := congrArg Subtype.val he
      change (I.orderIsoOfFin rfl i).val = z at hi'
      rw [← hi']
      exact Finset.le_sup' (fun i => field N T ω (I.orderIsoOfFin rfl i).val +
        f (I.orderIsoOfFin rfl i).val) (Finset.mem_univ i)
  · simp [single,field,anchorScore]

end TetrominoDeposition.Sh.FlatComparison
