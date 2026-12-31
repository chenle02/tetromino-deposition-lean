/-
Le Chen. D. Read each counted site on an ordinary history. Choose a single winner
before the deterministic replacement and site indices are introduced.
-/
module

public import TetrominoDeposition.Sh.Spatial.Sites
public import TetrominoDeposition.Sh.Anchor.Closure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set

namespace TetrominoDeposition.Sh.AnchorMoment

open Graphical Shells
open Anchor (path pay pre)
open AnchorTest (free)

variable {n m : Counts} {t r s : Time} {h : ℝ} {i : ℤ}

def origin : Anchor.Sources := ⟨1,by decide,fun _ => 0, fun _ => 0⟩

lemma origin_from {p : History} {v : ℝ} :
    Anchor.fromList origin p v ↔ p.start = 0 ∧ v = pay p := by
  simp [Anchor.fromList,origin]

lemma origin_arrival (hn : good n) (hst : s ≤ t) (x : ℤ) :
    Anchor.arrival n origin (pre t) (pre s) x = best 1 n full s t x 0 := by
  rw [Anchor.arrival_eq hn hst]
  simp [origin]
  exact Finset.sup_const (Finset.univ_nonempty (α := Fin 1)) _

lemma origin_best (hn : good n) (t : Time) :
    IsGreatest (Anchor.totals n origin (pre t) (pre 0)) (free n t 0) := by
  obtain ⟨v,he,hg⟩ := Anchor.cont_max hn (Anchor.span_pre (s := 0) (t := t) bot_le) 0
  rw [Anchor.continuation_eq (s := 0) hn bot_le, WithBot.coe_eq_coe] at he
  rw [← he] at hg
  simpa only [Anchor.totals,origin_from,free,Cell.initialWindow,and_assoc] using hg

/-- The score threshold is inclusive. The observation is on the pre layer
so the decision at t−r, if present, still lies in the continuation. -/
lemma sites_iff_history (hn : good n) :
    i ∈ sites n t r h ↔ ∃ p : History, path n (pre t) (pre 0) p ∧ p.start = 0 ∧
      p.site (pre (t-r)) = i ∧ free n t 0 - h ≤ pay p := by
  have ha := Anchor.span_pre (show t-r ≤ t from tsub_le_self)
  have hb := Anchor.span_pre (show 0 ≤ t-r from bot_le)
  have ht := Anchor.threshold hn origin (Anchor.span_pre (show 0 ≤ t from bot_le))
    ha.2.1 ⟨ha.2.2.1,hb.2.2.1⟩ i (free n t 0 - h)
  rw [origin_arrival hn tsub_le_self, Anchor.continuation_eq (s := 0) hn bot_le] at ht
  change ((free n t 0 - h : ℝ) : WithBot ℝ) ≤
    best 1 n full (t-r) t i 0 + (free n (t-r) i : WithBot ℝ) ↔ _
  refine ht.trans ?_
  constructor
  · rintro ⟨p,v,hp,hv,hi,hle⟩
    obtain ⟨hs,rfl⟩ := origin_from.mp hv
    exact ⟨p,hp,hs,hi,hle⟩
  · rintro ⟨p,hp,hs,hi,hle⟩
    exact ⟨p,pay p,hp,origin_from.mpr ⟨hs,rfl⟩,hi,hle⟩

/-- One measurable rule on count records, valid for every good record
and every cut. It selects an ordinary winner even if there are ties. -/
lemma winner_rule (t r : Time) :
    ∃ W : Counts → ℤ, Measurable W ∧ ∀ n : Counts, good n → W n ∈ sites n t r 0 := by
  obtain ⟨f,mf,hf⟩ := Anchor.extremeReader origin false
  let W := fun n : Counts => f (n,(t,false),(0,false),(t-r,false))
  refine ⟨W,mf.comp (by fun_prop : Measurable (fun n : Counts =>
    (n,(t,false),(0,false),(t-r,false)) : Counts → Counts × Anchor.Face × Anchor.Face × Anchor.Face)),
    fun n hn => ?_⟩
  obtain ⟨p,hp,hread⟩ := hf n hn (t,false) (0,false) (Anchor.span_pre bot_le)
  obtain ⟨v,hv,hbest⟩ := hp.1.2
  obtain ⟨hs,rfl⟩ := origin_from.mp hv
  have ha := Anchor.span_pre (show t-r ≤ t from tsub_le_self)
  have hb := Anchor.span_pre (show 0 ≤ t-r from bot_le)
  refine (sites_iff_history hn).mpr ⟨p,hp.1.1,hs,?_,?_⟩
  · exact (hread (t-r,false) (Anchor.on_path hp.1.1 ha.2.1 ⟨ha.2.2.1,hb.2.2.1⟩)).symm
  · rw [sub_zero]
    exact hbest.2 (origin_best hn t).1

lemma sites_nonempty (hn : good n) (hh : 0 ≤ h) (t r : Time) :
    (sites n t r h).Nonempty := by
  obtain ⟨W,_,hw⟩ := winner_rule t r
  exact ⟨W n,sites_mono n t r hh (hw n hn)⟩

end TetrominoDeposition.Sh.AnchorMoment
