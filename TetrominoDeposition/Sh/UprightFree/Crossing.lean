/-
Le Chen. T:sh-order, I11b, P:sh-bar-count A2. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightFree.Restart
public import TetrominoDeposition.Sh.UprightFree.Grid
public import TetrominoDeposition.Sh.Cut
public import TetrominoDeposition.Shells.Free.WordRestrict

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.A2

open Graphical Shells Shells.Variables

open Cell (elapsed)
universe u

variable {n : Counts} {p : History} {a d T : Time} {X x y : ℤ}
  {b K v : ℝ}

/-- A deterministic end cut carries no clock almost surely. On such
a record changing its face preserves every payment, even the last. -/
lemma end_face (hp : UprightPaths.{u}) (hn : good n) (hda : d ≤ a)
    (hq : ∀ i, ¬ring n i d) (h : path n (Anchor.pre a) (Anchor.post d) p) :
    ∃ cs, moves (3/4) n full d p.start (Ioc d a) cs p.finish (pay p) := by
  have span := Anchor.span_pre hda
  have hspan : Anchor.Span (Anchor.pre a) (Anchor.post d) :=
    ⟨span.1,.inr (.inl rfl),span.2.2.1.trans (Anchor.pre_le_post _),Anchor.post_zero _⟩
  have hstep (r) (hr : r ∈ p.steps) :
      Anchor.pre a < r.post ∧ r.post ≤ Anchor.pre d := by
    obtain ⟨t,h₁,h₂,h₃,h₄,_⟩ := Anchor.step_info hn.1 hspan h hr
    have hdt : -(t:ℝ) ≤ -(d:ℝ) := Prod.Lex.monotone_fst _ _ h₂
    have hd : -(t:ℝ) < -(d:ℝ) := hdt.lt_of_ne fun e =>
      hq _ ((NNReal.coe_injective (neg_injective e) : t = d) ▸ h₃)
    rw [h₄]
    exact ⟨h₁.trans_lt (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,show (0:Fin 3) < 2 by decide⟩)),
      Prod.Lex.toLex_le_toLex.mpr (.inl hd)⟩
  obtain ⟨q,hq,eq,hs,hf,_,_⟩ := Free.word_restrict (hp.geometry.2 n hn).1 h.1
    span.1 span.2.1 ⟨h.2.1.le,span.2.2.1,(Anchor.pre_le_post _).trans_eq h.2.2.symm⟩ hstep
  refine ⟨q.word,((hp.agreement n hn).2 d a hda p.start).1 _ _ _ |>.mpr
    ⟨q,hq,hs,hf,rfl,?_⟩⟩
  rw [pay,pay,Bar.historyReward,eq]
  rfl

/-- Append the searched piece to a bridge read in the independent
future at a. The joined word is evaluated on the original field. -/
lemma cross (hp : UprightPaths.{u}) (hn : good n) (hda : d ≤ a) (haT : a ≤ T)
    (hq : ∀ i, ¬ring n i d) (h : path n (Anchor.pre a) (Anchor.post d) p)
    (hb : b < centred v p)
    (hB : connect v (elapsed a n) (Anchor.pre (T-a)) (Anchor.pre 0) X p.start K) :
    ∃ cs r, moves (3/4) n full d X (Ioc d T) cs p.finish r ∧
      b - K < r - ((T:ℝ)-d)*v := by
  obtain ⟨cs,hs⟩ := end_face hp hn hda hq h
  obtain ⟨q,hp',he,hf,hc⟩ := hB
  have hh := ((hp.agreement _ (Cell.elapsed_good hn a)).2 0 (T-a) bot_le X).1
  have hm := (resume_moves hn a (show 0 ≤ T-a from bot_le)).mp
    ((hh p.start q.word (pay q)).mpr ⟨q,hp',he,hf,rfl,rfl⟩)
  rw [add_zero,add_tsub_cancel_of_le haT] at hm
  refine ⟨q.word ++ cs,pay p + pay q,
    (split_moves hda haT).mpr ⟨_,_,_,_,_,hm,hs,rfl,rfl⟩,?_⟩
  have h₁ : p.duration = (a:ℝ) - d := by
    rw [History.duration,h.2.1,h.2.2]
    change -(d:ℝ) - - (a:ℝ) = _
    ring
  have h₂ : q.duration = (T:ℝ) - a := by
    rw [History.duration,hp'.2.1,hp'.2.2]
    change -(↑(0:Time):ℝ) - - ((T-a:Time):ℝ) = _
    rw [NNReal.coe_zero,NNReal.coe_sub haT]
    ring
  rw [centred,cost,h₁] at hb
  rw [cost,h₂] at hc
  linarith only [hb,hc]

/-- Restart at the left edge of the full slab. The fixed penalty
is on the best word, so it also bounds our specific joined word. -/
lemma to_best (hn : good n) {e : Time} (he : e ≤ d) (hd : d ≤ e+T)
    {cs : List ℤ} {r : ℝ} (hh : moves (3/4) n full d X (Ioc d (e+T)) cs y r) :
    ∃ q : ℝ, best (3/4) (elapsed e n) full (d-e) T y X = ↑q ∧ r ≤ q := by
  have ht : d-e ≤ T := tsub_le_iff_left.mpr hd
  rw [← add_tsub_cancel_of_le he] at hh
  have hm := (resume_moves hn e ht).mpr hh
  have hg := Cell.elapsed_good hn e
  have hb := le_best hg ht (b := full) (ρ := 3/4) (x := y) (y := X) (v := r) ⟨cs,hm⟩
  obtain ⟨q,hq,_⟩ := optimal hg ht (ne_bot_of_le_ne_bot WithBot.coe_ne_bot hb)
  rw [hq, WithBot.coe_le_coe] at hb
  exact ⟨q,hq,hb⟩

end TetrominoDeposition.Sh.Upright.A2
