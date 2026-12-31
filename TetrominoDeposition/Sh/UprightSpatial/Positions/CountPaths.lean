/-
Le Chen. I8a. Book, Chapter 20. Adapted from SQ1 Q9a, Sh/Spatial/CountPaths.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Positions.Sites
public import TetrominoDeposition.Sh.Anchor.Closure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set

namespace TetrominoDeposition.Sh.UprightSpatial.Positions

open Upright
open Upright.Spatial (sites count)
open Graphical Shells
open Anchor (pre)
open BarTest (free)

variable {n m : Counts} {t r s : Time} {h : ℝ} {i : ℤ}

lemma sites_iff_piece (hn : good n) :
    i ∈ sites n t r h ↔ ∃ p : History, path n (pre t) (pre (t-r)) p ∧
      p.start = 0 ∧ p.finish = i ∧ free n t 0 - h ≤ pay p + free n (t-r) i := by
  constructor
  · intro hi
    obtain ⟨a,ha,cs,hm⟩ := optimal hn tsub_le_self (reached hi)
    obtain ⟨p,hp,h0,hf,_,he⟩ := (PathProof.moves_iff hn tsub_le_self).mp hm
    refine ⟨p,hp,h0,hf,?_⟩
    rw [he]
    simpa only [sites,free,mem_ofPred_eq,ha,← WithBot.coe_add,WithBot.coe_le_coe] using hi
  · rintro ⟨p,hp,h0,hf,hle⟩
    have e : (pay p : WithBot ℝ) ≤ best (3/4) n full (t-r) t i 0 :=
      le_best hn tsub_le_self ⟨p.word,(PathProof.moves_iff hn tsub_le_self).mpr
        ⟨p,hp,h0,hf,rfl,rfl⟩⟩
    refine (WithBot.coe_le_coe.mpr hle).trans ?_
    rw [WithBot.coe_add]
    exact add_le_add e le_rfl

/-- An admissible prefix can be completed by a maximizing free path.
The time of the cut belongs to this continuation. -/
lemma sites_iff_history (hn : good n) :
    i ∈ sites n t r h ↔ ∃ p : History, path n (pre t) (pre 0) p ∧ p.start = 0 ∧
      p.site (pre (t-r)) = i ∧ free n t 0 - h ≤ pay p := by
  rw [sites_iff_piece hn]
  constructor
  · rintro ⟨p,hp,h0,hf,hl⟩
    obtain ⟨q,hq,hs,he⟩ := IntegerContacts.continuation_path pathMaxima scoreMaxima hn (t-r) i
    obtain ⟨hg,_,hg',_⟩ := Anchor.glue hp hq (hf.trans hs.symm)
    refine ⟨_,hg,h0,?_,?_⟩
    · rw [hg' _ le_rfl]
      exact (show p.site (pre (t-r)) = p.finish by rw [← hp.2.2]; rfl).trans hf
    · rw [PathProof.pay_join,he]
      exact hl
  · rintro ⟨p,hp,h0,hi,hl⟩
    have I : pre (t-r) ∈ Icc (pre t) (pre 0) :=
      ⟨(Anchor.span_pre tsub_le_self).2.2.1,(Anchor.span_pre bot_le).2.2.1⟩
    obtain ⟨hq,hr,hf,hs,_⟩ := Anchor.cut_path hp (.inl rfl) I
    refine ⟨_,hq,hs.trans h0,hf.trans hi,?_⟩
    rw [PathProof.pay_split hp (Anchor.on_path hp (.inl rfl) I)] at hl
    have hle := IntegerContacts.pay_le_continuation pathMaxima scoreMaxima hn hr
    rw [show (p.restrict (pre (t-r)) (pre 0)).start = i from hi] at hle
    exact hl.trans (add_le_add le_rfl hle)

def origin : Tickets 1 := (fun _ => (0,0), fun _ => 0)

lemma origin_scored {p : History} {v : ℝ} :
    scored (price false origin) p v ↔ p.start = 0 ∧ v = pay p := by
  simp [scored,price,origin,Free,SplitPrice,eq_comm (a := (0:ℤ))]

/-- Select one full winner before the replacement slab and queried
site are chosen. Ties are resolved by the same measurable reader. -/
lemma winner_rule (t r : Time) :
    ∃ W : Counts → ℤ, Measurable W ∧ ∀ n : Counts, good n → W n ∈ sites n t r 0 := by
  obtain ⟨f,_,_,mf,_,_,hf⟩ := PathProof.Reader.extremeReader 1 (by decide) false
  let W := fun n : Counts => f ((n,(t,false),(0,false),origin),(t-r,false))
  refine ⟨W,mf.comp (by fun_prop : Measurable (fun n : Counts =>
    ((n,(t,false),(0,false),origin),(t-r,false)) : Counts → Problem 1 × Anchor.Face)),
    fun n hn => ?_⟩
  obtain ⟨p,hp,hread,_⟩ := hf n hn (t,false) (0,false) (Anchor.span_pre bot_le) origin
  obtain ⟨v,M,hv,hM,hl⟩ := hp.1.2
  obtain ⟨hs,rfl⟩ := origin_scored.mp hv
  have ha := Anchor.span_pre (show t-r ≤ t from tsub_le_self)
  have hb := Anchor.span_pre (show 0 ≤ t-r from bot_le)
  refine (sites_iff_history hn).mpr ⟨p,hp.1.1,hs,?_,?_⟩
  · exact (hread (t-r,false) (Anchor.on_path hp.1.1 ha.2.1 ⟨ha.2.2.1,hb.2.2.1⟩)).symm
  · obtain ⟨q,hq,h0,hpay⟩ := IntegerContacts.continuation_path pathMaxima scoreMaxima hn t 0
    rw [sub_zero]
    exact le_trans (hM.2 ⟨q,hq,origin_scored.mpr ⟨h0,hpay.symm⟩⟩) (sub_nonpos.mp hl)

end TetrominoDeposition.Sh.UprightSpatial.Positions
