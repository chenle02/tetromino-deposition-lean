/-
Le Chen. Clock cuts after discarding launches through the lower endpoint. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Confined.Route

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Confined

open Graphical Lift

variable {M : ℕ} [NeZero M] {m n : Counts} {r b : Cell.Bits}
  {s t u p : Time} {x y q : ℤ} {V : Set ℤ} {i : ZMod M}

/-- Even if t is earlier than s, a nonpositive count difference leaves
no letter and no line launch at a matched site. -/
lemma no_launch (hm : regular m) (he : SameSite M m r n b x)
    (h : total (sites M m) t ≤ total (sites M m) s) :
    ∀ z ∈ Ioc s t, ¬ ring n x z := by
  intro z hz hring
  have hs := total_le_prior (L:=M) hm hz.1
  have ht := (total_mono M hm hz.2).trans h
  rw [total_jump (i:=(x:ZMod M)) hm ((he.jump z).mpr hring)] at ht
  exact (Nat.not_succ_le_self _ (ht.trans hs))

lemma after_start (cut : Cut M m t u p) (hm : regular m) (hi : ring m i.val u)
    (h : total (sites M m) s < total (sites M m) t) : s < u := by
  by_contra! hus
  have hc := total_mono M hm hus
  rw [total_jump (i:=i) hm hi,cut.prior_eq hm] at hc
  rw [cut.total_eq hm hi] at h
  exact h.not_ge hc

lemma drop_last (cut : Cut M m t u p) (hm : regular m) (hi : ring m i.val u)
    (h : total (sites M m) s < total (sites M m) t) (r : Cell.Bits) :
    (word M m r t).drop (total (sites M m) s) =
      (word M m r p).drop (total (sites M m) s) ++
        [(i,Cell.cell (r (i.val,leftLim (m i.val) u)))] := by
  rw [cut.word_eq hm hi]
  apply List.drop_append_of_le_length
  rw [cut.total_eq hm hi] at h
  simpa only [word,List.length_map,List.length_range] using Nat.le_of_lt_succ h

lemma last_in_interval (cut : Cut M m t u p) (hm : regular m)
    (he : SameSite M m r n b x) (hi : ring m i.val u)
    (hit : i = (x : ZMod M)) (hs : s < u) :
    Last n (Cell.marks b) x (Ioc s t) u x (Cell.cell (r (i.val,leftLim (m i.val) u))) := by
  have hl := cut.last_line hm he hi hit
  exact ⟨⟨hs,cut.le⟩,hl.fire,hl.hit,fun z hz =>
    hl.maximal z ⟨lt_of_le_of_lt (bot_le : (0:Time) ≤ s) hz.1,hz.2⟩⟩

/-- The recursive route starts at a visited site. No information from
outside that set is used, even if a candidate next step would leave it. -/
lemma prior_window (cut : Cut M m t u p) (hm : regular m)
    (he : ∀ z ∈ V, SameSite M m r n b z) :
    traceLine n b s (Ioo s u) x y q V ↔ traceLine n b s (Ioc s p) x y q V := by
  by_cases hx : x ∈ V
  · apply route_window
    intro z hz
    have hf := ((he x hx).jump z).mpr hz
    exact and_congr_right fun _ =>
      ⟨cut.early (i:=(x:ZMod M)) hm hf, fun a => a.trans_lt cut.lt⟩
  · exact ⟨fun h => (hx h.mem).elim, fun h => (hx h.mem).elim⟩

lemma miss_window (cut : Cut M m t u p) (hm : regular m) (he : SameSite M m r n b x)
    (hi : ring m i.val u) (miss : i ≠ (x : ZMod M)) :
    traceLine n b s (Ioc s t) x y q V ↔ traceLine n b s (Ioc s p) x y q V := by
  apply route_window
  intro z hz
  have hf := (he.jump z).mpr hz
  refine and_congr_right fun _ => ⟨fun hzt => ?_,fun a => (a.trans cut.lt.le).trans cut.le⟩
  rcases (cut.latest (i:=(x:ZMod M)) hm hf hzt).eq_or_lt with eq|lt
  · subst z
    have hne : rep M x ≠ (i.val:ℤ) := fun a =>
      miss (ZMod.val_injective M (Int.ofNat_inj.mp a.symm))
    exact (hf.2.ne (((hm i.val).2.2.2.2 u hi).2 _ hne).symm).elim
  · exact cut.early (i:=(x:ZMod M)) hm hf lt

end TetrominoDeposition.Ring.Confined
