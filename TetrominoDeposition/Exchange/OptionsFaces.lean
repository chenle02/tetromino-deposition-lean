/-
Le Chen. The two classes of the price family as the two problems of the count,
on the slab [0,N]. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsOld
public import TetrominoDeposition.Exchange.OptionsStays
public import TetrominoDeposition.Exchange.CommonSlab
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Graphical (Counts Time good)
open PriceSample
open Shells

/-- The best offer at each site, as rewards on the first face. The sites of a list
need not be distinct. -/
def arrive (l : Ordered.Offers) : Count.Face := fun i =>
  (Finset.univ.filter fun k => l.site k = i).sup fun k => ((l.offer k : ℝ) : WithBot ℝ)

/-- Class true has the list, class false the one site; the end is free. -/
def rewards (l : Ordered.Offers) : Count.Rewards := fun j =>
  (arrive (if j then l else single l),fun _ => ((0:ℝ) : WithBot ℝ))

variable {n : Counts} {b : Cell.Bits} {hor : Time} {l : Ordered.Offers} {p : History}
  {Y : Cell.AxisZ} {β v : ℝ}

lemma arrive_some {i : ℤ} {s : ℝ} (h : arrive l i = ((s:ℝ) : WithBot ℝ)) :
    ∃ k, l.site k = i ∧ l.offer k = s := by
  have hne : (Finset.univ.filter fun k => l.site k = i).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    rw [arrive,hc,Finset.sup_empty] at h
    exact WithBot.coe_ne_bot h.symm
  obtain ⟨k,hk,he⟩ := Finset.exists_mem_eq_sup _ hne fun k => ((l.offer k : ℝ) : WithBot ℝ)
  exact ⟨k,(Finset.mem_filter.mp hk).2,WithBot.coe_injective (he.symm.trans h)⟩

lemma arrive_ge (k : Fin l.size) :
    ∃ s : ℝ, arrive l (l.site k) = ((s:ℝ) : WithBot ℝ) ∧ l.offer k ≤ s := by
  have h : ((l.offer k : ℝ) : WithBot ℝ) ≤ arrive l (l.site k) :=
    Finset.le_sup (f := fun k => ((l.offer k : ℝ) : WithBot ℝ))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k,rfl⟩)
  obtain ⟨s,hs⟩ := WithBot.ne_bot_iff_exists.mp fun e : arrive l (l.site k) = ⊥ => by
    rw [e] at h
    exact WithBot.coe_ne_bot (le_bot_iff.mp h)
  exact ⟨s,hs.symm,WithBot.coe_le_coe.mp (hs ▸ h)⟩

abbrev Best (l : Ordered.Offers) : Price := Faces (arrive l) fun _ => ((0:ℝ) : WithBot ℝ)

variable {P : History → Prop} {u m : ℝ}

lemma best_scores (h : Scores P (Best l) p u) : Scores P (Free l.site l.offer) p u := by
  obtain ⟨hp,w,⟨s,t,hs,ht,rfl⟩,rfl⟩ := h
  obtain ⟨k,hk,rfl⟩ := arrive_some hs
  exact ⟨hp,_,⟨_,t,⟨k,hk,rfl⟩,ht,rfl⟩,rfl⟩

lemma scores_best (h : Scores P (Free l.site l.offer) p u) :
    ∃ u', u ≤ u' ∧ Scores P (Best l) p u' := by
  obtain ⟨hp,w,⟨s,t,⟨k,hk,rfl⟩,ht,rfl⟩,rfl⟩ := h
  obtain ⟨s,hs,hle⟩ := arrive_ge k
  exact ⟨s+t+p.reward,by linarith,hp,_,⟨s,t,hk ▸ hs,ht,rfl⟩,rfl⟩

/-- The maximum is the same. -/
lemma maximum_best (h : Maximum P (Free l.site l.offer) ((m:ℝ) : WithBot ℝ)) :
    Maximum P (Best l) ((m:ℝ) : WithBot ℝ) := by
  obtain ⟨⟨p,hp⟩,hmax⟩ := Diameter.maximum_iff.mp h
  obtain ⟨u,hu,hs⟩ := scores_best hp
  have he : u = m := le_antisymm (hmax p u (best_scores hs)) hu
  exact Diameter.maximum_iff.mpr ⟨⟨p,he ▸ hs⟩,fun q w hq => hmax q w (best_scores hq)⟩

/-- A path of slack β for one of its offers has slack at most β for the best one. -/
lemma contender_best (hm : Maximum P (Free l.site l.offer) ((m:ℝ) : WithBot ℝ))
    (h : Contender P (Free l.site l.offer) β p) : Contender P (Best l) β p := by
  obtain ⟨u,hu,hl⟩ := (Diameter.contender_at hm).mp h
  obtain ⟨u',hu',hs⟩ := scores_best hu
  exact (Diameter.contender_at (maximum_best hm)).mpr ⟨u',hs,by linarith⟩

lemma whole_slab : Count.whole (hor:ℝ) Y = Diameter.slab 0 hor Y := by
  funext p
  unfold Count.whole Diameter.slab
  rw [zero_add]

/-- A whole path of the price family is a contender of the count on [0,N]. -/
theorem contender_count (hn : good n) (h : Shifted n b hor Y) (hp : Whole n b hor p)
    {k : Fin l.size} (hk : l.site k = p.start)
    (hs : mAVal n b hor l - (l.offer k + p.reward) ≤ β) :
    Attained (Count.whole (hor:ℝ) Y) (Best l) ∧
      Contender (Count.whole (hor:ℝ) Y) (Best l) β (toSlab hor p) := by
  rw [whole_slab]
  have hc := contender_slab hn h hp hk hs
  obtain ⟨d,⟨m,s,hm,hq,rfl⟩,hd⟩ := hc
  exact ⟨⟨m,maximum_best hm⟩,contender_best hm ⟨_,⟨m,s,hm,hq,rfl⟩,hd⟩⟩

/-- Both classes of the count from one path of each class. -/
theorem contenders_count (hn : good n) (h : Shifted n b hor Y) {p : Bool → History}
    (hp : ∀ j, Whole n b hor (p j))
    (hs : ∀ j, let l' := if j then l else single l
      ∃ k, l'.site k = (p j).start ∧ mAVal n b hor l' - (l'.offer k + (p j).reward) ≤ β) :
    Count.Reached (hor:ℝ) Y (rewards l) ∧
      ∀ j, Contender (Count.whole (hor:ℝ) Y) (Count.price (rewards l) j) β
        (toSlab hor (p j)) := by
  refine forall_and.mp fun j => ?_
  obtain ⟨k,hk,hl⟩ := hs j
  exact contender_count hn h (hp j) hk hl

end TetrominoDeposition.Exchange
