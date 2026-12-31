/-
Le Chen. Lower bounds on centered scores between specified positions. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Replay
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)

open Diameter

variable {X Y : AxisZ} {v N r B W C b L h K : ℝ} {z : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}
variable {a' c' : Layer} {i k l : ℤ} {s t m n y : ℝ} {J : Set ℤ}

structure Ride (v : ℝ) (X : AxisZ) (a c : Layer) (i k : ℤ) (s : ℝ) (p : History) : Prop where
  path : p.Across X none a c
  start : p.start = i
  finish : p.finish = k
  gain : s ≤ p.centered v

lemma Ride.join (hp : Ride v X a c i k s p) (hq : Ride v X c a' k l t q)
    (hx : Cutting X) : Ride v X a a' i l (s+t) (p.join q) := by
  obtain ⟨hr,he⟩ := splice_two hx hp.path hq.path (hp.finish.trans hq.start.symm)
  refine ⟨hr,hp.start,he.trans hq.finish,(add_le_add hp.gain hq.gain).trans_eq ?_⟩
  simp only [History.centered,History.duration,splice_join_reward,Int.cast_add]
  change _ = _ - v * (time q.last - time p.first)
  rw [hp.path.2.2,hq.path.2.1]
  ring

lemma Ride.sites (hp : Ride v X a c i k s p) (hq : Ride v X c a' k l t q)
    (hx : Cutting X) :
    (∀ d ∈ Icc a c, (p.join q).site d = p.site d) ∧
    (∀ d ∈ Icc c a', (p.join q).site d = q.site d) :=
  Selected.joined_sites hx hp.path hq.path (hp.finish.trans hq.start.symm)

lemma Ride.confine (hp : Ride v X a c i k s p) (hq : Ride v X c a' k l t q)
    (hx : Cutting X) (h : p.Confined none J) (h' : q.Confined none J) :
    (p.join q).Confined none J := by
  rintro d ⟨hd,ha,hb⟩
  change p.first ≤ d at ha
  change d ≤ q.last at hb
  obtain ⟨hl,hr⟩ := hp.sites hq hx
  rcases le_total d c with hc|hc
  · rw [hl d ⟨hp.path.2.1.symm.trans_le ha,hc⟩]
    exact h d ⟨hd,ha,hc.trans_eq hp.path.2.2.symm⟩
  · rw [hr d ⟨hc,hb.trans_eq hq.path.2.2⟩]
    exact h' d ⟨hd,hq.path.2.1.trans_le hc,hb⟩

lemma Ride.raise (hp : Ride v X a c i k s p) (hr : Replay X Y) :
    ∃ q, Ride v Y a c i k s q ∧ ∀ d, IsLayer none d → d ∈ Icc a c → q.site d = p.site d := by
  obtain ⟨q,hq,hi,hk,hu,hsite⟩ := hr hp.path
  refine ⟨q,⟨hq,hi.trans hp.start,hk.trans hp.finish,hp.gain.trans ?_⟩,hsite⟩
  simp only [History.centered,History.duration,hq.2.1,hq.2.2,hp.path.2.1,hp.path.2.2]
  exact sub_le_sub (Int.cast_le.mpr hu) le_rfl

lemma link_ride (hl : Link v B W C y X a c i k) (hr : Replay X Y) :
    ∃ q, Ride v Y a c i k (-(C*B)) q ∧ q.Confined none (siteWindow y (C*W)) := by
  obtain ⟨p,⟨hp,hi,hk⟩,hs,hv⟩ := hl
  have ht : Ride v X a c i k (-(C*B)) p := by
    refine ⟨hp,hi,hk,?_⟩
    unfold History.cost at hv
    unfold History.centered
    linarith
  obtain ⟨q,hq,he⟩ := ht.raise hr
  refine ⟨q,hq,fun d hd => ?_⟩
  have hm : d ∈ Icc a c := by rw [← hq.path.2.1,← hq.path.2.2]; exact hd.2
  rw [he d hd.1 hm]
  exact hs d ⟨hd.1,by rw [hp.2.1,hp.2.2]; exact hm⟩

end TetrominoDeposition.Shells.Count
