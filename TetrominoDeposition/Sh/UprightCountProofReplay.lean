/-
Le Chen. T:sh-order, I11d. P:sh-bar-count, A4. Replaying a code and joining paths with
lower bounds on their centred payments. Adapted from Shells.Count.{Replay,Ride}. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.UprightCountProofSplice
public import TetrominoDeposition.Shells.Count.Replay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Counting

open Shells
open Cell (AxisZ Tag)
open Shells.Count (Face Rewards whole Narrow Early InBox Centre Packed Exterior Tests
  MeasurableFace MeasurableRewards tally Moment)

section

open Common Insertion

variable {X Y : AxisZ} {v N r B W C b L h K : ℝ} {z : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}

/-- Replay keeps both faces and the site on every intermediate layer,
including each side of the new decisions. -/
def Replay (X Y : AxisZ) : Prop :=
  ∀ ⦃p : History⦄ ⦃a c : Layer⦄, p.Across X none a c →
    ∃ q : History, q.Across Y none a c ∧ q.start = p.start ∧ q.finish = p.finish ∧
      pay p ≤ pay q ∧ ∀ d, IsLayer none d → d ∈ Icc a c → q.site d = p.site d

private lemma replay_prefix {u : ℝ} {g : ℕ → Point} {n : ℕ}
    (hc : ∀ Z, RegularAxis Z → Cutting Z) (hx : RegularAxis X)
    (hd : ∀ i j, i < j → j < n → (g i).1 < (g j).1)
    (hq : ∀ i < n, u+(g i).1 ≠ 0 ∧ ∀ w, ¬ Launch X (u+(g i).1) w) :
    RegularAxis (plant u (n,g) X) ∧ Replay X (plant u (n,g) X) ∧
    ∀ t w, Launch (plant u (n,g) X) t w →
      Launch X t w ∨ ∃ i < n, t = u+(g i).1 := by
  induction n with
  | zero =>
    rw [plant_zero]
    exact ⟨hx,fun _ _ _ hp => ⟨_,hp,rfl,rfl,le_rfl,fun _ _ _ => rfl⟩,
      fun _ _ ht => Or.inl ht⟩
  | succ n ih =>
    obtain ⟨hr,hi,hj⟩ := ih (fun i j hi hj => hd i j hi (Nat.lt_succ_of_lt hj))
      (fun i hi => hq i (Nat.lt_succ_of_lt hi))
    obtain ⟨hn,hx'⟩ := hq n (Nat.lt_succ_self n)
    have hs (w : Tag) : ¬ Launch (plant u (n,g) X) (u+(g n).1) w := by
      intro hw
      rcases hj _ _ hw with he|⟨i,hi,he⟩
      · exact hx' w he
      · exact (hd i n hi (Nat.lt_succ_self n)).ne (add_left_cancel he.symm)
    rw [plant_succ]
    obtain ⟨hy,he⟩ := point_step (z := (g n).2) hr hs
    refine ⟨hy,?_,?_⟩
    · intro p a c hp
      obtain ⟨q,hq,ha,hc',hu,hsite⟩ := hi hp
      obtain ⟨w,hw,ha',hc'',hu',hs'⟩ := add_stay (hc _ hr) (hc _ hy) hs
        (z := (g n).2) (fun t m => (he t m).trans (or_congr Iff.rfl
          ⟨And.right,fun hh => ⟨hh.1 ▸ hn,hh⟩⟩)) hq
      exact ⟨w,hw,ha'.trans ha,hc''.trans hc',hu.trans hu',
        fun d hl hm => (hs' d hl hm).trans (hsite d hl hm)⟩
    · intro t w hl
      rcases (he t w).mp hl with hl|⟨_,ht,_⟩
      · exact (hj t w hl).imp_right fun ⟨i,hi,ht⟩ => ⟨i,Nat.lt_succ_of_lt hi,ht⟩
      · exact .inr ⟨n,Nat.lt_succ_self n,ht⟩

lemma replay_plant {u : ℝ} {d : Code} {s : Band}
    (hc : ∀ Z, RegularAxis Z → Cutting Z) (hx : RegularAxis X)
    (hd : Proper s d) (hq : ∀ t w, Added (u,0) d t w → t ≠ 0 ∧ ∀ m, ¬ Launch X t m) :
    Replay X (plant u d X) :=
  (replay_prefix hc hx hd.2.1 fun i hi =>
    hq _ _ (point_added.mpr ⟨i,hi,rfl,rfl⟩)).2.1

end

section

open Diameter

variable {X Y : AxisZ} {v N r B W C b L h K : ℝ} {z : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}
variable {a' c' : Layer} {i k l : ℤ} {s t m n y : ℝ} {J : Set ℤ}

structure Ride (v : ℝ) (X : AxisZ) (a c : Layer) (i k : ℤ) (s : ℝ) (p : History) : Prop where
  path : p.Across X none a c
  start : p.start = i
  finish : p.finish = k
  gain : s ≤ centred v p

lemma Ride.join (hp : Ride v X a c i k s p) (hq : Ride v X c a' k l t q)
    (hx : Cutting X) : Ride v X a a' i l (s+t) (p.join q) := by
  obtain ⟨hr,he⟩ := splice_two hx hp.path hq.path (hp.finish.trans hq.start.symm)
  refine ⟨hr,hp.start,he.trans hq.finish,(add_le_add hp.gain hq.gain).trans_eq ?_⟩
  simp only [centred_eq,History.duration,pay_join]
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
  simp only [centred_eq,History.duration,hq.2.1,hq.2.2,hp.path.2.1,hp.path.2.2]
  exact sub_le_sub hu le_rfl

lemma link_ride (hl : Link v B W C y X a c i k) (hr : Replay X Y) :
    ∃ q, Ride v Y a c i k (-(C*B)) q ∧ q.Confined none (siteWindow y (C*W)) := by
  obtain ⟨p,⟨hp,hi,hk⟩,hs,hv⟩ := hl
  have ht : Ride v X a c i k (-(C*B)) p := by
    refine ⟨hp,hi,hk,?_⟩
    unfold cost at hv
    simp only [centred_eq]
    linarith
  obtain ⟨q,hq,he⟩ := ht.raise hr
  refine ⟨q,hq,fun d hd => ?_⟩
  have hm : d ∈ Icc a c := by rw [← hq.path.2.1,← hq.path.2.2]; exact hd.2
  rw [he d hd.1 hm]
  exact hs d ⟨hd.1,by rw [hp.2.1,hp.2.2]; exact hm⟩

end

end TetrominoDeposition.Sh.Upright.Counting
