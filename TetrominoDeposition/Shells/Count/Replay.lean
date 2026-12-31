/-
Le Chen. Replay ordinary histories through a list of insertions. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Test
public import TetrominoDeposition.Shells.Common.PointProof
public import TetrominoDeposition.Shells.Selected.StayInsert

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)

open Common Insertion

variable {X Y : AxisZ} {v N r B W C b L h K : ℝ} {z : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}

/-- Replay keeps both faces and the site on every intermediate layer,
including each side of the new decisions. -/
def Replay (X Y : AxisZ) : Prop :=
  ∀ ⦃p : History⦄ ⦃a c : Layer⦄, p.Across X none a c →
    ∃ q : History, q.Across Y none a c ∧ q.start = p.start ∧ q.finish = p.finish ∧
      p.reward ≤ q.reward ∧ ∀ d, IsLayer none d → d ∈ Icc a c → q.site d = p.site d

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
      obtain ⟨w,hw,ha',hc'',hu',hs'⟩ := Selected.stay_insert (hc _ hr) (hc _ hy) hs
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

end TetrominoDeposition.Shells.Count
