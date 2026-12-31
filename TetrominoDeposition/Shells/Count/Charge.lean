/-
Le Chen. Separate prices across two cuts of a whole history. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Ride
public import TetrominoDeposition.Shells.Count.ReadWindow
public import TetrominoDeposition.Shells.Diameter.Prices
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

def pre (p : History) (a : Layer) := p.restrict p.first a
def post (p : History) (c : Layer) := p.restrict c p.last

lemma whole_split (hx : Cutting X) (hp : whole N X p)
    (ha : IsLayer none a) (hc : IsLayer none c) (hw : p.Within a c) (v : ℝ) :
    Ride v X (before 0) a p.start (p.site a) ((pre p a).centered v) (pre p a) ∧
    Ride v X c (after N) (p.site c) p.finish ((post p c).centered v) (post p c) ∧
    p.centered v = (pre p a).centered v + (p.restrict a c).centered v +
      (post p c).centered v := by
  obtain ⟨hl,hi,he,hr,he',hk⟩ := splice_outer hx hp ha hc hw
  refine ⟨⟨hl,hi,he,le_rfl⟩,⟨hr,he',hk,le_rfl⟩,?_⟩
  have hh := splice_cost hx hp.1 ha hc hw v
  unfold History.cost at hh
  unfold pre post History.centered
  linarith

lemma charge_upper (hm : Maximum (whole N X) (price f j) ↑m)
    (hi : (f j).1 i = ↑s) (hk : (f j).2 k = ↑t)
    (hp : Ride v X (before 0) (after N) i k n p) :
    s + t + n + v*N ≤ m := by
  have hl := (maximum_iff.mp hm).2 p (s+t+p.reward)
    ⟨hp.path,s+t,⟨s,t,hp.start.symm ▸ hi,hp.finish.symm ▸ hk,rfl⟩,rfl⟩
  have hg := hp.gain
  rw [History.centered,History.duration,hp.path.2.1,hp.path.2.2] at hg
  change n ≤ _ - v * (N-0) at hg
  linarith

lemma charge_lower (hm : Maximum (whole N X) (price f j) ↑m)
    (hi : (f j).1 i = ↑s) (hk : (f j).2 k = ↑t)
    (hp : Ride v X (before 0) (after N) i k n p)
    (hl : m - (s + t + n + v*N) ≤ h) :
    Contender (whole N X) (price f j) h p := by
  refine (contender_at hm).mpr ⟨s+t+p.reward,⟨hp.path,s+t,
    ⟨s,t,hp.start.symm ▸ hi,hp.finish.symm ▸ hk,rfl⟩,rfl⟩,?_⟩
  have hg := hp.gain
  rw [History.centered,History.duration,hp.path.2.1,hp.path.2.2] at hg
  change n ≤ _ - v * (N-0) at hg
  linarith

lemma charge_of_contender (hm : Maximum (whole N X) (price f j) ↑m)
    (hp : Contender (whole N X) (price f j) h p) (v : ℝ) :
    whole N X p ∧ ∃ s t : ℝ, (f j).1 p.start = ↑s ∧ (f j).2 p.finish = ↑t ∧
      m - (s + t + p.centered v + v*N) ≤ h := by
  obtain ⟨_,⟨hw,_,⟨s,t,hi,hk,rfl⟩,rfl⟩,hl⟩ := (contender_at hm).mp hp
  refine ⟨hw,s,t,hi,hk,?_⟩
  rw [History.centered,History.duration,hw.2.1,hw.2.2]
  change m - (s+t+(_ - v*(N-0))+_) ≤ h
  linarith

end TetrominoDeposition.Shells.Count
