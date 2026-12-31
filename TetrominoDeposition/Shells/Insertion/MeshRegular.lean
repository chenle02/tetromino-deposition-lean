/-
Le Chen. S6 insertion. Identify the level-crossing times on a regular record. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Insertion.MeshTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)
open Graphical (Time)

open Cell (RecordZ)
open Split (side)
open Selected (GoodHalf HalfJump)
open Graphical (arrival arrival_spec arrival_le)

variable {Y : AxisZ} {e : Bool} {z : Tag}

lemma mesh_good (hy : RegularAxis Y) (e : Bool) : GoodHalf (side Y e) := by
  obtain ⟨n,m,b,c,h₁,h₂,rfl⟩ := hy
  cases e
  · exact ⟨m,c,h₂,rfl⟩
  · exact ⟨n,b,h₁,rfl⟩

lemma mesh_stream (hy : RegularAxis Y) (e : Bool) (z : Tag) (s : Time) :
    (Diameter.streams e z.2 Y z.1 s : ℤ) = side Y e z s :=
  congrFun (congrFun (mesh_good hy e).toNat z) s

lemma mesh_mono (hy : RegularAxis Y) (e : Bool) (z : Tag) :
    Monotone (side Y e z) := by
  intro s t hst
  rw [← mesh_stream hy e z s,← mesh_stream hy e z t]
  exact Int.ofNat_le.mpr ((Diameter.streams_regular hy e z.2 z.1).2.1 hst)

private lemma mesh_arrival (hy : RegularAxis Y) {i : ℤ} {q : ℚ}
    (hi : side Y e z 0 ≤ i) (hq : meshProbe (side Y e) z i q) :
    ∃ t : Time, HalfJump (side Y e) t z ∧ side Y e z t = i+1 ∧
      ∀ r : ℚ, meshProbe (side Y e) z i r ↔ t ≤ (r:ℝ).toNNReal := by
  let n := Diameter.streams e z.2 Y
  have hn : Graphical.regular n := Diameter.streams_regular hy e z.2
  have h (s) : (n z.1 s : ℤ) = side Y e z s := mesh_stream hy e z s
  have hp : 0 ≤ i := by rw [← h 0] at hi; omega
  have hk : i.toNat < n z.1 (q:ℝ).toNNReal := by
    unfold meshProbe at hq
    rw [← h] at hq
    omega
  let t := arrival n z.1 (q:ℝ).toNNReal i.toNat
  obtain ⟨hr,hl⟩ := arrival_spec hn hk
  have ht : n z.1 t = i.toNat + 1 := (((hn z.1).2.2.2.2 t hr).1).trans (congrArg (·+1) hl)
  refine ⟨t,hr,?_,?_⟩
  · rw [← h,ht]
    omega
  intro r
  unfold meshProbe
  rw [← h]
  constructor
  · intro h'
    exact arrival_le (hn z.1).2.1 (s := (r:ℝ).toNNReal) (by omega)
  · intro h'
    have := (hn z.1).2.1 h'
    omega

private lemma mesh_order {t u : Time}
    (h : ∀ r : ℚ, t ≤ (r:ℝ).toNNReal → u ≤ (r:ℝ).toNNReal) : u ≤ t := by
  by_contra h'
  obtain ⟨r,hl,hr⟩ := exists_rat_btwn (show (t:ℝ) < u from lt_of_not_ge h')
  have hu := h r (by simpa using Real.toNNReal_mono hl.le)
  exact hr.not_ge ((Real.le_toNNReal_iff_coe_le'
    (show 0 < u from lt_of_le_of_lt bot_le (lt_of_not_ge h'))).mp hu)

lemma simple_regular (h : RegularAxis Y) : SimpleCounts Y := by
  intro e z w i j q hi hj hq he
  obtain ⟨t,ht,hi',ht'⟩ := mesh_arrival h hi hq
  obtain ⟨s,hs,hj',hs'⟩ := mesh_arrival h hj ((he q).mp hq)
  have hh (r) := (ht' r).symm.trans ((he r).trans (hs' r))
  have hst : s = t := le_antisymm (mesh_order fun r => (hh r).mp)
    (mesh_order fun r => (hh r).mpr)
  subst s
  obtain rfl := (mesh_good h e).unique ht hs
  exact ⟨rfl,add_right_cancel (hi'.symm.trans hj')⟩

end TetrominoDeposition.Shells.Insertion
