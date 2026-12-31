/-
Le Chen. Recover a coloured launch using only its ordinal since the cut. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConfinedLaw.Target
public import TetrominoDeposition.Cell.ColourJumps
public import TetrominoDeposition.Graphical.Marked

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Confined

open Graphical Lift

abbrev Data := Cell.Observation → ℕ
abbrev Index := Bool × ℕ

/-- Counts at time u start at zero at s. Only times up to t will be queried. -/
def channel (D : Data) (s : Time) (e : Bool) : Counts :=
  fun x u => D ((x,e),s,u)

def point (D : Data) (s t : Time) (x : ℤ) (p : Index) : Time :=
  arrival (channel D s p.1) x t p.2

def active (D : Data) (s t : Time) (x : ℤ) (w : Set Time) (p : Index) : Prop :=
  p.2 < channel D s p.1 x t ∧ point D s t x p ∈ w

variable {n : Counts} {b : Cell.Bits} {s t u : Time} {x : ℤ} {J : Set ℤ}

lemma channel_value (hn : regular n) (b : Cell.Bits) (hx : x ∈ J)
    (hu : u ≤ t) (e : Bool) :
    channel (localData J s t id n b) s e x u =
      Cell.stream e n b x u - Cell.stream e n b x s := by
  dsimp only [channel,localData,Cell.region,id,Cell.fieldOf]
  by_cases h : s ≤ u
  · apply ite_eq_left
    refine ⟨h,?_⟩
    rw [ite_eq_left hx]
    exact fun _ hz => ⟨hz.1,hz.2.trans hu⟩
  · rw [ite_eq_right (fun h' => h h'.1)]
    exact (Nat.sub_eq_zero_of_le
      (((Cell.decomposition n hn b).2 e).1 x |>.2.1 (le_of_not_ge h))).symm

/-- The colour index shifts by the count of this colour through s.
The offset is needed only in this verification of the local reader. -/
lemma point_value (hn : regular n) (b : Cell.Bits) (hx : x ∈ J)
    (s t : Time) (p : Index) :
    point (localData J s t id n b) s t x p =
      arrival (Cell.stream p.1 n b) x t (Cell.stream p.1 n b x s + p.2) := by
  unfold point arrival
  apply iInf_congr
  intro k
  rw [channel_value hn b hx (min_le_right _ _) p.1]
  congr 1
  exact propext (by omega)

variable {w : Set Time} {p : Index}

lemma active_fire (hn : regular n) (hx : x ∈ J)
    (ha : active (localData J s t id n b) s t x w p) :
    fires n (Cell.marks b) x (point (localData J s t id n b) s t x p) (Cell.cell p.1) := by
  have hk := ha.1
  rw [channel_value hn b hx le_rfl] at hk
  have hi : Cell.stream p.1 n b x s + p.2 < Cell.stream p.1 n b x t := by omega
  have hc := ((Cell.decomposition n hn b).2 p.1).1
  rw [point_value hn b hx]
  obtain ⟨hr,hb⟩ := (Cell.stream_ring hn b p.1).mp (arrival_spec hc hi).1
  exact ⟨hr,congrArg Cell.cell hb⟩

lemma active_index (hn : regular n) (b : Cell.Bits) (hx : x ∈ J) (hw : w ⊆ Ioc s t)
    (hu : u ∈ w) (hr : ring n x u) :
    ∃ p : Index, active (localData J s t id n b) s t x w p ∧
      point (localData J s t id n b) s t x p = u ∧ p.1 = b (x,leftLim (n x) u) := by
  let e := b (x,leftLim (n x) u)
  let m := Cell.stream e n b
  have hm : regular m := ((Cell.decomposition n hn b).2 e).1
  have hf : ring m x u := (Cell.stream_ring hn b e).mpr ⟨hr,rfl⟩
  obtain ⟨hi,he⟩ := arrival_of_ring hm hf (hw hu).2
  have hs := (hm x).2.1.le_leftLim (hw hu).1
  let p : Index := (e,leftLim (m x) u - m x s)
  have hp : point (localData J s t id n b) s t x p = u := by
    rw [point_value hn b hx]
    change arrival m x t (m x s + (leftLim (m x) u - m x s)) = u
    rwa [Nat.add_sub_of_le hs]
  refine ⟨p,⟨?_,hp.symm ▸ hu⟩,hp,rfl⟩
  rw [channel_value hn b hx le_rfl]
  change leftLim (m x) u - m x s < m x t - m x s
  omega

end TetrominoDeposition.Ring.Confined
