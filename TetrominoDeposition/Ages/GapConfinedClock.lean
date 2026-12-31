/-
Le Chen. Recovering the marked launches in a translated space-time box. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapConfinedRead
public import TetrominoDeposition.Cell.MovedWindow
public import TetrominoDeposition.Cell.ColourJumps

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

namespace Confined

def Tracks (F : ClockField) (n : Counts) (b : Bits) (a T : Time) (d : ℤ) (W : ℝ) :=
  ∀ y : ℤ, |(y:ℝ)| ≤ W → ∀ e u, u ≤ T → F (y,e) u = elapsed a (stream e n b) (y+d) u

variable {F : ClockField} {n : Counts} {b : Bits} {a T : Time} {d y : ℤ}
  {W : ℝ} {w U : Set Time}

lemma Tracks.arrive_eq (h : Tracks F n b a T d W) (hy : |(y:ℝ)| ≤ W) (e : Bool) (k : ℕ) :
    arrive F T y (e,k) = arrival (elapsed a (stream e n b)) (y+d) T k := by
  unfold arrive arrival
  congr 1
  funext j
  simp only [h y hy e _ (min_le_right (CountingPath.d j) T)]

lemma Tracks.at_time (h : Tracks F n b a T d W) (hn : regular n) (hy : |(y:ℝ)| ≤ W)
    (e : Bool) {u : Time} (hu : u ∈ Ioc 0 T) :
    (∃ k : ℕ, k < F (y,e) T ∧ arrive F T y (e,k) = u) ↔
      ring n (y+d) (a+u) ∧ b (y+d,leftLim (n (y+d)) (a+u)) = e := by
  have hreg := ((decomposition n hn b).2 e).1
  rw [← stream_ring hn b e, ← elapsed_ring hreg hu.1, h y hy e T le_rfl]
  simp only [h.arrive_eq hy]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact (arrival_spec (elapsed_regular hreg a) hk).1
  · intro hr
    exact ⟨_,arrival_of_ring (elapsed_regular hreg a) hr hu.2⟩

lemma Tracks.active_launch (h : Tracks F n b a T d W) (hn : regular n)
    (hy : |(y:ℝ)| ≤ W) (hw : w ⊆ Ioc 0 T) (hm : moved a w U)
    {p : Bool × ℕ} (hp : active F T y w p) :
    a+arrive F T y p ∈ U ∧ ring n (y+d) (a+arrive F T y p) ∧
      b (y+d,leftLim (n (y+d)) (a+arrive F T y p)) = p.1 :=
  ⟨(hm.1 _ hp.2).2,(h.at_time hn hy p.1 (hw hp.2)).mp ⟨p.2,hp.1,rfl⟩⟩

lemma Tracks.launch_active (h : Tracks F n b a T d W) (hn : regular n)
    (hy : |(y:ℝ)| ≤ W) (hw : w ⊆ Ioc 0 T) (hm : moved a w U)
    {v : Time} (hv : v ∈ U) (hr : ring n (y+d) v) :
    ∃ p, active F T y w p ∧ a+arrive F T y p = v ∧ p.1 = b (y+d,leftLim (n (y+d)) v) := by
  obtain ⟨u,hu,rfl⟩ := hm.2 _ hv
  obtain ⟨k,hk,he⟩ := (h.at_time hn hy _ (hw hu)).mpr ⟨hr,rfl⟩
  exact ⟨(_,k),⟨hk,he.symm ▸ hu⟩,congrArg (a+·) he,rfl⟩

end Confined

end TetrominoDeposition.Ages.Diagram
