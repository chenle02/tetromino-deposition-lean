/-
Le Chen. Join through the candidate between the prescribed exterior faces. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Free.Objects
public import TetrominoDeposition.Shells.Diameter.SpliceJoin
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales)

variable {S : Scales} {a s v C : ℝ} {z i j : ℤ} {X : AxisZ} {p : History}

lemma extend_candidate (hc : Cutting X) (h : Bridges S v C a s z i j X)
    (hp : Candidate S a s z i j X p) :
    ∃ w : History, Diameter.panel (a-s) (3*s) X w ∧
      w.start = anchor S s z i ∧ w.finish = anchor S s z j ∧
      w.cost v ≤ 2*C*S.B s - p.centered v := by
  obtain ⟨⟨hv,_,_,hi,hj⟩,l,hl,u,hu,_,hl',hu'⟩ := hp
  obtain ⟨q,⟨hq,hqi,hqe⟩,hqv⟩ := h.1 l hl _ hi
  obtain ⟨r,⟨hr,hri,hre⟩,hrv⟩ := h.2 u hu _ hj
  obtain ⟨w,hw,hs,hf,he⟩ :=
    Diameter.splice_join hc hq ⟨hv,hl',hu'⟩ hr hqe hri.symm
  refine ⟨w,hw,hs.trans hqi,hf.trans hre,?_⟩
  have hd : w.duration = q.duration + p.duration + r.duration := by
    simp only [History.duration,hw.2.1,hw.2.2,hq.2.1,hq.2.2,hl',hu',hr.2.1,hr.2.2]
    ring
  rw [History.cost,hd,he,Int.cast_add,Int.cast_add,History.centered]
  unfold History.cost at hqv hrv
  linarith only [hqv,hrv]

lemma anchor_distance (S : Scales) (s : ℝ) (z i j : ℤ) :
    |(i:ℝ)-j| * S.W s ≤ |((anchor S s z j - anchor S s z i : ℤ) : ℝ)| := by
  have he : ((anchor S s z j - anchor S s z i : ℤ) : ℝ) =
      ((j:ℝ)-i)*(⌈S.W s⌉:ℤ) := by
    simp only [anchor,Int.cast_sub,Int.cast_add,Int.cast_mul]
    ring
  have hh : 0 ≤ S.W s := sq_nonneg _
  rw [he,abs_mul,abs_sub_comm (j:ℝ),abs_of_nonneg (hh.trans (Int.le_ceil _))]
  exact mul_le_mul_of_nonneg_left (Int.le_ceil _) (abs_nonneg _)

end TetrominoDeposition.Shells.Free
