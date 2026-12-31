/-
Le Chen. Eligibility of a proposed launch from the retained past. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.MaskPast

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {p q : ParentHistory} {K L : Bits} {r s t T v : Time} {i j : ℤ}
  {a b : Bool} {u : ℝ} {w : Set Time} {l : List ℤ}

open scoped Topology

lemma sameBefore.fires_iff (h : sameBefore p q t) (hv : v < t) (i : ℤ) (g : Mark) :
    fires p.1.1 (marks p.1.2) i v g ↔ fires q.1.1 (marks q.1.2) i v g := by
  obtain ⟨he,hd⟩ := h i v hv
  constructor
  · rintro ⟨hr,hg⟩
    exact ⟨he.mp hr,(congrArg cell (hd hr).1).symm.trans hg⟩
  · rintro ⟨hr,hg⟩
    exact ⟨he.mpr hr,(congrArg cell (hd (he.mpr hr)).1).trans hg⟩

lemma sameBefore.value (h : sameBefore p q t) (hp : good p.1.1) (hq : good q.1.1)
    (hv : v < t) (u : ℝ) (j : ℤ) :
    flow realStep p.1.1 (marks p.1.2) 0 (initialLine u) v j =
      flow realStep q.1.1 (marks q.1.2) 0 (initialLine u) v j := by
  obtain ⟨k,hk⟩ := hp.2 0 v bot_le j
  refine local_flow reads_real hp (marks p.1.2) 0 v bot_le j (k+1) hk
    _ (marks q.1.2) _ _ hq (fun _ _ => rfl) ?_ v ⟨bot_le,le_rfl⟩
  exact fun i _ _ hw g => h.fires_iff (hw.2.trans_lt hv) i g

lemma sameBefore.leftValue (h : sameBefore p q t) (hp : good p.1.1) (hq : good q.1.1)
    (hv : v ≤ t) (hz : 0 < v) (u : ℝ) (j : ℤ) :
    leftLim (fun s => flow realStep p.1.1 (marks p.1.2) 0 (initialLine u) s j) v =
      leftLim (fun s => flow realStep q.1.1 (marks q.1.2) 0 (initialLine u) s j) v := by
  have := nhdsLT_neBot_of_exists_lt ⟨0,hz⟩
  apply leftLim_eq_of_tendsto
  refine ((flow_cadlag reads_real hq (marks q.1.2) 0 (initialLine u) j).tendsto_nhdsLT_leftLim v).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (h.value hp hq (lt_of_lt_of_le hw hv) u j).symm

lemma sameBefore.offset (h : sameBefore p q t) (hp : good p.1.1) (hq : good q.1.1)
    (hv : v ≤ t) (hz : 0 < v) (u : ℝ) (i : ℤ) (a b : Bool) :
    proposedOffset u v p i a b = proposedOffset u v q i a b :=
  congrArg (bestMove a true b) (funext fun c => h.leftValue hp hq hv hz u (i+c))

end TetrominoDeposition.Cell
