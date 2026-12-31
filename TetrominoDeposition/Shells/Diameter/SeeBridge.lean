/-
Le Chen. A measurable comparison using the same offer across the gap. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.SeeLeads

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

variable {U : Region} {a T b w u t z : ℝ} {m : ℕ} {l : Layout m} {r : Fin m → ℝ}
  {s : AxisZ → ℝ} {floor : Option ℝ} {I : Set ℤ}

lemma sees_bridge : ∃ A, Reads (Bridge a T (l.price r) U floor b u t I z) A := by
  have H : Visible id (fun X =>
      ∃ p : History, p.Across X none (before a) (before u) ∧
      ∃ q : History, q.Across X none (before (u+t)) (after (a+T)) ∧
        p.finish ∈ I ∧ q.start ∈ I ∧ ∃ i, l.admits i p.start q.finish ∧
        Clears a T (l.price r) U floor X (r i + p.reward + z + q.reward - b)) := by
    refine Visible.path measurable_id fun p hp => Visible.path measurable_id fun q hq =>
      Visible.and (Visible.of_meas ((Set.to_countable I).measurableSet.preimage hp.finish))
      (Visible.and (Visible.of_meas ((Set.to_countable I).measurableSet.preimage hq.start)) ?_)
    refine Visible.ex fun i => (Visible.admits i hp.start hq.finish).and (Visible.clears ?_)
    exact (((measurable_const.add hp.reward).add measurable_const).add hq.reward).sub
      measurable_const
  suffices Visible id (Bridge a T (l.price r) U floor b u t I z) from this
  refine H.congr fun X _ => ⟨?_,?_⟩
  · rintro ⟨p,hp,q,hq,hi,hj,i,he,h⟩
    exact ⟨p,q,hp,hq,hi,hj,r i,Layout.price_iff.mpr ⟨i,he,rfl⟩,h⟩
  · rintro ⟨p,q,hp,hq,hi,hj,y,he,h⟩
    obtain ⟨i,hi',rfl⟩ := Layout.price_iff.mp he
    exact ⟨p,hp,q,hq,hi,hj,i,hi',h⟩

end TetrominoDeposition.Shells.Diameter
