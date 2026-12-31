/-
Le Chen. A joined path has the two original traces. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Bounds

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.CuttingPlanarity

open Graphical

variable {X : Cell.AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}

lemma join_ordered (hp : p.Valid X o) (hq : q.Valid X o) (h : p.last = q.first) :
    Ordered (p.join q).steps := by
  refine List.pairwise_append.mpr ⟨hp.2.2.2.1,hq.2.2.2.1,?_⟩
  intro d hd e he
  exact ((step_bounds hp hd).2.trans_eq h).trans_lt (step_bounds hq he).1

lemma join_left (hp : p.Valid X o) (hq : q.Valid X o) (h : p.last = q.first)
    (hle : c ≤ p.last) : (p.join q).site c = p.site c := by
  rw [site_delta (join_ordered hp hq h),site_delta hp.2.2.2.1]
  have he : past (p.join q).steps c = past p.steps c ++ past q.steps c :=
    List.filter_append _ _
  rw [he,past_empty hq (hle.trans_eq h),List.append_nil]
  rfl

lemma join_right (hp : p.Valid X o) (hq : q.Valid X o) (h : p.last = q.first)
    (he : p.finish = q.start) (hle : q.first ≤ c) : (p.join q).site c = q.site c := by
  rw [site_delta (join_ordered hp hq h),site_delta hq.2.2.2.1]
  have hw : past (p.join q).steps c = past p.steps c ++ past q.steps c :=
    List.filter_append _ _
  rw [hw,past_full hp (h.trans_le hle),delta_append,← add_assoc]
  change p.start + _ + _ = _
  rw [← finish_delta hp,he]

end TetrominoDeposition.Shells.CuttingPlanarity
