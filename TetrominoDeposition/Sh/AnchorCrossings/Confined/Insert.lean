/- Le Chen. D1–D3, IV.1. Insertion preserves every old decision layer, including moves. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Reader
public import TetrominoDeposition.Shells.Selected.StayInsert
public import TetrominoDeposition.Shells.CuttingPlanarity.Cutting

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined

open Graphical Shells Shells.Diameter
open Cell (AxisZ Tag)
open Refill (cost)

variable {X Y : AxisZ} {p q : History} {a b : Layer}

/-- Recording the same sites on all layers prevents the new path from
skipping an old decision. Its list of completed layers can only grow. -/
lemma length_le (hp : p.Across X none a b) (hq : q.Across Y none a b)
    (hl : ∀ t z, Launch X t z → Launch Y t z)
    (hs : ∀ c, IsLayer none c → c ∈ Icc a b → q.site c = p.site c) :
    p.steps.length ≤ q.steps.length := by
  have hn : (p.steps.map Decision.post).Nodup := by
    refine (List.pairwise_map.mpr hp.1.2.2.2.1).imp ?_
    exact fun h => ne_of_lt h
  rw [← List.length_map (f := Decision.post),← List.length_map (f := Decision.post) (as := q.steps)]
  refine hn.length_le_of_subset ?_
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨_,hb,u,ha,hreq⟩ := hp.1.2.2.2.2.1 d hd
  obtain ⟨t,e,ht,rfl,he,htag⟩ := splice_required.mp hreq
  have h₁ : a ≤ before t := hp.2.1.symm.trans_le ha
  have h₂ : d.post ≤ b := hb.trans_eq hp.2.2
  have h₃ : before t ≤ d.post := (splice_before_lt_after t).le.trans_eq he.symm
  have hreq' : Required Y none (q.site (before t)) (before t) d.post d.tag := by
    rw [hs _ (.inl rfl) ⟨h₁,h₃.trans h₂⟩]
    exact splice_required.mpr ⟨t,e,hl _ _ ht,rfl,he,htag⟩
  obtain ⟨d',hd',he',_⟩ := hq.1.2.2.2.2.2 _ _ _ (hq.2.1.trans_le h₁)
    (h₂.trans_eq hq.2.2.symm) hreq'
  exact List.mem_map.mpr ⟨d',hd',he'⟩

/-- The ordinary stay insertion provides sites. Compare square costs by
the two lengths, since the ordinary reward does not count every move. -/
theorem link_increasing {J : Set ℤ} {i j : ℤ} {v K : ℝ} {E : Set AxisZ}
    (he : Reads (link a b J i j v K) E) (R : Region) : R.Increasing E := by
  intro X Y hx hy t _ z _ hquiet hnew hE
  obtain ⟨p,⟨hp,hi,hj⟩,hc,hk⟩ := (he.2 X hx).mp hE
  obtain ⟨q,hq,hs,hf,_,hm⟩ := Selected.stay_insert (CuttingPlanarity.cutting X)
    (CuttingPlanarity.cutting Y) hquiet hnew hp
  refine (he.2 Y hy).mpr ⟨q,⟨hq,hs.trans hi,hf.trans hj⟩,?_,le_trans ?_ hk⟩
  · intro c h
    have hr : c ∈ Icc a b := by rw [← hq.2.1,← hq.2.2]; exact h.2
    rw [hm c h.1 hr]
    exact hc c ⟨h.1,by rw [hp.2.1,hp.2.2]; exact hr⟩
  · have hl := length_le hp hq (fun s w h => (hnew s w).mpr (.inl h)) hm
    rw [Refill.cost,Refill.cost,History.duration,History.duration,hq.2.1,hq.2.2,hp.2.1,hp.2.2]
    exact sub_le_sub_left (Nat.cast_le.mpr hl) _

end TetrominoDeposition.Sh.Crossing.Confined
