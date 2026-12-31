/- Le Chen. I12b sharp. Extend at the silent endpoint and translate both layers. See Exchange.CutsCounted. -/
module

public import TetrominoDeposition.Sh.UprightCutCount.Meet

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts.B2

open Shells Shells.Count
open Exchange Exchange.Moments
open Graphical (Clocks Counts Time)
open Cell (AxisZ)
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

variable {n : Counts} {u : Cell.RecordZ} {T : Time} {X : AxisZ} {p : History}
  {l : Ordered.Offers} {β : ℝ}

lemma extend_axis :
    p.Across (Exchange.Early.axis u n full) none (pre T) (after 0) ↔
      p.Across (axis n) none (pre T) (after 0) := by
  have h (t : ℝ) (ht : t ≤ 0) (i : ℤ) (e : Bool) :
      Launch (Exchange.Early.axis u n full) t (i,e) ↔ Launch (axis n) t (i,e) := by
    simp only [Launch,ite_eq_right ht.not_gt]
    rfl
  exact ⟨Exchange.Early.across_congr fun t ht i e => (h t ht i e).symm,
    Exchange.Early.across_congr h⟩

lemma silent_end (hp : contender n (pre T) (pre 0) (Free l.site l.offer) β p) :
    BNear (Exchange.Early.axis u n full) (pre T) (after 0) (Free l.site l.offer) β
      (endAt (after 0) p) := by
  rw [show pre 0 = before 0 by simp [pre]] at hp
  obtain ⟨hp,r,M,hr,⟨⟨q,hq,hv⟩,hm⟩,hb⟩ := hp
  refine ⟨extend_axis.mpr (extend_end hp),r,M,hr,
    ⟨⟨endAt (after 0) q,extend_axis.mpr (extend_end hq),hv⟩,?_⟩,hb⟩
  rintro s ⟨q',hq',hv'⟩
  exact hm ⟨endAt (before 0) q',shrink_end (Exchange.Early.before_mono
    (neg_nonpos.mpr T.2)) (extend_axis.mp hq'),hv'⟩

def moved (T : Time) (p : History) := carry T 0 (endAt (after 0) p)

lemma moved_near (hX : Rel (T:ℝ) 0 (Exchange.Early.axis u n full) X)
    (hp : contender n (pre T) (pre 0) (Free l.site l.offer) β p) :
    BNear X (before 0) (after T) (Faces (Moments.top l.site l.offer) fun _ => ↑(0:ℝ)) β
      (moved T p) := by
  apply near_top.mpr
  have h := near_carry hX (silent_end (l := l) hp)
  rw [pre,moveLayer_before,moveLayer_after,neg_add_cancel,zero_add] at h
  simp only [sub_zero] at h
  exact h

lemma moved_visit {c : Layer} {i x : ℤ} (hp : Anchor.path n (pre T) (pre 0) p)
    (hc : IsLayer none c) (ht : time c + T ∈ Ico (i:ℝ) (i+1))
    (hi : c ∈ Icc (pre T) (pre 0)) (hx : |(p.site c:ℝ)-x| ≤ β) :
    Visit 1 (β/4) (i,x) (moved T p) := by
  have hm : (endAt (after 0) p).On none c := by
    rw [show pre 0 = before 0 by simp [pre]] at hi
    exact ⟨hc,hp.2.1.le.trans hi.1,hi.2.trans (before_after 0)⟩
  refine ⟨_,carry_on hm,⟨ht.1,ht.2.le⟩,?_⟩

  change |((carry (T:ℝ) 0 (endAt (after 0) p)).site (moveLayer T c):ℝ) - x| ≤ 4*(β/4)
  rw [carry_site,sub_zero,show 4*(β/4) = β by ring]
  exact hx

end TetrominoDeposition.Sh.Upright.Cuts.B2
