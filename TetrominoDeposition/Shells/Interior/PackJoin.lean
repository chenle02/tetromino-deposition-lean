/-
Le Chen. Join rounded paths at their common quantile. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.PackStrip
public import TetrominoDeposition.Shells.Diameter.SpliceJoin
public import TetrominoDeposition.Shells.Diameter.SpliceSum

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

namespace Pack

open Cell (AxisZ)
open Diameter (splice_cost_split splice_start splice_join_reward splice_two)

variable {ι : Type} [Fintype ι] {X : AxisZ} {J : Set ℤ} {p : ι → History} {a b c : Layer}
  {m : ι → ℝ} {v : ℝ}

lemma join_cost {q r : History} (he : q.last = r.first) (v : ℝ) :
    (q.join r).cost v = q.cost v + r.cost v := by
  simp only [History.cost,splice_join_reward,Int.cast_add,History.duration,he]
  dsimp only [History.join]
  ring

lemma Strip.glue (hs : Strip X J p a b) (hc : Cutting X) (hm : ∀ i, 0 ≤ m i)
    (hl : IsLayer none c) (hac : a ≤ c) (hcb : c ≤ b)
    (h₁ : Round X J m p v a c) (h₂ : Round X J m p v c b) : Round X J m p v a b := by
  obtain ⟨F,hf,he,hleft⟩ := h₁
  obtain ⟨G,hg,hh,hright⟩ := h₂
  refine ⟨fun t => F t + G t,hf.add hg,?_,?_⟩
  · rw [intervalIntegral.integral_add hf.intervalIntegrable hg.intervalIntegrable,
      he,hh,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add,splice_cost_split hc (hs.valid i) hs.first hl hs.last (hs.span i) hac hcb v]
  intro t ht
  obtain ⟨q,hq,hqJ,hfq,hqr⟩ := hleft t ht
  obtain ⟨r,hr,hrJ,hgr,hrr⟩ := hright t ht
  have hs : q.finish = r.start := by
    rw [History.finish,hq.2.2,splice_start hc hr.1,hr.2.1]
    exact Rank.unique hm (hqr c ⟨hac,le_rfl⟩) (hrr c ⟨le_rfl,hcb⟩)
  refine ⟨q.join r,(splice_two hc hq hr hs).1,cyl_join hc hq hr hs hqJ hrJ,?_,?_⟩
  · simp only [hfq,hgr,join_cost (hq.2.2.trans hr.2.1.symm)]
  obtain ⟨hl,hr'⟩ := Selected.joined_sites hc hq hr hs
  intro d hd
  rcases le_total d c with h | h
  · rw [hl d ⟨hd.1,h⟩]
    exact hqr d ⟨hd.1,h⟩
  · rw [hr' d ⟨h,hd.2⟩]
    exact hrr d ⟨h,hd.2⟩

end Pack

end TetrominoDeposition.Shells.Interior
