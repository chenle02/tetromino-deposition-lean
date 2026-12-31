/-
Le Chen. The first strict reversal and the weak endpoint crossing test. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Meet

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.CuttingPlanarity

open Graphical

variable {X : Cell.AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}

/-- The first reversing post has a meeting immediately before it. -/
lemma first_reversal (hX : RegularAxis X) (hp : p.Across X none a b) (hq : q.Across X none a b)
    (hs : p.start ≤ q.start) (hc : a ≤ c) (h : q.site c < p.site c) :
    ∃ t : ℝ, t ≠ 0 ∧ a ≤ before t ∧ after t ≤ b ∧
      p.MeetsAt q none (before t) ∧ q.site (after t) < p.site (after t) := by
  let S := {d ∈ unionSteps p q | q.site d.post < p.site d.post}
  have hf : S.Finite := (unionSteps p q).finite_toSet.subset fun _ hd => hd.1
  obtain ⟨e,he,_,he'⟩ := reversal_post hp hq hs hc h
  obtain ⟨d,⟨hd,hr⟩,hm⟩ := Set.exists_min_image S Decision.post hf ⟨e,he,he'⟩
  obtain ⟨t,ht,ha,heq⟩ := union_launch hp hq hd
  have hb := heq.symm.trans_le (union_bounds hp hq hd).2
  have hl : p.site (before t) ≤ q.site (before t) := by
    by_contra! hlt
    obtain ⟨f,hf,hle,hr'⟩ := reversal_post hp hq hs ha hlt
    exact (pre_lt_post t).not_ge (heq.symm.trans_le ((hm f ⟨hf,hr'⟩).trans hle))
  rw [heq] at hr
  exact ⟨t,ht,ha,hb,meets hp hq (pre_layer _ _) ⟨ha,(pre_lt_post t).le.trans hb⟩
    (meet_of_flip hX hp.1 hq.1 hl hr),hr⟩

lemma crossing (hX : RegularAxis X) (hp : p.Across X none a b) (hq : q.Across X none a b)
    (hs : p.start ≤ q.start) (hf : q.finish ≤ p.finish) : ∃ c, p.MeetsAt q none c := by
  have hb : q.site b ≤ p.site b := by
    simpa only [History.finish,hq.2.2,hp.2.2] using hf
  have hab : a ≤ b := hp.2.1.symm.trans_le (hp.1.2.2.1.trans_eq hp.2.2)
  rcases hb.eq_or_lt with eq | lt
  · exact ⟨b,meets hp hq (hp.2.2 ▸ hp.1.2.1) ⟨hab,le_rfl⟩ eq.symm⟩
  · obtain ⟨_,_,_,_,hm,_⟩ := first_reversal hX hp hq hs hab lt
    exact ⟨_,hm⟩

end TetrominoDeposition.Shells.CuttingPlanarity
