/-
Le Chen. A crossing can be located on the finite union of the two lists. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Single
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.CuttingPlanarity

open Graphical

variable {X : Cell.AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}

abbrev unionSteps (p q : History) := p.steps ++ q.steps

lemma union_bounds (hp : p.Across X o a b) (hq : q.Across X o a b)
    {d : Decision} (hd : d ∈ unionSteps p q) : a < d.post ∧ d.post ≤ b := by
  rcases List.mem_append.mp hd with hm | hm
  · exact ⟨hp.2.1.symm.trans_lt (step_bounds hp.1 hm).1,
      (step_bounds hp.1 hm).2.trans_eq hp.2.2⟩
  · exact ⟨hq.2.1.symm.trans_lt (step_bounds hq.1 hm).1,
      (step_bounds hq.1 hm).2.trans_eq hq.2.2⟩

/-- Under an initial weak order, any strict reversal can be witnessed at
one of the finitely many completed steps. -/
lemma reversal_post (hp : p.Across X o a b) (hq : q.Across X o a b)
    (hs : p.start ≤ q.start) (hc : a ≤ c) (h : q.site c < p.site c) :
    ∃ d ∈ unionSteps p q, d.post ≤ c ∧ q.site d.post < p.site d.post := by
  let S := {d ∈ unionSteps p q | d.post ≤ c}
  have he : S.Nonempty := by
    by_contra hn
    have hlt : ∀ d ∈ unionSteps p q, c < d.post :=
      fun d hd => lt_of_not_ge fun le => hn ⟨d,hd,le⟩
    have ep := site_quiet hp.1.2.2.2.1 (hp.2.1.trans_le hc)
      (fun d hd _ => hlt d (List.mem_append.mpr (.inl hd)))
    have eq := site_quiet hq.1.2.2.2.1 (hq.2.1.trans_le hc)
      (fun d hd _ => hlt d (List.mem_append.mpr (.inr hd)))
    rw [← ep,← eq,site_initial hp.1,site_initial hq.1] at h
    exact h.not_ge hs
  have hf : S.Finite := (unionSteps p q).finite_toSet.subset fun _ hd => hd.1
  obtain ⟨d,⟨hd,hle⟩,hm⟩ := Set.exists_max_image S Decision.post hf he
  have hlt : ∀ e ∈ unionSteps p q, d.post < e.post → c < e.post :=
    fun e hmem lt => lt_of_not_ge fun le => lt.not_ge (hm e ⟨hmem,le⟩)
  refine ⟨d,hd,hle,?_⟩
  rw [site_quiet hp.1.2.2.2.1 hle (fun e he => hlt e (List.mem_append.mpr (.inl he))),
      site_quiet hq.1.2.2.2.1 hle (fun e he => hlt e (List.mem_append.mpr (.inr he)))]
  exact h

end TetrominoDeposition.Shells.CuttingPlanarity
