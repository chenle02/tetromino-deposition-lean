/-
Le Chen. Attainment and the actual offer used by a winning path. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Ordinary

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.CuttingPlanarity

variable {P : History → Prop} {f : Price} {p : History}
  {initial : ℤ → ℝ → Prop} {terminal : ℤ → WithBot ℝ} {m : ℝ}

lemma maximum_greatest (h : Maximum P f ↑m) :
    IsGreatest {s | ∃ q, Scores P f q s} m := by
  rcases h with ⟨_,he⟩ | ⟨r,hr,he⟩
  · exact (WithBot.coe_ne_bot he).elim
  · rw [WithBot.coe_eq_coe.mp he]
    exact hr

lemma winner_exists (h : Attained P f) : ∃ p, Winner P f p := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨p,hp⟩ := (maximum_greatest hm).1
  exact ⟨p,m,m,hm,hp,(sub_self m).symm⟩

lemma winner_mem (h : Winner P f p) : P p := by
  obtain ⟨_,_,_,hs,_⟩ := h
  exact hs.1

/-- Keep one witness of the initial offer, even when there are repeats. -/
lemma winner_offer (h : Winner P (SplitPrice initial terminal) p) :
    ∃ s t : ℝ, initial p.start s ∧ terminal p.finish = ↑t ∧
      Maximum P (SplitPrice initial terminal) ↑(s + t + p.reward) := by
  obtain ⟨m,v,hm,⟨_,r,⟨s,t,hs,ht,hr⟩,hv⟩,hz⟩ := h
  rw [sub_eq_zero.mp hz.symm,hv,hr] at hm
  exact ⟨s,t,hs,ht,hm⟩

lemma offer_le (hm : Maximum P (SplitPrice initial terminal) ↑m) (hp : P p)
    {s t : ℝ} (hs : initial p.start s) (ht : terminal p.finish = ↑t) :
    s + t + p.reward ≤ m :=
  (maximum_greatest hm).2
    (show s + t + p.reward ∈ {v | ∃ q, Scores P (SplitPrice initial terminal) q v} from
      ⟨p,hp,s+t,⟨s,t,hs,ht,rfl⟩,rfl⟩)

end TetrominoDeposition.Shells.CuttingPlanarity
