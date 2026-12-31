/-
Le Chen. Recover the displacement on the two sides of one occupied launch. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Single
public import TetrominoDeposition.Shells.CuttingPlanarity.Launch

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.CuttingPlanarity

open Graphical

variable {X : Cell.AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}
variable {t : ℝ} {d : Decision}

/-- Every post in this gap must be its final layer. -/
lemma only_post (hp : p.Valid X none) (hd : d ∈ p.steps)
    (hl : before t < d.post) (hr : d.post ≤ after t) : d.post = after t := by
  obtain ⟨r,_,_,he,_⟩ := ordinary_step hp hd
  rw [he] at hl hr ⊢
  have h₁ : t ≤ r := Prod.Lex.monotone_fst _ _ hl.le
  have h₂ : r ≤ t := Prod.Lex.monotone_fst _ _ hr
  rw [le_antisymm h₁ h₂]

lemma site_move (hp : p.Valid X none) (hd : d ∈ p.steps) (he : d.post = after t) :
    p.site (after t) = p.site (before t) + d.move := by
  have ho := hp.2.2.2.1
  have hl : (p.restrict (before t) (after t)).steps = [d] := by
    refine ordered_eq (piece_ordered ho) (by simp [Ordered]) ?_
    intro e
    rw [mem_piece,List.mem_singleton]
    constructor
    · rintro ⟨hm,hb,ha⟩
      exact unique_post ho hm hd ((only_post hp hm hb ha).trans he.symm)
    · rintro rfl
      exact ⟨hd,(pre_lt_post t).trans_eq he.symm,he.le⟩
  rw [site_delta ho,site_delta ho,← past_piece ho ⟨(pre_lt_post t).le,le_rfl⟩,hl,
    delta_append,add_assoc]
  simp [past,delta,he]

lemma change_launch (hp : p.Valid X none) (hne : p.site (before t) ≠ p.site (after t)) :
    ∃ e, Launch X t (p.site (before t),e) ∧
      p.site (before t) - 1 ≤ p.site (after t) ∧ p.site (after t) ≤ p.site (before t) + 1 := by
  have hex : ∃ d ∈ p.steps, before t < d.post ∧ d.post ≤ after t := by
    by_contra! h
    exact hne (site_quiet hp.2.2.2.1 (pre_lt_post t).le h)
  obtain ⟨d,hd,hb,ha⟩ := hex
  obtain ⟨s,e,_,hs,_,hl,hlo,hhi⟩ := ordinary_step hp hd
  have he := only_post hp hd hb ha
  have het : s = t := congrArg time (hs.symm.trans he)
  subst s
  exact ⟨e,hl,by rw [site_move hp hd he]; omega⟩

end TetrominoDeposition.Shells.CuttingPlanarity
