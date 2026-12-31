/-
Le Chen. Recover complete ordinary histories from agreement of traces. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Jump

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.CuttingPlanarity

open Graphical

variable {X : Cell.AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}

/-- Positions on ordinary layers determine even a decision that stays put.
The pre-site forces its tag by completeness of the other history. -/
lemma step_of_same (hp : p.Across X none a b) (hq : q.Across X none a b)
    (hs : ∀ x, IsLayer none x → x ∈ Icc a b → p.site x = q.site x)
    {d : Decision} (hd : d ∈ p.steps) : d ∈ q.steps := by
  obtain ⟨t,e,hl,he,hz,hL,_⟩ := ordinary_step hp.1 hd
  have ha : a ≤ before t := hp.2.1.symm.trans_le hl
  have hb : after t ≤ b := he.symm.trans_le ((step_bounds hp.1 hd).2.trans_eq hp.2.2)
  have h₀ := hs _ (pre_layer _ t) ⟨ha,(pre_lt_post t).le.trans hb⟩
  have h₁ := hs _ (post_layer _ t) ⟨ha.trans (pre_lt_post t).le,hb⟩
  rw [h₀] at hL hz
  have hr : Required X none (q.site (before t)) (before t) (after t)
      (some (q.site (before t),e)) := .inl ⟨t,e,hL,rfl,rfl,rfl⟩
  obtain ⟨d',hm,he',hz'⟩ := hq.1.2.2.2.2.2 _ _ _ (hq.2.1.trans_le ha)
    (hb.trans_eq hq.2.2.symm) hr
  rw [site_move hp.1 hd he,site_move hq.1 hm he',h₀] at h₁
  have eq : d = d' := by
    have hx := he.trans he'.symm
    have hy := hz.trans hz'.symm
    have hw := add_left_cancel h₁
    cases d; cases d'
    simp only [Decision.mk.injEq]
    exact ⟨hx,hy,hw⟩
  exact eq.symm ▸ hm

lemma same_trace (hp : p.Across X none a b) (hq : q.Across X none a b)
    (hs : ∀ x, IsLayer none x → x ∈ Icc a b → p.site x = q.site x) : p = q := by
  have he := hp.2.1.trans hq.2.1.symm
  have hf := hp.2.2.trans hq.2.2.symm
  have hstart := hs _ hp.1.1 ⟨hp.2.1.symm.le,hp.1.2.2.1.trans_eq hp.2.2⟩
  rw [site_initial hp.1,he,site_initial hq.1] at hstart
  have hsteps := ordered_eq hp.1.2.2.2.1 hq.1.2.2.2.1 fun _ =>
    ⟨step_of_same hp hq hs,step_of_same hq hp (fun x l h => (hs x l h).symm)⟩
  cases p; cases q
  simp only [History.mk.injEq]
  exact ⟨he,hf,hstart,hsteps⟩

end TetrominoDeposition.Shells.CuttingPlanarity
