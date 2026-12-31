/-
Le Chen. Identity at a quiet time and one rewarded stay on insertion. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.SplicePersist
public import TetrominoDeposition.Cell.Rule

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

variable {X : AxisZ} {p : History} {s t : ℝ} {z : Cell.Tag}

lemma splice_before_lt_after (t : ℝ) : before t < after t :=
  Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,show (0 : Fin 3) < 2 by decide⟩)

lemma splice_instant_eq (h₁ : before t ≤ before s) (h₂ : after s ≤ after t) :
    s = t :=
  le_antisymm (Prod.Lex.monotone_fst _ _ h₂) (Prod.Lex.monotone_fst _ _ h₁)

lemma splice_quiet (hquiet : ∀ u, ¬ Launch X t u)
    (hp : p.Across X none (before t) (after t)) :
    p.finish = p.start ∧ p.reward = 0 := by
  have he : p.steps = [] := by
    cases he : p.steps with
    | nil => rfl
    | cons d ds =>
      obtain ⟨_,hb,c,hc,hr⟩ := hp.1.2.2.2.2.1 d (by rw [he]; exact List.mem_cons_self)
      obtain ⟨s,e,hs,rfl,he',_⟩ := splice_required.mp hr
      have hst := splice_instant_eq (hp.2.1.symm.trans_le hc)
        (he'.symm.trans_le (hb.trans_eq hp.2.2))
      exact (hquiet _ (hst ▸ hs)).elim
  simp [History.finish,History.site,History.word,History.reward,he,Cell.tracedSites]

def spliceStay (t : ℝ) (z : Cell.Tag) : History :=
  ⟨before t,after t,z.1,[⟨after t,some z,0⟩]⟩

lemma spliceStay_site (t : ℝ) (z : Cell.Tag) (c : Layer) :
    (spliceStay t z).site c = z.1 := by
  simp only [History.site,History.word,spliceStay,List.map_cons,List.map_nil]
  generalize List.length _ = n
  cases n <;> simp [Cell.tracedSites]

lemma splice_stay (honly : ∀ u, Launch X t u ↔ u = z) :
    (spliceStay t z).Across X none (before t) (after t) ∧
      (spliceStay t z).finish = z.1 ∧ (spliceStay t z).reward = 1 := by
  have hm : (0:ℤ) ∈ Graphical.readers (Cell.cell z.2) := by
    rw [(Cell.cell_data z.2).2.1]
    split <;> simp
  refine ⟨⟨⟨.inl rfl,.inr (.inl rfl),(splice_before_lt_after t).le,?_,?_,?_⟩,rfl,rfl⟩,
    spliceStay_site t z _,?_⟩
  · simp [spliceStay]
  · intro d hd
    simp only [spliceStay,List.mem_singleton] at hd
    subst d
    refine ⟨hm,le_rfl,before t,le_rfl,splice_required.mpr ?_⟩
    rw [spliceStay_site]
    exact ⟨t,z.2,(honly _).mpr rfl,rfl,rfl,rfl⟩
  · intro a b tag ha hb hr
    obtain ⟨s,e,hs,rfl,rfl,rfl⟩ := splice_required.mp hr
    have hst := splice_instant_eq (t:=t) ha hb
    subst s
    have hu := (honly _).mp hs
    exact ⟨⟨after t,some z,0⟩,List.mem_cons_self,rfl,congrArg some hu.symm⟩
  · simp [History.reward,Decision.reward,spliceStay,(Cell.cell_data z.2).2.2 0 hm]

end TetrominoDeposition.Shells.Diameter
