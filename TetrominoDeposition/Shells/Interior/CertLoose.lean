/-
Le Chen. Partially specified histories and their required launches. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertStay
public import TetrominoDeposition.Shells.Selected.TraceStrip

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

/-- All decisions follow actual launches. Extra stays may still be missing. -/
structure Loose (X : AxisZ) (a b : ℝ) (p : History) : Prop where
  first : p.first = before a
  last : p.last = after b
  order : p.steps.Pairwise (fun d e => d.post < e.post)
  action : ∀ d ∈ p.steps, d.Allowed ∧ d.post = after (time d.post) ∧
    time d.post ∈ Icc a b ∧ ∃ z, d.tag = some z ∧
      z.1 = p.site (before (time d.post)) ∧ Launch X (time d.post) z

def certTimes (p : History) : Set ℝ := {t | ∃ d ∈ p.steps, time d.post = t}

def owed (X : AxisZ) (a b : ℝ) (p : History) : Set ℝ :=
  {t | t ∈ Icc a b ∧ ∃ e, Launch X t (p.site (before t),e)}

variable {a b t : ℝ} {p : History} {X : AxisZ} {d : Decision}

lemma certTimes_mem (hd : d ∈ p.steps) : time d.post ∈ certTimes p := ⟨d,hd,rfl⟩

lemma certTimes_finite (p : History) : (certTimes p).Finite :=
  (p.steps.finite_toSet.image (fun d : Decision => time d.post))

lemma loose_of_across (hp : p.Across X none (before a) (after b)) : Loose X a b p := by
  refine ⟨hp.2.1,hp.2.2,hp.1.2.2.2.1,fun d hd => ?_⟩
  obtain ⟨ha,hb,c,hc,hr⟩ := hp.1.2.2.2.2.1 d hd
  obtain ⟨t,e,hl,rfl,he,hz⟩ := Diameter.splice_required.mp hr
  rw [he] at hb ⊢
  exact ⟨ha,rfl,⟨Prod.Lex.monotone_fst _ _ (hp.2.1.symm.trans_le hc),
    Prod.Lex.monotone_fst _ _ (hb.trans_eq hp.2.2)⟩,_,hz,rfl,hl⟩

lemma Loose.complete (h : Loose X a b p) (hx : RegularAxis X) (hab : a < b)
    (hu : owed X a b p ⊆ certTimes p) : p.Across X none (before a) (after b) := by
  refine ⟨⟨?_,?_,?_,h.order,?_,?_⟩,h.first,h.last⟩
  · rw [h.first]
    exact .inl rfl
  · rw [h.last]
    exact .inr (.inl rfl)
  · rw [h.first,h.last]
    exact Prod.Lex.toLex_le_toLex.mpr (.inl hab)
  · intro d hd
    obtain ⟨had,he,ht,⟨i,e⟩,hz,hi,hl⟩ := h.action d hd
    change i = _ at hi
    subst i
    exact ⟨had,he.trans_le ((Selected.after_mono ht.2).trans_eq h.last.symm),
      _,h.first.trans_le (Selected.before_mono ht.1),
      Diameter.splice_required.mpr ⟨_,e,hl,rfl,he,hz⟩⟩
  · intro c r z hc hr hs
    obtain ⟨t,e,ht,rfl,rfl,rfl⟩ := Diameter.splice_required.mp hs
    have hh : t ∈ Icc a b := ⟨Prod.Lex.monotone_fst _ _ (h.first.symm.trans_le hc),
      Prod.Lex.monotone_fst _ _ (hr.trans_eq h.last)⟩
    obtain ⟨d,hd,he⟩ := hu ⟨hh,e,ht⟩
    obtain ⟨_,he',_,z,hz,_,hl⟩ := h.action d hd
    rw [he] at hl he'
    exact ⟨d,hd,he',hz.trans (congrArg some (Selected.launch_unique hx hl ht))⟩

end TetrominoDeposition.Shells.Interior
