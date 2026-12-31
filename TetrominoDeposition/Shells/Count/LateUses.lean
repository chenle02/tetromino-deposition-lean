/-
Le Chen. Shared decisions are meetings on the pre-launch layer. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.LateCore

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (splice_restrict)

namespace Late

variable {Y : AxisZ} {p q : History} {a c a' c' : Layer} {t T : ℝ} {w : Tag}

lemma before_use (hp : p.Valid Y none) (hu : (p.restrict a c).Uses t w) :
    p.On none (before t) ∧ p.site (before t) = w.1 ∧ after t ≤ c := by
  obtain ⟨d,hd,rfl,hz⟩ := hu
  obtain ⟨he,hl⟩ := List.mem_filter.mp hd
  have ht : a < d.post ∧ d.post ≤ c := of_decide_eq_true hl
  refine ⟨(Selected.action_before hp d he).1,?_,(Exc.post_form hp d he).symm.trans_le ht.2⟩
  obtain ⟨_,_,_,_,hr⟩ := hp.2.2.2.2.1 d he
  obtain ⟨s,e,_,rfl,hpost,htag⟩ := Diameter.splice_required.mp hr
  rw [hpost]
  exact congrArg Prod.fst (Option.some.inj (htag.symm.trans hz))

lemma separate (he : Early T p q) (hp : p.Valid Y none) (hq : q.Valid Y none)
    (ht : time c ≤ T) : (p.restrict a c).SeparateUses (q.restrict a' c') := by
  intro s z hs hz
  obtain ⟨hl,hs',hr⟩ := before_use hp hs
  obtain ⟨hl',hz',_⟩ := before_use hq hz
  exact he (before s) ((Interior.time_mono hr).trans ht) ⟨hl,hl',hs'.trans hz'.symm⟩

end Late

end TetrominoDeposition.Shells.Count
