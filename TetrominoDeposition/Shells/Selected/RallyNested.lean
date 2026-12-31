/-
Le Chen. Retain complete marked restrictions through a join. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.RallyOffers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Rally

variable {X : AxisZ} {p q : History} {a b c d : Layer}

lemma within {u v : Layer} (hp : p.Across X none u v)
    (ha : u ≤ a) (hab : a ≤ b) (hb : b ≤ v) : p.Within a b :=
  ⟨hp.2.1.trans_le ha,hab,hb.trans_eq hp.2.2.symm⟩

lemma nested (h : Cutting X) (hp : p.Valid X none) (ha : IsLayer none a)
    (hb : IsLayer none b) (hw : p.Within a b) (hc : c ∈ Icc a b) (hd : d ≤ b) :
    (p.restrict a b).restrict c d = p.restrict c d := by
  have he := (h.1 p none hp a b ha hb hw).2 c hc
  change History.mk _ _ ((p.restrict a b).site c) _ = _
  rw [he]
  suffices hg : ((p.restrict a b).restrict c d).steps = (p.restrict c d).steps by
    exact congrArg (History.mk c d (p.site c)) hg
  simp only [History.restrict,List.filter_filter]
  apply congrArg (fun f : Decision → Bool => p.steps.filter f)
  funext e
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  have := hc.1
  grind

lemma same_site (h : Cutting X) (hp : p.Valid X none) (hq : q.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hw : p.Within a b) (hw' : q.Within a b)
    (he : p.restrict a b = q.restrict a b) (hc : c ∈ Icc a b) : p.site c = q.site c := by
  rw [← (h.1 p none hp a b ha hb hw).2 c hc,he,(h.1 q none hq a b ha hb hw').2 c hc]

lemma join_keep (h : Cutting X) (hp : p.Across X none a b) (hq : q.Across X none b c)
    (he : p.finish = q.start) :
    (p.join q).Across X none a c ∧ (p.join q).finish = q.finish ∧
    (p.join q).restrict a b = p ∧ (p.join q).restrict b c = q := by
  obtain ⟨hu,hv⟩ := splice_two h hp hq he
  obtain ⟨_,_,hl,hr⟩ := h.2.2 p q none hp.1 hq.1 (hp.2.2.trans hq.2.1.symm) he
  rw [hp.2.1,hp.2.2] at hl
  rw [hq.2.1,hq.2.2] at hr
  exact ⟨hu,hv,hl,hr⟩

lemma start_layer (hp : p.Across X none a b) : IsLayer none a := hp.2.1 ▸ hp.1.1

lemma end_layer (hp : p.Across X none a b) : IsLayer none b := hp.2.2 ▸ hp.1.2.1

lemma ordered (hp : p.Across X none a b) : a ≤ b :=
  hp.2.1.symm.trans_le (hp.1.2.2.1.trans_eq hp.2.2)

end Rally

end TetrominoDeposition.Shells.Selected
