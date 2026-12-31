/-
Le Chen. Spacing survives a restriction to any two matching closed faces. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinCuts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab spliceFace splicePanel)
open Variables (Scales)

variable {a t w : ℝ} {X Y : AxisZ} {p q : History} {m j : ℕ}

lemma twin_restrict_close (hc : Cutting X) (hd : Cutting Y)
    (hp : p.Valid X none) (hq : q.Valid Y none) (hs : p.Close q none w)
    {b c : Layer} (hb : IsLayer none b) (he : IsLayer none c)
    (hu : p.Within b c) (hv : q.Within b c) :
    (p.restrict b c).Close (q.restrict b c) none w := by
  intro d h _
  have hi : d ∈ Icc b c := h.2
  rw [(hc.1 p none hp b c hb he hu).2 d hi,(hd.1 q none hq b c hb he hv).2 d hi]
  exact hs _ ⟨h.1,hu.1.trans hi.1,hi.2.trans hu.2.2⟩
    ⟨h.1,hv.1.trans hi.1,hi.2.trans hv.2.2⟩

lemma panel_within (hp : panel a (m*t) X p) :
    p.Within (before a) (before (a+m*t)) := by
  rw [← hp.2.1,← hp.2.2]
  exact ⟨le_rfl,hp.1.2.2.1,le_rfl⟩

lemma twin_distances (hc : Cutting X) (hd : Cutting Y)
    (hp : panel a (m*t) X p) (hq : panel a (m*t) Y q)
    (hs : p.Close q none w) (ht : 0 < t) (hj : j < m) :
    let P := splicePanel p a t j
    let Q := splicePanel q a t j
    |(P.start:ℝ)-Q.start| ≤ w ∧ |(P.finish:ℝ)-Q.finish| ≤ w ∧
      |(P.site (middle (a+j*t) t):ℝ)-Q.site (middle (a+j*t) t)| ≤ w := by
  let P := splicePanel p a t j
  let Q := splicePanel q a t j
  have h₁ : panel (a+j*t) t X P := (twin_panel_sum hc ht hp 0).1 j hj
  have h₂ : panel (a+j*t) t Y Q := (twin_panel_sum hd ht hq 0).1 j hj
  have h : P.Close Q none w :=
    twin_restrict_close hc hd hp.1 hq.1 hs (.inl rfl) (.inl rfl)
      (Diameter.splicePanel_within ht.le (panel_within hp) hj)
      (Diameter.splicePanel_within ht.le (panel_within hq) hj)
  have hh (c : Layer) (hl : IsLayer none c) (hu : P.first ≤ c) (hv : c ≤ P.last) :
      |(P.site c:ℝ)-Q.site c| ≤ w := h _ ⟨hl,hu,hv⟩ ⟨hl,hu,hv⟩
  refine ⟨?_,hh _ h₁.1.2.1 h₁.1.2.2.1 le_rfl,hh _ (.inl rfl) ?_ ?_⟩
  · change |(P.start:ℝ)-Q.start| ≤ w
    rw [Diameter.splice_start hc h₁.1,Diameter.splice_start hd h₂.1]
    exact hh _ h₁.1.1 le_rfl h₁.1.2.2.1
  · rw [h₁.2.1]
    exact Prod.Lex.toLex_le_toLex.mpr (.inl (lt_add_of_pos_right _ (half_pos ht)))
  · rw [h₁.2.2]
    exact Prod.Lex.toLex_le_toLex.mpr (.inl (add_lt_add_right (half_lt_self ht) _))

end TetrominoDeposition.Shells.Interior
