/-
Le Chen. The joined path retains both exterior trajectories. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.InspectChosen
public import TetrominoDeposition.Shells.Diameter.SpliceInsert

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter

variable {X : AxisZ} {p q w : History} {a b c d : Layer}

lemma joined_sites (h : Cutting X) (hp : p.Across X none a b) (hq : q.Across X none b c)
    (hf : p.finish = q.start) :
    (∀ d ∈ Icc a b, (p.join q).site d = p.site d) ∧
    (∀ d ∈ Icc b c, (p.join q).site d = q.site d) := by
  rcases hp with ⟨hp,rfl,rfl⟩
  rcases hq with ⟨hq,he,rfl⟩
  obtain ⟨hw,_,hl,hr⟩ := h.2.2 _ _ _ hp hq he.symm hf
  have hh := (h.1 _ _ hw.1 p.first p.last hp.1 hp.2.1
    ⟨le_rfl,hp.2.2.1,he.symm.trans_le hq.2.2.1⟩).2
  have ht := (h.1 _ _ hw.1 q.first q.last hq.1 hq.2.1
    ⟨hp.2.2.1.trans_eq he.symm,hq.2.2.1,le_rfl⟩).2
  rw [hl] at hh
  rw [hr,he] at ht
  exact ⟨fun d hd => (hh d hd).symm,fun d hd => (ht d hd).symm⟩

lemma layer_dichotomy (t : ℝ) (hc : IsLayer none c) :
    c ≤ before t ∨ after t ≤ c := by
  rcases lt_trichotomy (time c) t with h | h | h
  · exact .inl (Prod.Lex.toLex_le_toLex.mpr (.inl h))
  · rw [← h]
    rcases hc with hc|hc|hc
    · exact .inl hc.le
    · exact .inr hc.ge
    · exact (hc.1 rfl).elim
  · exact .inr (Prod.Lex.toLex_le_toLex.mpr (.inl h))

lemma joined_exterior {t : ℝ} (h : Cutting X)
    (hp : p.Across X none a (before t)) (hw : w.Across X none (before t) (after t))
    (hq : q.Across X none (after t) b) (h₁ : p.finish = w.start) (h₂ : w.finish = q.start) :
    ∃ r : History, r.Across X none a b ∧ r.start = p.start ∧ r.finish = q.finish ∧
      r.reward = p.reward + w.reward + q.reward ∧
      ∀ c ∈ Icc a b, IsLayer none c →
        (c ≤ before t → r.site c = p.site c) ∧ (after t ≤ c → r.site c = q.site c) := by
  obtain ⟨hk,hf⟩ := splice_two h hp hw h₁
  obtain ⟨hr,hg⟩ := splice_two h hk hq (hf.trans h₂)
  obtain ⟨hl,hu⟩ := joined_sites h hk hq (hf.trans h₂)
  refine ⟨_,hr,rfl,hg,by rw [splice_join_reward,splice_join_reward],?_⟩
  intro c hc _
  exact ⟨fun ha => (hl c ⟨hc.1,ha.trans (splice_before_lt_after t).le⟩).trans
    ((joined_sites h hp hw h₁).1 c ⟨hc.1,ha⟩),fun hb => hu c ⟨hb,hc.2⟩⟩

end TetrominoDeposition.Shells.Selected
