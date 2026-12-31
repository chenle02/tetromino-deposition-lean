/-
Le Chen. Pad a free segment by rewarded stays without changing either spatial endpoint.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.Objects
public import TetrominoDeposition.Shells.Interior.CertFill
import Mathlib.Data.List.TakeWhile

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales)
open Interior (certTimes)

variable {p : History} {X : AxisZ} {l u : ℝ}

/-- Past the last decision the site remains equal to the finish. -/
lemma word_finish (hp : p.Valid X none) {c : Layer} (hc : p.last ≤ c) :
    p.site c = p.finish := by
  have he (x : Layer) (hx : p.last ≤ x) :
      p.steps.takeWhile (fun d => decide (d.post ≤ x)) = p.steps :=
    List.takeWhile_eq_self_iff.mpr fun d hd => decide_eq_true ((hp.2.2.2.2.1 d hd).2.1.trans hx)
  rw [History.finish,History.site,History.site,he c hc,he p.last le_rfl]

lemma word_pad (hx : RegularAxis X) (hp : p.Valid X none)
    (hl : before l ≤ p.first) (hu : p.last ≤ after u) (hlt : l < u) :
    ∃ q : History, q.Across X none (before l) (after u) ∧ q.start = p.start ∧
      q.finish = p.finish ∧ p.reward ≤ q.reward ∧ q.site = p.site := by
  let w := {p with first := before l, last := after u}
  have hw : Interior.Loose X l u w := by
    refine ⟨rfl,rfl,hp.2.2.2.1,fun d hd => ?_⟩
    obtain ⟨ha,hb,c,hc,hr⟩ := hp.2.2.2.2.1 d hd
    obtain ⟨t,e,ht,rfl,he,hz⟩ := Diameter.splice_required.mp hr
    rw [he] at hb ⊢
    exact ⟨ha,rfl,⟨Prod.Lex.monotone_fst _ _ (hl.trans hc),
      Prod.Lex.monotone_fst _ _ (hb.trans hu)⟩,_,hz,rfl,ht⟩
  obtain ⟨q,hq,hs,he,hr⟩ := hw.fill hx hlt
  refine ⟨q,hq,hs,?_,hr,he⟩
  change q.site = p.site at he
  rw [History.finish,he,hq.2.2]
  exact word_finish hp hu

end TetrominoDeposition.Shells.Free
