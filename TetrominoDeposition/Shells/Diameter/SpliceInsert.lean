/-
Le Chen. Ordinary paths persist under an extra launch by taking a stay. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.SpliceJoin
public import TetrominoDeposition.Shells.Diameter.SpliceStay

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

variable {X Y : AxisZ} {p : History} {a b : Layer} {t : ℝ} {z : Cell.Tag}

lemma splice_insert (h : Cutting X) (h' : Cutting Y) (hquiet : ∀ u, ¬ Launch X t u)
    (hnew : ∀ s u, Launch Y s u ↔ Launch X s u ∨ (s = t ∧ u = z))
    (hp : p.Across X none a b) :
    ∃ q : History, q.Across Y none a b ∧ q.start = p.start ∧ q.finish = p.finish ∧
      p.reward ≤ q.reward := by
  by_cases hh : a ≤ before t ∧ after t ≤ b ∧ p.site (before t) = z.1
  · obtain ⟨ha,hb,he⟩ := hh
    have hl : IsLayer none (before t) := .inl rfl
    have hr : IsLayer none (after t) := .inr (.inl rfl)
    have ht := splice_before_lt_after t
    have hw : p.Within (before t) (after t) :=
      ⟨hp.2.1.trans_le ha,ht.le,hb.trans_eq hp.2.2.symm⟩
    obtain ⟨h₁,hu,hv,h₂,hu',hv'⟩ := splice_outer h hp hl hr hw
    obtain ⟨hm,hs,hf⟩ := splice_restrict h hp.1 hl hr hw
    obtain ⟨he',hq⟩ := splice_quiet hquiet hm
    have hy := splice_unaffected hnew h₁ (fun _ hbad => (ht.not_ge hbad).elim)
    have hy' := splice_unaffected hnew h₂ (fun hbad _ => (ht.not_ge hbad).elim)
    have hon : ∀ u, Launch Y t u ↔ u = z := by
      intro u
      simp only [hnew,hquiet u,false_or,eq_self,true_and]
    obtain ⟨hs',hf',hk⟩ := splice_stay hon
    have hfinish := hf.symm.trans (he'.trans (hs.trans he))
    obtain ⟨q,hq',hi,hj,hreward⟩ := splice_join h' hy hs' hy'
      (hv.trans he) (hf'.trans (hfinish.symm.trans hu'.symm))
    refine ⟨q,hq',hi.trans hu,hj.trans hv',?_⟩
    rw [hreward,hk,splice_reward h hp.1 hl hr hw,hq]
    omega
  · have hu := splice_unaffected hnew hp (fun ha hb he => hh ⟨ha,hb,he⟩)
    exact ⟨p,hu,rfl,rfl,le_rfl⟩

end TetrominoDeposition.Shells.Diameter
