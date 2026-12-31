/-
Le Chen. Switching at a meeting keeps the two specified pieces. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Ordinary

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.CuttingPlanarity

variable {X : Cell.AxisZ} {a b c : Layer} {p q : History}

lemma meet_join (cut : Cutting X) (hp : p.Across X none a b) (hq : q.Across X none a b)
    (hm : p.MeetsAt q none c) :
    let w := (p.restrict a c).join (q.restrict c b)
    w.Across X none a b ∧ w.start = p.start ∧ w.finish = q.finish ∧
      (∀ d ∈ Icc a c, w.site d = p.site d) ∧ ∀ d ∈ Icc c b, w.site d = q.site d := by
  let w := (p.restrict a c).join (q.restrict c b)
  have ha : IsLayer none a := hp.2.1 ▸ hp.1.1
  have hb : IsLayer none b := hq.2.2 ▸ hq.1.2.1
  have hac : a ≤ c := hp.2.1.symm.trans_le hm.1.2.1
  have hcb : c ≤ b := hm.2.1.2.2.trans_eq hq.2.2
  obtain ⟨hl,el⟩ := cut.1 p none hp.1 a c ha hm.1.1 ⟨hp.2.1.le,hac,hm.1.2.2⟩
  obtain ⟨hr,er⟩ := cut.1 q none hq.1 c b hm.1.1 hb ⟨hm.2.1.2.1,hcb,hq.2.2.symm.le⟩
  have he : (p.restrict a c).finish = (q.restrict c b).start :=
    (el c ⟨hac,le_rfl⟩).trans hm.2.2
  obtain ⟨hw,_,wl,wr⟩ := cut.2.2 _ _ none hl.1 hr.1 rfl he
  change w.restrict a c = p.restrict a c at wl
  change w.restrict c b = q.restrict c b at wr
  have ls := (cut.1 w none hw.1 a c ha hm.1.1 ⟨le_rfl,hac,hcb⟩).2
  have rs := (cut.1 w none hw.1 c b hm.1.1 hb ⟨hac,hcb,le_rfl⟩).2
  rw [wl] at ls
  rw [wr] at rs
  have l : ∀ d ∈ Icc a c, w.site d = p.site d :=
    fun d hd => (ls d hd).symm.trans (el d hd)
  have r : ∀ d ∈ Icc c b, w.site d = q.site d :=
    fun d hd => (rs d hd).symm.trans (er d hd)
  have hj := cut.2.1 p none hp.1 c hm.1
  rw [hp.2.1,hp.2.2] at hj
  have hs := congrArg History.start hj
  refine ⟨hw,hs,?_,l,r⟩
  exact (r b ⟨hcb,le_rfl⟩).trans (congrArg q.site hq.2.2.symm)

lemma switched_reward (p q : History) (a b c : Layer) :
    ((p.restrict a c).join (q.restrict c b)).reward =
      (p.restrict a c).reward + (q.restrict c b).reward := by
  simp [History.reward,History.join]

lemma reward_parts (cut : Cutting X) (hp : p.Across X none a b) (hc : p.On none c) :
    p.reward = (p.restrict a c).reward + (p.restrict c b).reward := by
  have hj := cut.2.1 p none hp.1 c hc
  rw [hp.2.1,hp.2.2] at hj
  exact (congrArg History.reward hj).symm.trans (switched_reward p p a b c)

end TetrominoDeposition.Shells.CuttingPlanarity
