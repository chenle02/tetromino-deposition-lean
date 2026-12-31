/-
Le Chen. Replay the chosen moves and fill unused launches without spatial changes. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertRetime
public import TetrominoDeposition.Shells.Interior.CertFill

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

structure Placed (p : History) (Y : AxisZ) (a b : ℝ) (f : ℝ → ℝ) : Prop where
  inside : ∀ t ∈ certTimes p, f t ∈ Icc a b
  launch : ∀ d ∈ p.steps, ∀ z, d.tag = some z → Launch Y (f (time d.post)) z

variable {a b v d : ℝ} {p : History} {X Y : AxisZ} {f : ℝ → ℝ}

lemma Loose.replay_first (hp : Loose X a b p) (hf : Placed p Y a b f) :
    (replay f p).site (before a) = p.site (before a) := by
  apply replay_site
  intro e he
  obtain ⟨_,ht,hu,_⟩ := hp.action e he
  refine iff_of_false ?_ ?_
  · exact fun h => (hf.inside _ (certTimes_mem he)).1.not_gt (cert_after_le_before.mp h)
  · intro h
    exact hu.1.not_gt (cert_after_le_before.mp (ht.symm.trans_le h))

lemma Loose.replay_loose (hp : Loose X a b p) (hf : Placed p Y a b f)
    (ho : StrictMonoOn f (certTimes p)) : Loose Y a b (replay f p) := by
  refine ⟨hp.first,hp.last,List.pairwise_map.mpr (hp.order.imp_of_mem ?_),?_⟩
  · intro u w hu hw hlu
    have hu' := (hp.action u hu).2.1
    have hw' := (hp.action w hw).2.1
    have hs := cert_after_lt_after.mp ((hu'.symm.trans_lt hlu).trans_eq hw')
    exact cert_after_lt_after.mpr (ho (certTimes_mem hu) (certTimes_mem hw) hs)
  · intro u hu
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
    obtain ⟨ha,_,_,z,hz,hi,_⟩ := hp.action e he
    refine ⟨ha,rfl,hf.inside _ (certTimes_mem he),z,hz,?_,hf.launch _ he _ hz⟩
    exact hi.trans (replay_before hp (fun _ h => ho.lt_iff_lt h (certTimes_mem he))).symm

lemma replay_crossing (hp : Crossing v a b d X p)
    (hy : RegularAxis Y) (hab : a < b) (hf : Placed p Y a b f)
    (ho : StrictMonoOn f (certTimes p)) :
    ∃ u, Crossing v a b d Y u ∧ u.start = p.start ∧ u.site = (replay f p).site := by
  obtain ⟨u,hu,hs,he,hr⟩ := ((loose_of_across hp.1).replay_loose hf ho).fill hy hab
  refine ⟨u,⟨hu,le_trans ?_ hp.2⟩,hs,he⟩
  rw [replay_reward] at hr
  rw [History.cost,History.cost,History.duration,History.duration,hu.2.1,hu.2.2,hp.1.2.1,hp.1.2.2]
  exact sub_le_sub_left (Int.cast_le.mpr hr) _

end TetrominoDeposition.Shells.Interior
