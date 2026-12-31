/-
Le Chen. Replay between the new first and last launches, preserving the spatial window.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Transfers.LiftFill
public import TetrominoDeposition.Shells.Interior.CertReplay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Transfers

open Cell (AxisZ)
open Interior

variable {a b l u : ℝ} {p : History} {X Y : AxisZ} {f : ℝ → ℝ}

lemma lift_replay (hp : Loose X l u p) (hl : l ∈ certTimes p) (hu : u ∈ certTimes p)
    (hy : RegularAxis Y) (hf : Placed p Y a b f) (ho : StrictMonoOn f (certTimes p)) :
    ∃ q : History, q.Across Y none (before (f l)) (after (f u)) ∧
      q.site = (replay f p).site ∧ p.reward ≤ q.reward := by
  let w : History := {replay f p with first := before (f l), last := after (f u)}
  have hw : Loose Y (f l) (f u) w := by
    refine ⟨rfl,rfl,List.pairwise_map.mpr (hp.order.imp_of_mem ?_),?_⟩
    · intro d e hd he hde
      have hd' := (hp.action d hd).2.1
      have he' := (hp.action e he).2.1
      have hs := cert_after_lt_after.mp ((hd'.symm.trans_lt hde).trans_eq he')
      exact cert_after_lt_after.mpr (ho (certTimes_mem hd) (certTimes_mem he) hs)
    · intro d hd
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
      obtain ⟨ha,_,ht,z,hz,hi,_⟩ := hp.action e he
      have hm := certTimes_mem he
      refine ⟨ha,rfl,⟨ho.monotoneOn hl hm ht.1,ho.monotoneOn hm hu ht.2⟩,z,hz,?_,
        hf.launch _ he _ hz⟩
      exact hi.trans (replay_before hp (fun _ h => ho.lt_iff_lt h hm)).symm
  have hw' : f l ∈ certTimes w := by
    obtain ⟨d,hd,he⟩ := hl
    exact ⟨retime f d,List.mem_map.mpr ⟨d,hd,rfl⟩,congrArg f he⟩
  obtain ⟨q,hq,he,hr⟩ := lift_fill hw hy hw'
  change (replay f p).reward ≤ q.reward at hr
  rw [replay_reward] at hr
  exact ⟨q,hq,he,hr⟩

lemma lift_confined {q : History} {J : Set ℤ} (hp : p.Across X none (before l) (after u))
    (hl : l ∈ certTimes p) (hc : p.Confined none J) (ho : StrictMonoOn f (certTimes p))
    (hq : q.Across Y none (before (f l)) (after (f u))) (he : q.site = (replay f p).site) :
    q.Confined none J := by
  have ht : SiteTest (fun x _ => x ∈ J) l p p :=
    (siteTest_iff hp hp _).mpr fun c h _ => hc c h
  have hs := loose_of_across hp
  have hd (d : Decision) (hd : d ∈ (replay f p).steps) : (replay f p).site d.post ∈ J := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    change (replay f p).site (after (f (time e.post))) ∈ J
    rw [replay_after hs (fun _ h => ho.le_iff_le h (certTimes_mem he)),← (hs.action e he).2.1]
    exact ht.2.1 e he
  have ht' : SiteTest (fun x _ => x ∈ J) (f l) (replay f p) (replay f p) := by
    refine ⟨?_,hd,hd⟩
    rw [replay_before hs (fun _ h => ho.lt_iff_lt h hl)]
    exact ht.1
  intro c h
  rw [he]
  exact ht'.at_layer ((crossing_on hq).mp h).2.1

end TetrominoDeposition.Shells.Transfers
