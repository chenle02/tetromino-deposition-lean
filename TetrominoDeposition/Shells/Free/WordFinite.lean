/-
Le Chen. Bound all possible trimmed faces using padded histories from one finite bin.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.WordTrim

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales)
open Interior (certTimes)

open Interior (certTimes_finite)
open Transfers (decision_bounds)

variable {S : Scales} {a s : ℝ} {z i j : ℤ} {X : AxisZ} {p q : History}

private lemma word_times (hp : Between S a s z i j X p)
    (hq : q.Across X none (before a) (after (a+s))) (he : q.site = p.site) :
    certTimes p ⊆ certTimes q := by
  rintro _ ⟨d,hd,rfl⟩
  obtain ⟨_,e,hl⟩ := Selected.action_before hp.1 d hd
  obtain ⟨h₁,h₂⟩ := decision_bounds hp.1 (Interior.certTimes_mem hd)
  rw [← he] at hl
  obtain ⟨f,hf,ht,_⟩ := hq.1.2.2.2.2.2 _ _ _
    (hq.2.1.trans_le (hp.2.1.trans h₁)) ((h₂.trans hp.2.2.1).trans_eq hq.2.2.symm)
    (Diameter.splice_required.mpr ⟨_,e,hl,rfl,rfl,rfl⟩)
  exact ⟨f,hf,by rw [ht]; rfl⟩

lemma word_finite (hx : RegularAxis X) (hf : FiniteSearch X) (hs : 0 < s) :
    {p | Between S a s z i j X p ∧ WordEnds a p}.Finite := by
  let P (c d : Layer) := {p : History | p.Across X none c d ∧ p.start ∈ bin S s z i}
  have hP (c d : Layer) : (P c d).Finite := by
    have hi : (bin S s z i).Finite := Set.finite_Ico _ _
    refine (hi.biUnion fun x _ => hf none c d x).subset ?_
    exact fun p hp => mem_iUnion₂.mpr ⟨_,hp.2,hp.1,rfl⟩
  let T := ⋃ p ∈ P (before a) (after (a+s)), certTimes p
  have hT : T.Finite := (hP _ _).biUnion fun p _ => certTimes_finite p
  have ht {p : History} (hp : Between S a s z i j X p) : certTimes p ⊆ T := by
    obtain ⟨q,hq,hs',_,_,he⟩ :=
      word_pad hx hp.1 hp.2.1 hp.2.2.1 (lt_add_of_pos_right _ hs)
    exact fun t h => mem_iUnion₂.mpr ⟨q,⟨hq,hs'.symm ▸ hp.2.2.2.1⟩,word_times hp hq he h⟩
  refine ((hP (before a) (before a)).union (hT.biUnion fun l _ =>
    hT.biUnion fun u _ => hP (before l) (after u))).subset ?_
  rintro p ⟨hp,he|⟨l,u,hl,hu,he⟩⟩
  · exact .inl ⟨⟨hp.1,he⟩,hp.2.2.2.1⟩
  · exact .inr (mem_iUnion₂.mpr ⟨l,ht hp hl,
      mem_iUnion₂.mpr ⟨u,ht hp hu,⟨hp.1,he⟩,hp.2.2.2.1⟩⟩)

end TetrominoDeposition.Shells.Free
