/- Le Chen. The path, arrival and continuation formulas in ordinary windows. -/
module

public import TetrominoDeposition.Sh.Anchor.Lists
public import TetrominoDeposition.Shells.PassageAgreement.Triples
public import TetrominoDeposition.Sh.PathProof

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Anchor
open Graphical Shells CuttingPlanarity

variable {n m : Counts} {a b c : Layer} {p q : History}

variable {s t : Time} {i x : ℤ} {cs : List ℤ} {v : ℝ}

lemma reward_word (p : History) : reward 1 p.word = pay p := by
  simp [reward,History.word,pay]

lemma moves_iff (hn : good n) (hst : s ≤ t) :
    moves 1 n full s i (Ioc s t) cs x v ↔
      ∃ p, path n (pre t) (pre s) p ∧ p.start = i ∧ p.finish = x ∧
        p.word = cs ∧ pay p = v := by
  have h := PassageAgreement.triples hn.1 full (Cell.storeField (Cell.fieldOf 0 full)) hst i
  constructor
  · rintro ⟨⟨q,hq⟩,rfl⟩
    change (cs,x,q) ∈ routes n (Cell.marks full) s t i at hq
    rw [← h] at hq
    obtain ⟨p,hp,hi,he⟩ := hq
    obtain ⟨hw,hx,_⟩ := (show cs = p.word ∧ x = p.finish ∧ q = p.reward by simpa using he)
    exact ⟨p,hp,hi,hx.symm,hw.symm,by rw [hw,reward_word]⟩
  · rintro ⟨p,hp,hi,rfl,rfl,rfl⟩
    refine ⟨⟨p.reward,?_⟩,(reward_word p).symm⟩
    change (p.word,p.finish,p.reward) ∈ routes n (Cell.marks full) s t i
    rw [← h]
    exact ⟨p,hp,hi,rfl⟩

lemma arrival_eq (hn : good n) (hst : s ≤ t) (x : ℤ) (A : Sources) :
    arrival n A (pre t) (pre s) x =
      Finset.univ.sup (fun j : Fin A.size =>
        (↑(A.offer j) : WithBot ℝ) + best 1 n full s t x (A.site j)) := by
  have ha := arrival_best hn A (pre t) (pre s) x
  apply le_antisymm
  · rcases ha with ⟨_,he⟩|⟨v,hm,he⟩
    · rw [he]; exact bot_le
    obtain ⟨p,hp,⟨j,hi,hv⟩,hx⟩ := hm.1
    rw [he,hv,WithBot.coe_add]
    exact (add_le_add le_rfl (le_best hn hst
      ⟨_,(moves_iff hn hst).mpr ⟨p,hp,hi,hx,rfl,rfl⟩⟩)).trans
        (Finset.le_sup (f := fun j : Fin A.size =>
          (↑(A.offer j) : WithBot ℝ) + best 1 n full s t x (A.site j)) (Finset.mem_univ j))
  · apply Finset.sup_le
    intro j _
    by_cases he : best 1 n full s t x (A.site j) = ⊥
    · simp [he]
    obtain ⟨v,hv,cs,hm⟩ := optimal hn hst he
    obtain ⟨p,hp,hi,hx,_,he'⟩ := (moves_iff hn hst).mp hm
    rw [hv,← WithBot.coe_add,← he']
    exact arrival_le ha ⟨p,hp,⟨j,hi,rfl⟩,hx⟩

lemma continuation_eq (hn : good n) (hst : s ≤ t) (i : ℤ) :
    continuation n (pre t) (pre s) i = ↑(Sh.score 1 n full i ⟨(s,t), hst⟩ .output 0) := by
  have he := (scoreMaxima 1 ⟨zero_le_one,le_rfl⟩ n hn full i ⟨(s,t),hst⟩ 0).1
  simp only [zero_mul,sub_zero] at he
  rw [← he]
  have hm := run_max (ρ := 1) (b := full) (s := s) (t := t) (y := i) hn (fun _ => 0)
  apply top_max
  constructor
  · obtain ⟨x,v,cs,h,hv⟩ := hm.1
    obtain ⟨p,hp,hi,_,_,he'⟩ := (moves_iff hn hst).mp h
    exact ⟨p,hp,hi,by rw [hv,zero_add,he']⟩
  · rintro _ ⟨p,hp,hi,rfl⟩
    exact hm.2 ⟨_,_,_,(moves_iff hn hst).mpr ⟨p,hp,hi,rfl,rfl,rfl⟩,(zero_add _).symm⟩

theorem pathAgreement : PathAgreement := by
  intro n hn
  exact ⟨instant hn.1,fun _ _ hst i x =>
    ⟨fun _ _ => moves_iff hn hst,arrival_eq hn hst x,continuation_eq hn hst i⟩⟩

end TetrominoDeposition.Sh.Anchor
