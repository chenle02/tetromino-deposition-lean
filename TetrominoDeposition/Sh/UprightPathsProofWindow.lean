/-
Le Chen. I10a. Ordinary endpoint conventions, tilted scores and the two deterministic
searches, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPathsProofPay

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.PathProof

open Graphical Shells CuttingPlanarity
open Anchor (pre post axis Span)

variable {n m : Counts} {a b c : Layer} {p q : History} {s t : Time}

lemma instant_value (hn : regular n) (hp : path n (pre t) (post t) p) :
    if ring n p.start t then (p.finish, pay p) ∈ exits p.start
    else p.finish = p.start ∧ pay p = 0 := by
  have hi := Anchor.instant_only hn hp
  rw [word_pay hn (Anchor.span_instant _) hp]
  have hf := finish_delta hp.1
  split
  next hr =>
    rw [ite_eq_left hr] at hi
    refine ⟨hi.1, ?_⟩
    have hl : p.steps.length = 1 := by exact_mod_cast (show (p.steps.length : ℝ) = 1 from hi.2)
    obtain ⟨d,hd⟩ := List.length_eq_one_iff.mp hl
    change reward (3/4) p.word = if p.finish = p.start then 1 else 3/4
    by_cases h : d.move = 0 <;> norm_num [hf, hd, History.word, CuttingPlanarity.delta, reward, h]
  next hr =>
    rw [ite_eq_right hr] at hi
    have hl : p.steps.length = 0 := by exact_mod_cast (show (p.steps.length : ℝ) = 0 from hi.2)
    exact ⟨hi.1, by simp [History.word, List.eq_nil_of_length_eq_zero hl, reward]⟩

lemma instant (hn : regular n) (t : Time) (x : ℤ) :
    outcomes (axis n) none (pre t) (post t) x = if ring n x t then exits x else {(x, 0)} := by
  ext ⟨y,r⟩
  constructor
  · rintro ⟨p,hp,rfl,he⟩
    rw [he]
    have h := instant_value hn hp
    split at h
    next hr => rw [ite_eq_left hr]; exact h
    next hr => rw [ite_eq_right hr]; exact Prod.ext h.1 h.2
  · split
    next hr =>
      rintro ⟨hy,hv⟩
      change |y - x| ≤ 1 at hy
      change r = if y = x then 1 else 3/4 at hv
      have hp := Anchor.step_path hn hr _ hy
      refine ⟨_,hp,rfl,?_⟩
      rw [finish_delta hp.1, word_pay hn (Anchor.span_instant _) hp]
      by_cases he : y = x <;>
        norm_num [CuttingPlanarity.delta, History.word, hv, reward, sub_eq_zero, he]
    next hr =>
      intro he
      exact ⟨_,Anchor.empty_path hn hr,rfl,he.trans (by
        simp [pay,Bar.historyReward,History.finish,History.site,History.word,Cell.tracedSites])⟩

lemma moves_iff (hn : good n) (hst : s ≤ t) {x y : ℤ} {cs : List ℤ} {r : ℝ} :
    moves (3/4) n full s x (Ioc s t) cs y r ↔
      ∃ p, path n (pre t) (pre s) p ∧ p.start = x ∧ p.finish = y ∧
        p.word = cs ∧ pay p = r := by
  constructor
  · rintro ⟨hr,rfl⟩
    obtain ⟨p,hp,hs,hf,hw,_⟩ :=
      (Anchor.moves_iff hn hst).mp (show moves 1 n full s x (Ioc s t) cs y (reward 1 cs) from ⟨hr,rfl⟩)
    exact ⟨p,hp,hs,hf,hw, by rw [word_pay hn.1 (Anchor.span_pre hst) hp,hw]⟩
  · rintro ⟨p,hp,hs,hf,rfl,rfl⟩
    exact ⟨((Anchor.moves_iff hn hst).mpr ⟨p,hp,hs,hf,rfl,rfl⟩).1,
      word_pay hn.1 (Anchor.span_pre hst) hp⟩

theorem agreement : Agreement := by
  intro n hn
  refine ⟨instant hn.1, ?_⟩
  intro s t hst x
  refine ⟨fun _ _ _ => moves_iff hn hst, ?_, ?_⟩
  · intro y
    change Anchor.top _ = Anchor.top (valuesAt (3/4) n full s t y x)
    apply congrArg Anchor.top
    ext r
    constructor
    · rintro ⟨p,hp,hs,hf,he⟩
      exact ⟨_,(moves_iff hn hst).mpr ⟨p,hp,hs,hf,rfl,he⟩⟩
    · rintro ⟨_,h⟩
      obtain ⟨p,hp,hs,hf,_,he⟩ := (moves_iff hn hst).mp h
      exact ⟨p,hp,hs,hf,he⟩
  · intro h
    rw [← (scoreMaxima (3/4) (by constructor <;> norm_num) n hn full x ⟨(s,t),hst⟩ h).1]
    have hm := run_max (ρ := 3/4) (b := full) (s := s) (t := t) (y := x) hn (fun j => h * j)
    constructor
    · obtain ⟨y,v,_,hy,hv⟩ := hm.1
      obtain ⟨p,hp,hs,hf,_,hr⟩ := (moves_iff hn hst).mp hy
      refine ⟨p,hp,hs,?_⟩
      dsimp only
      rw [tilted,hs,hf,hr,hv]
      ring
    · rintro _ ⟨p,hp,hs,rfl⟩
      have hle := hm.2 (show (h * p.finish + pay p) ∈ _ from
        ⟨_,_,_,(moves_iff hn hst).mpr ⟨p,hp,hs,rfl,rfl,rfl⟩,rfl⟩)
      dsimp only
      rw [tilted,hs,mul_sub]
      linarith

lemma seen (hn : good n) (hst : s ≤ t) (hp : path n (pre t) (pre s) p)
    (side : Cell.EndFixed) :
    Cell.seek side n {0} {-1,0,1} s t (side.pin p.finish p.start) p.steps.length := by
  obtain ⟨⟨q,hq⟩,_⟩ := (moves_iff hn hst).mpr ⟨p,hp,rfl,rfl,rfl,rfl⟩
  have hs := (((Cell.twoSearches.{0}).1 _ _ _ _ _ _ _ _ hq).2.2 side).2 full rfl
  simpa only [History.word,List.length_map] using hs.1

theorem search.{u} : Search.{u} := by
  refine ⟨fun _ hn _ _ hst _ hp => seen hn hst hp, ?_⟩
  intro Ω _ P _ N h
  obtain ⟨law,evt⟩ := (Cell.twoSearches.{u}).2 Ω P N h
  constructor
  · exact evt.mono fun _ hω => ⟨hω.1,hω.2.1⟩
  · intro side s t hst x
    have hc : ({-1,0,1} : Finset ℤ).card = 3 := by decide
    simpa only [Finset.card_singleton, hc, Nat.cast_one, Nat.cast_ofNat, one_mul] using
      law side {0} {-1,0,1} s t hst x

end TetrominoDeposition.Sh.Upright.PathProof
