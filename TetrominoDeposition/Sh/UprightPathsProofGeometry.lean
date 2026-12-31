/-
Le Chen. I10a. A fixed finish on arbitrary ordinary faces and exchange of tails, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.UprightPathsProofWindow

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.PathProof

open Graphical Shells CuttingPlanarity
open Anchor (pre post axis Span)

variable {n m : Counts} {a b c : Layer} {p q : History} {s t : Time}

/-- Pad with stays at each end. There is no launch at time zero, so
the face post 0 can be trimmed to pre 0 without changing either site. -/
lemma extend_window (hn : regular n) (hab : Span a b) (hp : path n a b p)
    (ht : pre t ≤ a) :
    ∃ q, path n (pre t) (pre 0) q ∧ q.start = p.start ∧ q.finish = p.finish := by
  obtain ⟨l,⟨hl,hls,hlf⟩,_⟩ :=
    Variables.stay (Anchor.axis_regular hn) (pre_layer _ _) hab.1 ht p.start 0
  obtain ⟨r,⟨hr,hrs,hrf⟩,_⟩ :=
    Variables.stay (Anchor.axis_regular hn) hab.2.1 (post_layer _ _) hab.2.2.2 p.finish 0
  obtain ⟨hu,huf,_⟩ := Anchor.glue hl hp hlf
  obtain ⟨hw,hwf,_⟩ := Anchor.glue hu hr (huf.trans hrs.symm)
  have hz := Anchor.span_pre (s := 0) (t := t) bot_le
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ :=
    Anchor.cut_path hw hz.2.1 ⟨hz.2.2.1, Anchor.pre_le_post 0⟩
  have hi := Anchor.instant_only hn h₂
  rw [ite_eq_right (by exact fun h => (lt_irrefl _ h.1))] at hi
  exact ⟨_,h₁,h₄.trans hls,h₃.trans (hi.1.symm.trans (h₅.trans (hwf.trans hrf)))⟩

lemma finish_finite (hn : good n) (hab : Span a b) (he : Cell.exactDepth n) (y : ℤ) :
    {p | path n a b p ∧ p.finish = y}.Finite := by
  let T := (-time a).toNNReal
  have ht : pre T ≤ a := by
    have h : time a ≤ 0 := (Variables.time_mono (hab.2.2.1.trans hab.2.2.2)).trans
      (show time (post 0) ≤ 0 by simp [post,time,after])
    unfold pre T
    rw [Real.coe_toNNReal _ (neg_nonneg.mpr h),neg_neg]
    exact Variables.before_le _
  let D := Cell.extent (Cell.seek .input n {0} {-1,0,1} 0 T y)
  refine ((Set.finite_Icc (y - D) (y + D)).biUnion (fun i _ => Anchor.paths_finite hn a b i)).subset ?_
  rintro p ⟨hp,rfl⟩
  obtain ⟨q,hq,hs,hf⟩ := extend_window hn.1 hab hp ht
  have hd := seen hn bot_le hq .input
  rw [Cell.EndFixed.pin,hf] at hd
  have hqD : q.steps.length ≤ D := (he .input {0} {-1,0,1} 0 T bot_le p.finish _).mp hd
  have hle := delta_le hq.1
  rw [hs,hf,abs_le] at hle
  exact mem_biUnion (show p.start ∈ Icc (p.finish - D) (p.finish + D) from
    ⟨by omega, by omega⟩) ⟨hp,rfl⟩

lemma exchange (hn : good n) (hab : Span a b)
    (hp : path n a b p) (hq : path n a b q) (hm : p.MeetsAt q none c) :
    let r := (p.restrict a c).join (q.restrict c b)
    let s := (q.restrict a c).join (p.restrict c b)
    path n a b r ∧ path n a b s ∧ pay r + pay s = pay p + pay q := by
  obtain ⟨hr,hs,_⟩ := ((Anchor.geometry n hn).2 a b hab).2 p q hp hq |>.2 c hm
  refine ⟨hr,hs,?_⟩
  rw [pay_join,pay_join,pay_split hp hm.1,pay_split hq hm.2.1]
  ac_rfl

theorem geometry : Geometry := by
  refine ⟨Anchor.ringUse,fun n hn => ⟨cutting _,?_⟩⟩
  intro a b hab
  refine ⟨Anchor.paths_finite hn a b, finish_finite hn hab, ?_⟩
  intro p hp
  have bound := reward_bounds (ρ := 3/4) (by constructor <;> norm_num) p.word
  rw [← word_pay hn.1 hab hp,History.word,List.length_map] at bound
  exact ⟨decisions_eq hp.1, bound.1, bound.2, delta_le hp.1, fun _ hq =>
    ⟨crossing (Anchor.axis_regular hn.1) hp hq, fun _ hm => exchange hn hab hp hq hm⟩⟩

end TetrominoDeposition.Sh.Upright.PathProof
