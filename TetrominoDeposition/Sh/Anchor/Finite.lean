/- Le Chen. Finite search from one output and joining at a common layer. -/
module

public import TetrominoDeposition.Sh.Anchor.Insert
public import TetrominoDeposition.Shells.LineInput.Series

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Anchor
open Graphical Shells CuttingPlanarity

variable {n m : Counts} {a b c : Layer} {p q : History}

private lemma zero_exact : Cell.exactDepth (0 : Counts) := by
  apply Cell.exactDepth_of_finite
  intro side J C s t _ z
  refine ⟨0,?_⟩
  cases side <;> rintro ⟨_,_,_,_,hr,_⟩ <;> exact Nat.not_lt_zero _ hr.2

private lemma to_chain {x : ℤ} {w : Set Time} {k : ℕ}
    (h : series n 0 {0} LineInput.moves k x w) : chain n 0 k x w := by
  induction k generalizing x w with
  | zero => trivial
  | succ k ih =>
    obtain ⟨t,ht,j,hj,hr,i,hi,hs⟩ := h
    simp only [LineInput.moves,Finset.mem_insert,Finset.mem_singleton] at hi hj
    exact ⟨t,ht,j,by rw [Finset.mem_Icc]; omega,hr,i,by rw [Finset.mem_Icc]; omega,ih hs⟩

lemma paths_finite (hn : good n) (a b : Layer) (i : ℤ) :
    {p | path n a b p ∧ p.start = i}.Finite := by
  obtain ⟨k,hk⟩ := hn.2 0 (-time a).toNNReal bot_le i
  exact LineInput.histories_finite (LineInput.finite_series zero_regular hn.1 zero_exact k
    (LineInput.initial_cover a) (fun hs => hk (to_chain hs)))

/-- Staying at one site requires the complete list of its rings. -/
lemma path_exists (hn : good n) (hab : Span a b) (i : ℤ) :
    ∃ p, path n a b p ∧ p.start = i := by
  let J := (LineInput.finite_times (axis_regular hn.1) a b i).toFinset
  let f := fun t => Decision.mk (after t) (some (i,true)) 0
  let p := History.mk a b i (J.sort.map f)
  have ho : Ordered p.steps := by
    apply List.pairwise_map.mpr
    have hs : J.sort.Pairwise (· < ·) := J.sortedLT_sort.pairwise
    exact hs.imp (fun {_ _} h => Prod.Lex.toLex_lt_toLex.mpr (.inl h))
  have hs (c : Layer) : p.site c = i := by
    rw [site_delta ho]
    have hd : ∀ d ∈ past p.steps c, d.move = 0 := by
      intro d hd
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
      rfl
    have hz : CuttingPlanarity.delta (past p.steps c) = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨d,hd',rfl⟩ := List.mem_map.mp hx
      exact hd d hd'
    rw [hz,add_zero]
  have hm (t : ℝ) : t ∈ J.sort ↔
      a ≤ before t ∧ after t ≤ b ∧ ∃ e, Launch (axis n) t (i,e) := by simp [J]
  refine ⟨p,⟨⟨hab.1,hab.2.1,hab.2.2.1,ho,?_,?_⟩,rfl,rfl⟩,rfl⟩
  · intro d hd
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
    obtain ⟨ha,hb,e,he⟩ := (hm r).mp hr
    have hreq : Required (axis n) none i (before r) (after r) (some (i,e)) :=
      .inl ⟨_,_,he,rfl,rfl,rfl⟩
    obtain ⟨t,ht,hb',hc',hz⟩ := (required hn.1 (hb.trans hab.2.2.2)).mp hreq
    refine ⟨?_,hb,before r,ha,?_⟩
    · change (0 : ℤ) ∈ readers (Cell.cell true)
      simp [(Cell.cell_data true).2.1]
    · rw [hs]
      exact (required hn.1 (hb.trans hab.2.2.2)).mpr ⟨t,ht,hb',hc',rfl⟩
  · intro x y z hx hy hr
    rw [hs] at hr
    obtain ⟨t,ht,rfl,rfl,rfl⟩ := (required hn.1 (hy.trans hab.2.2.2)).mp hr
    have hm' := (hm (-(t : ℝ))).mpr ⟨hx,hy,true,(launch_pre hn.1 _ _ _).mpr ⟨ht,rfl⟩⟩
    exact ⟨f _,List.mem_map.mpr ⟨_,hm',rfl⟩,rfl,rfl⟩

theorem geometry : Geometry := by
  intro n hn
  refine ⟨cutting _,fun a b _ => ⟨paths_finite hn a b,?_⟩⟩
  intro p q hp hq
  refine ⟨crossing (axis_regular hn.1) hp hq,?_⟩
  intro c hm
  refine ⟨(meet_join (cutting _) hp hq hm).1,
    (meet_join (cutting _) hq hp (meet_symm hm)).1,?_⟩
  rw [pay_join,pay_join,pay_split hp hm.1,pay_split hq hm.2.1]
  ac_rfl

end TetrominoDeposition.Sh.Anchor
