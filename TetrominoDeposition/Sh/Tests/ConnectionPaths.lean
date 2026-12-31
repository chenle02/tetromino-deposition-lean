/-
Le Chen. Chapter 20. Outer pieces and confinement. The stay construction strengthens
Sh.Anchor.path_exists (Anchor/Finite).
-/
module

public import TetrominoDeposition.Sh.Tests.LocalWord
public import TetrominoDeposition.Sh.Tests.GainCut
public import TetrominoDeposition.Sh.Anchor.Finite

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Shells Anchor CuttingPlanarity
open scoped Classical

namespace Connection

variable {n : Counts} {a b c : Layer} {p : History} {s t : Time} {x y : ℤ}

/-- Staying at one site requires the complete list of its rings. -/
lemma stay_on (hn : good n) (hab : Span a b) (i : ℤ) :
    ∃ p, path n a b p ∧ p.start = i ∧ ∀ c, p.site c = i := by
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
  refine ⟨p,⟨⟨hab.1,hab.2.1,hab.2.2.1,ho,?_,?_⟩,rfl,rfl⟩,rfl,hs⟩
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

lemma pay_nn (p : History) : 0 ≤ pay p := Nat.cast_nonneg _

lemma pad {J : Set ℤ} (hn : good n) (hab : Span a b) (hp : path n a b p)
    (hv : p.Confined none J) {A B : Layer} (h : Span A B)
    (hl : A ≤ a) (hr : b ≤ B) :
    ∃ q, path n A B q ∧ q.start = p.start ∧ q.finish = p.finish ∧
      q.Confined none J ∧ pay p ≤ pay q := by
  obtain ⟨l,h₁,hs,hl'⟩ := stay_on hn
    (show Span A a from ⟨h.1,hab.1,hl,hab.2.2.1.trans hab.2.2.2⟩) p.start
  obtain ⟨r,h₂,ht,hr'⟩ := stay_on hn
    (show Span b B from ⟨hab.2.1,h.2.1,hr,h.2.2.2⟩) p.finish
  have v₁ : l.Confined none J := by
    intro d _
    rw [hl' d,← site_initial hp.1]
    exact hv _ ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩
  have v₂ : r.Confined none J := by
    intro d _
    rw [hr' d]
    exact hv _ ⟨hp.1.2.1,hp.1.2.2.1,le_rfl⟩
  obtain ⟨hp',he,hu⟩ := concatenate h₁ hp (hl' _)
  obtain ⟨hq,hf,hv'⟩ := concatenate hp' h₂ (he.trans ht.symm)
  refine ⟨_,hq,hs,hf.trans (hr' _),confined_join hp' h₂ (he.trans ht.symm)
    (confined_join h₁ hp (hl' _) v₁ hv) v₂,?_⟩
  rw [hv',hu]
  linarith only [pay_nn l,pay_nn r]

lemma motion (hn : regular n) (hab : Span a b) (hp : path n a b p) (c : Layer) :
    |(p.site c : ℝ) - p.start| ≤ pay p := by
  have bound (l : List Decision) (sub : ∀ d ∈ l, d ∈ p.steps) :
      |CuttingPlanarity.delta l| ≤ (l.length : ℤ) := by
    induction l with
    | nil => simp [CuttingPlanarity.delta]
    | cons d l ih =>
      have hd := sub d (List.mem_cons_self)
      obtain ⟨_,_,_,_,_,hz⟩ := step_info hn hab hp hd
      have h := (hp.1.2.2.2.2.1 d hd).1
      simp [Decision.Allowed,hz,(Cell.cell_data true).2.1] at h
      have h' := abs_le.mp (ih fun e he => sub _ (List.mem_cons_of_mem d he))
      rw [show CuttingPlanarity.delta (d::l) = d.move + CuttingPlanarity.delta l by
        simp [CuttingPlanarity.delta],List.length_cons,Nat.cast_succ,abs_le]
      omega
  have h := bound (past p.steps c) (fun _ hd => (List.mem_filter.mp hd).1)
  have hh : (past p.steps c).length ≤ p.steps.length := List.length_filter_le _ _
  rw [site_delta hp.1.2.2.2.1,Int.cast_add,add_sub_cancel_left,pay]
  exact_mod_cast h.trans (Int.ofNat_le.mpr hh)

/-- Every route in a shallow search remains inside the spatial cutoff. -/
lemma short_history {k : ℕ} (hn : good n) (hst : s ≤ t) (hp : path n (pre t) (pre s) p)
    (hy : p.start = y) (hd : ¬chain n s k y (Ioc s t)) : pay p ≤ k := by
  obtain ⟨⟨_,hr⟩,_⟩ := (moves_iff hn hst).mpr
    (show ∃ q, path n (pre t) (pre s) q ∧ q.start = y ∧ q.finish = p.finish ∧
      q.word = p.word ∧ pay q = pay p from ⟨p,hp,hy,rfl,rfl,rfl⟩)
  simpa [History.word,pay] using (Nat.cast_le (α := ℝ)).mpr (short_route hr hd).le

def earns (n : Counts) (s t : Time) (x y : ℤ) (u : ℝ) :=
  ∃ p, path n (pre t) (pre s) p ∧ p.start = y ∧ p.finish = x ∧ u ≤ pay p

lemma reaches {u : ℝ} (hn : good n) (hst : s ≤ t) (h : u ≤ pairValue 1 n ⟨(s,t),hst⟩ x y)
    (h0 : -1 < u) : earns n s t x y u := by
  change u ≤ (best 1 n full s t x y).unbotD (-1) at h
  cases he : best 1 n full s t x y with
  | bot =>
    rw [he,WithBot.unbotD_bot] at h
    exact (h0.not_ge h).elim
  | coe v =>
    rw [he,WithBot.unbotD_coe] at h
    obtain ⟨_,hm⟩ := ((best_coe hn hst).mp he).1
    obtain ⟨p,hp,hi,hj,_,hv⟩ := (moves_iff hn hst).mp hm
    exact ⟨p,hp,hi,hj,h.trans_eq hv.symm⟩

end Connection

end TetrominoDeposition.Sh.AnchorTest
