/- Le Chen. R1. Positive cuts. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.PositiveCutsTarget
public import TetrominoDeposition.Sh.Anchor.Lists

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {d : Data} {n : Counts} {o : Cut} {C R : ℝ}

lemma spans (T s : Time) :
    Span (pre T) (Vacancy.face T s) ∧ Span (Vacancy.face T s) (post 0) := by
  have h := span_pre (show T-s ≤ T from tsub_le_self)
  unfold Vacancy.face
  split
  · have h' := span_pre (le_refl T)
    exact ⟨h',h'.1, (span_instant 0).2.1,h'.2.2.2,le_rfl⟩
  · have k := span_instant (T-s)
    exact ⟨⟨h.1,k.2.1,h.2.2.1.trans k.2.2.1,k.2.2.2⟩,
      k.2.1,(span_instant 0).2.1,k.2.2.2,le_rfl⟩

lemma cls_mem (J : Bool) : (trial d n o).cls J ∈ ({d.A,d.right} : Set Sources) := by
  cases J <;> simp [trial,Vacancy.Trial.cls]

/-- Replace the two optional decisions by the best ordinary continuation
at the original input. The offer on the prefix is unchanged. -/
lemma remove (hn : good n) (hc : d.Control n C R) {opt : ZeroOption}
    {J : Bool} {p q : History} {i : ℤ} {v : ℝ} (h : (trial d n o).Runs opt J p i q v) :
    let A := (trial d n o).cls J
    let c := Vacancy.face d.T o.1.toNNReal
    |i-p.finish| ≤ 1 ∧ |q.start-p.finish| ≤ 2 ∧
      ∃ w r, path n (pre d.T) (post 0) w ∧ w.site c = p.finish ∧ fromList A w r ∧
        v ≤ r + 1 + R ∧ r ≤ Vacancy.maximum n d.T A := by
  intro A c
  obtain ⟨hp,hq,r,j,e,_,hr,hh⟩ := h
  let hit := j = some (p.finish - o.2)
  obtain ⟨hi,hs,hv⟩ := hh
  change (if hit then |i-p.finish| ≤ 1 else i = p.finish) at hi
  change v = r + (if hit then 1 else 0) + pay q at hv
  have hi' : |i-p.finish| ≤ 1 := by split at hi <;> simp_all only [sub_self,abs_zero,zero_le_one]
  have hq' : |q.start-p.finish| ≤ 2 := by
    have hh' := abs_le.mp hi'
    rw [hs,abs_le]; split <;> omega
  obtain ⟨hl,hu⟩ := spans d.T o.1.toNNReal
  obtain ⟨reach,_,grad⟩ := hc c hl hu
  have hreach : arrival n A (pre d.T) c p.finish ≠ ⊥ := by
    have hle := arrival_le (arrival_best hn A (pre d.T) c p.finish)
      (show r ∈ _ from ⟨p,hp,hr,rfl⟩)
    exact fun he => (WithBot.bot_lt_coe r).not_ge (he ▸ hle)
  have hbound := reach p.finish (by
    change arrival n d.A _ _ _ ≠ ⊥ ∨ arrival n d.right _ _ _ ≠ ⊥
    cases J <;> simp only [A,trial,Vacancy.Trial.cls, Bool.false_eq_true, ite_false,ite_true] at hreach
    · exact Or.inr hreach
    · exact Or.inl hreach)
  have hd := grad p.finish q.start (by linarith) (by rw [abs_sub_comm]; omega)
  obtain ⟨x,hx,hmax⟩ := cont_max hn hu p.finish
  obtain ⟨y,hy,hymax⟩ := cont_max hn hu q.start
  have hxy : y ≤ x + R := by
    change |(continuation n c (post 0) p.finish).unbotD 0 -
      (continuation n c (post 0) q.start).unbotD 0| ≤ R at hd
    change continuation n c (post 0) p.finish = ↑x at hx
    change continuation n c (post 0) q.start = ↑y at hy
    rw [hx,hy,WithBot.unbotD_coe,WithBot.unbotD_coe] at hd
    linarith [(abs_le.mp hd).1]
  have hpay : pay q ≤ y := hymax.2 ⟨q,hq,rfl,rfl⟩
  obtain ⟨u,hu',he,he'⟩ := hmax.1
  obtain ⟨hw,_,hsite,_⟩ := glue hp hu' he.symm
  have hoff : fromList A (p.join u) (r+x) := by
    obtain ⟨k,hk,hr'⟩ := hr
    exact ⟨k,hk,by rw [hr',he',pay_join,add_assoc]⟩
  refine ⟨hi',hq',_,_,hw,?_,hoff,?_,?_⟩
  · rw [hsite c le_rfl]
    exact congrArg p.site hp.2.2.symm
  · split at hv <;> linarith
  · exact le_csSup (totals_finite hn A _ _).bddAbove ⟨_,hw,hoff⟩

end TetrominoDeposition.Sh.Refill
