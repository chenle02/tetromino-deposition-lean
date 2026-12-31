/- Le Chen. X1b. Actual jumps on an arbitrary age interval, Chapter 20. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.AgeTarget
public import TetrominoDeposition.Sh.VacancyLaws.Watch
public import TetrominoDeposition.Sh.VacancyLaws.Calendar

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open Quiet

lemma physical_cut {T : Time} {a : ℝ} (ha : a ∈ Icc 0 (T:ℝ)) :
    ((T - a.toNNReal : Time) : ℝ) = (T:ℝ) - a := by
  rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr ha.2),Real.coe_toNNReal _ ha.1]

lemma quietEndpoint {n : Counts} {T : Time} (hn : good n) (A B : Sources) (a b : ℝ)
    (hq : ∀ i, ¬ring n i (T-a.toNNReal)) :
    base (atAge n T A B a) b =
      base (rows n T A B (pre (T-a.toNNReal))) b ∧
    base (atAge n T A B a) b =
      base (rows n T A B (post (T-a.toNNReal))) b := by
  have h := instant_eq (A := A) (B := B) hn (tsub_le_self : T-a.toNNReal ≤ T)
    (fun i _ => hq i) b
  unfold atAge face
  split
  next e => rw [e,tsub_zero] at h ⊢; exact ⟨rfl,h⟩
  exact ⟨h.symm,rfl⟩

theorem telescope : Telescope := by
  intro _ n hn T _ A B _ a d ha had hd qa qd b
  let l := T - d.toNNReal
  let r := T - a.toNNReal
  have el : (l:ℝ) = (T:ℝ)-d := physical_cut ⟨ha.trans had,hd⟩
  have er : (r:ℝ) = (T:ℝ)-a := physical_cut ⟨ha,had.trans hd⟩
  have hlr : l ≤ r := NNReal.coe_le_coe.mp (by rw [el,er]; exact sub_le_sub_left had _)
  have hr : r ≤ T := tsub_le_self
  let J := (watch_finite hn T A B).toFinset
  let F := (finite_times hn T (watch_finite hn T A B)).toFinset
  let C := F.filter (· ∈ Ioo l r)
  have hc (t : Time) : t ∈ C ↔
      (t ≤ T ∧ ∃ i ∈ J, ring n i t) ∧ t ∈ Ioo l r := by simp [C,F,J]
  have eq (t : Time) : piece n T A B a d b t =
      if t ∈ Ioo l r then dropAt n T A B b t else 0 := by
    simp only [piece,← el,← er,mem_Ioo,NNReal.coe_lt_coe]
  have hf (i : ℤ) (t : Time) (ht : t ≤ T) (hi : ring n i t)
      (he : piece n T A B a d b t ≠ 0) : i ∈ J ∧ t ∈ C := by
    rw [eq] at he
    split at he
    next hu =>
      have hj : i ∈ J := by
        by_contra h
        apply he
        apply sub_eq_zero.mpr
        apply instant_eq hn ht
        intro j hmem hj
        exact h ((ring_unique hn hi hj).symm ▸ (show j ∈ J from
          (watch_finite hn T A B).mem_toFinset.mpr hmem))
      exact ⟨hj,(hc _).mpr ⟨⟨ht,i,hj,hi⟩,hu⟩⟩
    exact (he rfl).elim
  refine ⟨(J.finite_toSet.prod C.finite_toSet).subset (fun p hp =>
    hf p.1 p.2 hp.1 hp.2.1 hp.2.2),?_⟩
  rw [sum_rings hn T _ J C (fun t ht => ((hc t).mp ht).1) hf,
    (quietEndpoint hn A B a b qa).2,(quietEndpoint hn A B d b qd).1]
  have mem (t) (ht : t ∈ C) := ((hc t).mp ht).2
  rw [Finset.sum_congr rfl (fun t ht => (eq t).trans (ite_eq_left (mem t ht)))]
  rcases hlr.eq_or_lt with h|h
  · have hC : C = ∅ := Finset.eq_empty_of_forall_notMem fun t ht =>
      (lt_of_lt_of_le (mem t ht).1 (mem t ht).2.le).ne h
    change base (rows n T A B (post r)) b - base (rows n T A B (pre l)) b = _
    rw [hC,Finset.sum_empty,h,sub_eq_zero]
    exact (instant_eq hn hr (fun i _ => qa i) b).symm
  refine sum_sides (fun t => base (rows n T A B (pre t)) b)
    (fun t => base (rows n T A B (post t)) b) l r C h mem ?_
  intro s t hls hst htr hfree
  refine gap_eq hn hst (htr.trans hr) ?_ b
  intro i hi u hu hu'
  exact hfree u ((hc u).mpr ⟨⟨hu.2.le.trans (htr.trans hr),i,
    (watch_finite hn T A B).mem_toFinset.mpr hi,hu'⟩,
    hls.trans_lt hu.1,hu.2.trans_le htr⟩) hu

end TetrominoDeposition.Sh.Vacancy
