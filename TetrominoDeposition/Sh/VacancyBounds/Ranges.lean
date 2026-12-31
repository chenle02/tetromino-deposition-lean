/- Le Chen. X3. Attainment of the ranges and comparison of nearby continuations. -/
module

public import TetrominoDeposition.Sh.VacancyBoundsTarget
public import TetrominoDeposition.Sh.Anchor.Closure

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical NNReal

namespace TetrominoDeposition.Sh.Vacancy.Bounds

open Graphical Shells Anchor CuttingPlanarity

variable {D : Rows} {z i j : ℤ} {a d b u w : ℝ}

def Opt (F H : Scores) (a : ℝ) : Prop :=
  IsGreatest (range fun i => F i + H i) (↑a : WithBot ℝ)

lemma Opt.leAt {F H : Scores} (h : Opt F H a) (i : ℤ) : F i + H i ≤ ↑a :=
  h.2 ⟨i,rfl⟩

lemma Opt.realizes {F H : Scores} (h : Opt F H a) :
    ∃ i u, F i = ↑(u : ℝ) ∧ F i + H i = ↑a := by
  obtain ⟨i,hi⟩ := h.1
  have hf : F i ≠ ⊥ := by intro e; simp [e] at hi
  obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp hf
  exact ⟨i,u,hu.symm,hi⟩

lemma coe_val {v : WithBot ℝ} (hv : v ≠ ⊥) : v = ↑(v.unbotD 0) := by
  lift v to ℝ using hv
  simp

lemma greatest_sup {α : Type} [ConditionallyCompleteLinearOrder α] {S : Set α}
    (hf : S.Finite) (hne : S.Nonempty) : IsGreatest S (sSup S) := by
  obtain ⟨v,hv,hm⟩ := Set.exists_max_image S id hf hne
  have h : IsGreatest S v := ⟨hv,fun _ hw => hm _ hw⟩
  rwa [h.csSup_eq]

lemma ranges (reg : Regular D) (ha : Opt D.A D.H a) (z : ℤ) : Ranges D z := by
  obtain ⟨i,u,hi,_⟩ := ha.realizes
  have hmem : |i| ∈ (fun k : ℤ => |k|) '' (live D.A ∪ live D.B) :=
    ⟨i,Or.inl (show D.A i ≠ ⊥ by simp [hi]),rfl⟩
  have hk := greatest_sup (((reg.1.union reg.2.1).image fun k : ℤ => |k|)) ⟨_,hmem⟩
  have hk0 : 0 ≤ radius D := (abs_nonneg i).trans (hk.2 hmem)
  refine ⟨hk,fun i => coe_val (reg.2.2.1 i),?_,?_⟩
  · rw [localVariation,add_sub_cancel_left]
    refine greatest_sup ?_ ?_
    swap
    · exact ⟨_,z,by simp,rfl⟩
    apply ((Set.finite_Icc (z-2) (z+2)).image fun k => |height D k - height D z|).subset
    rintro _ ⟨k,hk',rfl⟩
    rw [abs_le] at hk'
    exact ⟨k,⟨by omega,by omega⟩,rfl⟩
  · rw [reachVariation,add_sub_cancel_left]
    refine greatest_sup ?_ ?_
    swap
    · exact ⟨_,0,by simpa using (show 0 ≤ radius D + 3 by omega),rfl⟩
    apply ((Set.finite_Icc (-(radius D + 3)) (radius D + 3)).image
      fun k => |height D (k+1) - height D k|).subset
    rintro _ ⟨k,hk',rfl⟩
    exact ⟨k,abs_le.mp hk',rfl⟩

lemma variation (h : Ranges D z) :
    2 ≤ localVariation D z ∧ 2 ≤ reachVariation D := by
  obtain ⟨i,_,hi⟩ := h.2.2.1.1
  obtain ⟨k,_,hk⟩ := h.2.2.2.1
  exact ⟨by linarith [abs_nonneg (height D i - height D z)],
    by linarith [abs_nonneg (height D (k+1) - height D k)]⟩

lemma close (h : Ranges D z) (hi : |i - z| ≤ 2) (hj : |j - z| ≤ 2) :
    height D i - height D j ≤ 2 * localVariation D z := by
  have h1 := (abs_le.mp (h.2.2.1.2 ⟨i,hi,rfl⟩)).2
  have h2 := (abs_le.mp (h.2.2.1.2 ⟨j,hj,rfl⟩)).1
  linarith

lemma boundary_values (hb : boundary D b z) :
    D.A z = ↑((D.A z).unbotD 0) ∧ D.B (z+1) = ↑((D.B (z+1)).unbotD 0) :=
  ⟨coe_val (ne_bot_of_gt hb.1), coe_val (fun h => by
    have ht := hb.2
    simp [h] at ht)⟩

end TetrominoDeposition.Sh.Vacancy.Bounds
