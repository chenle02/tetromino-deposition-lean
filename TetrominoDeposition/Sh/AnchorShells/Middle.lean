/-
Le Chen. Square IV.2. The two actions on the zero slice. Every allowed landing of an insertion
earns one, including either nonzero move. The shift earns zero. Adapted from
Shells.Variables.ZeroPass and the site identities from Shells.Selected.StayPositions. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Payment
public import TetrominoDeposition.Shells.Variables.ZeroPass

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.Square

open Cell (AxisZ)

variable {X : AxisZ} {p q : History} {x y u : ℤ} {a b c : Layer} {o : ZeroOption}

lemma insert_piece (X : AxisZ) (j : Option ℤ) (s : Bool) (x m : ℤ)
    (h : if j = some x then |m - x| ≤ 1 else m = x) :
    ∃ p, Endpoints X (some (j,s)) (before 0) between x m p ∧
      (p.anchorReward:ℝ) = if j = some x then 1 else 0 := by
  by_cases he : j = some x
  · subst j
    rw [ite_eq_left rfl] at h
    rw [ite_eq_left rfl]
    have ha : Decision.Allowed ⟨between,some (x,true),m-x⟩ := by
      change m-x ∈ Graphical.readers (Cell.cell true)
      rw [(Cell.cell_data true).2.1]
      simp
      rw [abs_le] at h
      omega
    have hm : x + (m - x) = m := by omega
    refine ⟨_,hm ▸ single_valid (X := X) (o := some (some x,s)) (j := m-x)
      (z := some (x,true)) (x := x) (a := before 0) (b := between)
      (.inr (.inl ⟨s,rfl,rfl,rfl,rfl⟩)) ha ?_,by simp [History.anchorReward,singleAction]⟩
    intro c d z hl hu hr
    rcases at_zero_action (inside_zero rfl rfl hl hu hr) hr with
        ⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,_⟩
    · exact ⟨rfl,rfl⟩
    · exact (between_after.not_ge hu).elim
  · rw [ite_eq_right he] at h
    rw [ite_eq_right he,h]
    refine ⟨_,idle_valid (before_layer _ _) (.inr (.inr ⟨by simp,rfl⟩)) before_between.le ?_,
      by simp [History.anchorReward,idle]⟩
    intro c d z hl hu hr
    rcases at_zero_action (inside_zero rfl rfl hl hu hr) hr with
        ⟨_,he',_,_,_⟩|⟨_,_,_,rfl,_⟩
    · exact he (congrArg Prod.fst (Option.some.inj he'))
    · exact between_after.not_ge hu

lemma shift_piece (X : AxisZ) (j : Option ℤ) (s : Bool) (x : ℤ) :
    ∃ p, Endpoints X (some (j,s)) between (after 0) x (if s then x-1 else x) p ∧
      (p.anchorReward:ℝ) = 0 := by
  cases s with
  | false =>
    refine ⟨_,idle_valid (.inr (.inr ⟨by simp,rfl⟩)) (after_layer _ _) between_after.le ?_,
      by simp [History.anchorReward,idle]⟩
    intro c d z hl hu hr
    rcases at_zero_action (inside_zero rfl rfl hl hu hr) hr with
        ⟨_,_,rfl,_,_⟩|⟨_,he,_⟩
    · exact before_between.not_ge hl
    · cases he
  | true =>
    rw [ite_eq_left rfl,sub_eq_add_neg]
    refine ⟨_,single_valid (j := -1) (z := none)
      (.inr (.inr ⟨j,rfl,rfl,rfl,rfl⟩)) rfl ?_,by simp [History.anchorReward,singleAction]⟩
    intro c d z hl hu hr
    rcases at_zero_action (inside_zero rfl rfl hl hu hr) hr with
        ⟨_,_,rfl,_,_⟩|⟨_,_,_,rfl,rfl⟩
    · exact (before_between.not_ge hl).elim
    · exact ⟨rfl,rfl⟩

lemma join_points (h : Cutting X)
    (hp : Endpoints X o a b x y p) (hq : Endpoints X o b c y u q) :
    Endpoints X o a c x u (p.join q) ∧
    ((p.join q).anchorReward:ℝ) = p.anchorReward + (q.anchorReward:ℝ) ∧
    (∀ d ∈ Icc a b, (p.join q).site d = p.site d) ∧
    (∀ d ∈ Icc b c, (p.join q).site d = q.site d) := by
  refine ⟨join_endpoints h hp hq,?_,?_⟩
  · simp [History.anchorReward,History.join,List.filter_append]
  rcases hp with ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
  rcases hq with ⟨⟨hq,he,rfl⟩,hf,_⟩
  obtain ⟨hw,_,hl,hr⟩ := h.2.2 _ _ _ hp hq he.symm hf.symm
  have hh := (h.1 _ _ hw.1 p.first p.last hp.1 hp.2.1
    ⟨le_rfl,hp.2.2.1,he.symm.trans_le hq.2.2.1⟩).2
  have ht := (h.1 _ _ hw.1 q.first q.last hq.1 hq.2.1
    ⟨hp.2.2.1.trans_eq he.symm,hq.2.2.1,le_rfl⟩).2
  rw [hl] at hh
  rw [hr,he] at ht
  exact ⟨fun d hd => (hh d hd).symm,fun d hd => (ht d hd).symm⟩

lemma middle (hc : Cutting X) (j : Option ℤ) (s : Bool) (x m y : ℤ)
    (h : if j = some x then |m - x| ≤ 1 else m = x)
    (hy : y = if s then m-1 else m) :
    ∃ p, Endpoints X (some (j,s)) (before 0) (after 0) x y p ∧
      (p.anchorReward:ℝ) = if j = some x then 1 else 0 := by
  obtain ⟨p,hp,ep⟩ := insert_piece X j s x m h
  obtain ⟨q,hq,eq⟩ := shift_piece X j s m
  subst y
  obtain ⟨hu,er,_⟩ := join_points hc hp hq
  exact ⟨_,hu,by rw [er,eq,ep,add_zero]⟩

end TetrominoDeposition.Shells.Variables.Square
