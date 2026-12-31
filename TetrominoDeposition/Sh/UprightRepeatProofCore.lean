/-
Le Chen. T:sh-order, I10f. Weighted costs on ordinary pieces and connections. Book,
Chapters 16 and 20. Based on Shells.Repeat.Peak and Variables.PathCost, with bar rewards in
book units.
-/
module

public import TetrominoDeposition.Sh.UprightRepeatTarget
public import TetrominoDeposition.Sh.UprightOrdinaryProofRestriction
public import TetrominoDeposition.Shells.Repeat.Peak
public import TetrominoDeposition.Shells.Variables.Stay

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Repetition

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales Shape)

/-- Both panel faces are input faces. The transfer at quiet clock
times will allow either face in the final estimate. -/
def Joined (v a s r : ℝ) (A B : Set ℤ) (X : AxisZ) : Prop :=
  ∃ p : History, Diameter.panel a s X p ∧ p.start ∈ A ∧ p.finish ∈ B ∧ BarrierAtMost v r p

def JoinedIn (v a s r : ℝ) (A B J : Set ℤ) (X : AxisZ) : Prop :=
  ∃ p : History, Diameter.panel a s X p ∧ p.start ∈ A ∧ p.finish ∈ B ∧
    p.Confined none J ∧ BarrierAtMost v r p

lemma additive : Bar.BarRewardJoin := by
  intro p q
  simp [Bar.historyReward, History.join]

lemma table (e : Bool) :
    ∀ j ∈ Graphical.readers (Cell.cell e), Graphical.weight (1,e) 0 j =
      if j = 0 then 4 else 3 := by
  cases e <;> decide

lemma reward_nonneg {X : AxisZ} {p : History} (hp : p.Valid X none) : 0 ≤ pay p := by
  have h : 0 ≤ Bar.historyReward p := by
    refine List.sum_nonneg fun r hr => ?_
    obtain ⟨⟨t, z, i⟩, hd, rfl⟩ := List.mem_map.1 hr
    have ha := (hp.2.2.2.2.1 _ hd).1
    cases z with
    | none => exact le_rfl
    | some j =>
      change 0 ≤ Graphical.weight (1,j.2) 0 i
      rw [table j.2 i ha]
      split <;> simp
  unfold pay
  exact div_nonneg (by exact_mod_cast h) (by norm_num)

lemma stay {X : AxisZ} {a b : Layer} (hx : RegularAxis X)
    (ha : IsLayer none a) (hb : IsLayer none b) (hab : a ≤ b) (i : ℤ) (v : ℝ) :
    ∃ p, Endpoints X none a b i i p ∧ cost v p ≤ v * (time b - time a) := by
  obtain ⟨p,hp,-⟩ := Variables.stay hx ha hb hab i v
  refine ⟨p,hp,?_⟩
  rw [cost, History.duration, hp.1.2.1, hp.1.2.2]
  exact sub_le_self _ (reward_nonneg hp.1.1)

end TetrominoDeposition.Sh.Upright.Repetition
