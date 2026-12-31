/-
Le Chen. A bounded change at the cut, independent of the incoming site. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.ZeroActions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {X : AxisZ} {o : ZeroOption} {a b : Layer}

def Takes (X : AxisZ) (o : ZeroOption) (a b : Layer) (j : ℤ) :=
  ∀ x : ℤ, ∃ p, Endpoints X o a b x (x+j) p

lemma takes_zero (X : AxisZ) (ha : IsLayer o a) : Takes X o a a 0 := by
  intro i
  rw [add_zero]
  exact ⟨_,identity_valid X ha i⟩

lemma takes_insert (X : AxisZ) (j : Option ℤ) (s : Bool) :
    Takes X (some (j,s)) (before 0) between 0 := by
  intro x
  by_cases h : j = some x
  · subst j
    refine ⟨_,single_valid (j := 0) (z := some (x,true))
      (.inr (.inl ⟨s,rfl,rfl,rfl,rfl⟩)) (stay_allowed _ _ _) ?_⟩
    intro c d z hl hu hr
    rcases at_zero_action (inside_zero rfl rfl hl hu hr) hr with
        ⟨_,_,_,rfl,rfl⟩|⟨_,_,_,rfl,_⟩
    · exact ⟨rfl,rfl⟩
    · exact (between_after.not_ge hu).elim
  · rw [add_zero]
    refine ⟨_,idle_valid (before_layer _ _) (.inr (.inr ⟨by simp,rfl⟩)) before_between.le ?_⟩
    intro c d z hl hu hr
    rcases at_zero_action (inside_zero rfl rfl hl hu hr) hr with
        ⟨_,he,_,_,_⟩|⟨_,_,_,rfl,_⟩
    · exact h (congrArg Prod.fst (Option.some.inj he))
    · exact between_after.not_ge hu

lemma takes_shift (X : AxisZ) (j : Option ℤ) (s : Bool) :
    Takes X (some (j,s)) between (after 0) (if s then -1 else 0) := by
  intro x
  cases s with
  | false =>
    rw [show (if false then (-1:ℤ) else 0) = 0 from rfl,add_zero]
    refine ⟨_,idle_valid (.inr (.inr ⟨by simp,rfl⟩)) (after_layer _ _) between_after.le ?_⟩
    intro c d z hl hu hr
    rcases at_zero_action (inside_zero rfl rfl hl hu hr) hr with
        ⟨_,_,rfl,_,_⟩|⟨_,he,_⟩
    · exact before_between.not_ge hl
    · cases he
  | true =>
    refine ⟨_,single_valid (j := -1) (z := none)
      (.inr (.inr ⟨j,rfl,rfl,rfl,rfl⟩)) rfl ?_⟩
    intro c d z hl hu hr
    rcases at_zero_action (inside_zero rfl rfl hl hu hr) hr with
        ⟨_,_,rfl,_,_⟩|⟨_,_,_,rfl,rfl⟩
    · exact (before_between.not_ge hl).elim
    · exact ⟨rfl,rfl⟩

lemma zero_layers (ha : IsLayer o a) (ht : time a = 0) :
    a = before 0 ∨ a = after 0 ∨ a = between := by
  rw [IsLayer, ht] at ha
  exact ha.imp_right fun h => h.imp_right And.right

lemma takes_both (hc : Cutting X) {j : Option ℤ} {s : Bool}
    (ha : a = before 0 ∨ a = between) (hb : b = after 0 ∨ b = between) :
    ∃ y : ℤ, |y| ≤ 1 ∧ Takes X (some (j,s)) a b y := by
  have hm : IsLayer (some (j,s)) between := .inr (.inr ⟨by simp,rfl⟩)
  have hi : Takes X (some (j,s)) a between 0 :=
    ha.elim (fun h => h.symm ▸ takes_insert X j s) (fun h => h.symm ▸ takes_zero X hm)
  obtain ⟨y,hy,hs⟩ : ∃ y : ℤ, |y| ≤ 1 ∧ Takes X (some (j,s)) between b y := by
    rcases hb with rfl|rfl
    · exact ⟨_,by cases s <;> norm_num,takes_shift X j s⟩
    · exact ⟨0,by simp,takes_zero X hm⟩
  refine ⟨y,hy,fun x => ?_⟩
  obtain ⟨p,hp⟩ := hi x
  rw [add_zero] at hp
  obtain ⟨q,hq⟩ := hs x
  exact ⟨_,join_endpoints hc hp hq⟩

theorem zero_step (hc : Cutting X) (ha : IsLayer o a) (hb : IsLayer o b)
    (hab : a ≤ b) (ta : time a = 0) (tb : time b = 0) :
    ∃ j : ℤ, |j| ≤ 1 ∧ Takes X o a b j := by
  rcases hab.eq_or_lt with rfl|hab
  · exact ⟨0,by simp,takes_zero X ha⟩
  cases o with
  | none =>
    refine ⟨0,by simp,fun x => ?_⟩
    rw [add_zero]
    refine ⟨_,idle_valid ha hb hab.le ?_⟩
    intro c d z hl hu hr
    rcases at_zero_action (inside_zero ta tb hl hu hr) hr with ⟨_,h,_⟩|⟨_,h,_⟩ <;> cases h
  | some js =>
    obtain ⟨j,s⟩ := js
    apply takes_both hc
    · rcases zero_layers ha ta with h|rfl|h
      · exact .inl h
      · exact (hab.not_ge (tb ▸ le_after b)).elim
      · exact .inr h
    · rcases zero_layers hb tb with rfl|h
      · exact (hab.not_ge (ta ▸ before_le a)).elim
      · exact h

end TetrominoDeposition.Shells.Variables
