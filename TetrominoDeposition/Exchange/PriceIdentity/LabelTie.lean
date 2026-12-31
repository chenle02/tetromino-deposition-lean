/-
Le Chen. Pointwise agreement between the label after a launch and launchLab
outside four WithBot non-equality tie conditions.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.KBot

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

/-- Pure label of two arrival values `x` (class A) and `j` (class j) at price `bp`. -/
def labVal (x j : WithBot ℝ) (bp : ℝ) : Option Bool :=
  if max x (j + (bp : WithBot ℝ)) = ⊥ then none
  else if x < j + (bp : WithBot ℝ) then some false else some true

lemma wb_max_eq_bot_iff (a b : WithBot ℝ) : max a b = ⊥ ↔ a = ⊥ ∧ b = ⊥ := by
  cases a <;> cases b <;> simp

lemma wb_add_bot_iff (j : WithBot ℝ) (bp : ℝ) :
    j + (bp : WithBot ℝ) = ⊥ ↔ j = ⊥ := by
  cases j <;> simp

lemma wb_max_add_one (x j : WithBot ℝ) (bp : ℝ) :
    max x ((j + (bp : WithBot ℝ))) + 1 = max (x + 1) ((j + 1) + (bp : WithBot ℝ)) := by
  rw [wb_max_add]
  congr 1
  ac_rfl

lemma labVal_bot_bot (bp : ℝ) : labVal ⊥ ⊥ bp = none := by simp [labVal]
lemma labVal_bot_coe (b bp : ℝ) : labVal ⊥ (b : WithBot ℝ) bp = some false := by
  simp [labVal]
lemma labVal_coe_bot (a bp : ℝ) : labVal (a : WithBot ℝ) ⊥ bp = some true := by
  simp [labVal]
lemma labVal_coe (a b bp : ℝ) :
    labVal (a : WithBot ℝ) (b : WithBot ℝ) bp =
      if a < b + bp then some false else some true := by
  have hmax : max ((a : WithBot ℝ)) ((b : WithBot ℝ) + (bp : WithBot ℝ)) =
      ((max a (b + bp) : ℝ) : WithBot ℝ) := by
    rw [← WithBot.coe_add]
    exact (WithBot.coe_max _ _).symm
  have hne : max ((a : WithBot ℝ)) ((b : WithBot ℝ) + (bp : WithBot ℝ)) ≠ ⊥ := by
    rw [hmax]; simp
  have hlt : ((a : WithBot ℝ)) < ((b : WithBot ℝ) + (bp : WithBot ℝ)) ↔ a < b + bp := by
    rw [← WithBot.coe_add, WithBot.coe_lt_coe]
  simp only [labVal, hne, hlt, reduceIte]

lemma labVal_add_one_pair (x j : WithBot ℝ) (bp : ℝ) :
    labVal (x + 1) (j + 1) bp = labVal x j bp := by
  cases x with
  | bot => simp [labVal]
  | coe r =>
    cases j with
    | bot => simp [labVal]
    | coe q =>
      have e1 : ∀ s : ℝ, ((s : WithBot ℝ) + 1) = ((s + 1 : ℝ) : WithBot ℝ) := by
        intro s; rw [← WithBot.coe_one, WithBot.coe_add]
      rw [e1 r, e1 q, labVal_coe, labVal_coe]
      have hc : (r + 1 < q + 1 + bp) = (r < q + bp) :=
        propext (by constructor <;> intro h <;> linarith)
      simp only [hc]

/-- Four non-tie conditions in `WithBot` non-equality form. -/
def NoTieW4 (x j u v : WithBot ℝ) (bp : ℝ) : Prop :=
  (x ≠ ⊥ → j ≠ ⊥ → x ≠ j + (bp : WithBot ℝ)) ∧
  (x ≠ ⊥ → v ≠ ⊥ → x ≠ v + (bp : WithBot ℝ)) ∧
  (u ≠ ⊥ → j ≠ ⊥ → u ≠ j + (bp : WithBot ℝ)) ∧
  (u ≠ ⊥ → v ≠ ⊥ → u ≠ v + (bp : WithBot ℝ))

lemma labVal_ne_bot_left {x j : WithBot ℝ} {bp : ℝ} (h : labVal x j bp ≠ none) :
    max x (j + (bp : WithBot ℝ)) ≠ ⊥ := by
  intro hb
  apply h
  simp [labVal, hb]

lemma optBool_eq_of {a b : Option Bool} (h1 : a = none ↔ b = none)
    (h2 : a = some false ↔ b = some false) : a = b := by
  cases a <;> cases b <;> simp_all

lemma labVal_none_iff {x j : WithBot ℝ} {bp : ℝ} :
    labVal x j bp = none ↔ max x (j + (bp : WithBot ℝ)) = ⊥ := by
  unfold labVal
  by_cases h1 : max x (j + (bp : WithBot ℝ)) = ⊥ <;> by_cases h2 : x < j + (bp : WithBot ℝ) <;> simp [h1, h2]

lemma labVal_false_iff {x j : WithBot ℝ} {bp : ℝ} :
    labVal x j bp = some false ↔ max x (j + (bp : WithBot ℝ)) ≠ ⊥ ∧ x < j + (bp : WithBot ℝ) := by
  unfold labVal
  by_cases h1 : max x (j + (bp : WithBot ℝ)) = ⊥ <;> by_cases h2 : x < j + (bp : WithBot ℝ) <;> simp [h1, h2]

lemma wb_bot_eq_bot : ((⊥ : WithBot ℝ) = ⊥) = True := by simp
lemma wb_bot_eq_coe (r : ℝ) : ((⊥ : WithBot ℝ) = (r : WithBot ℝ)) = False := by simp
lemma wb_coe_eq_bot (r : ℝ) : (((r : WithBot ℝ)) = (⊥ : WithBot ℝ)) = False := by simp
lemma wb_bot_lt_bot_eq : ((⊥ : WithBot ℝ) < ⊥) = False := by simp
lemma wb_bot_lt_coe_eq (r : ℝ) : ((⊥ : WithBot ℝ) < (r : WithBot ℝ)) = True := by simp
lemma wb_coe_lt_bot_eq (r : ℝ) : (((r : WithBot ℝ)) < (⊥ : WithBot ℝ)) = False := by simp

/-- Real-difference form of the four non-tie conditions at sites `y, a`. -/
def NoTie4 (x j u v : WithBot ℝ) (bp : ℝ) : Prop :=
  (∀ r1 r2 : ℝ, x = (r1 : WithBot ℝ) → j = (r2 : WithBot ℝ) → bp ≠ r1 - r2) ∧
  (∀ r1 r2 : ℝ, x = (r1 : WithBot ℝ) → v = (r2 : WithBot ℝ) → bp ≠ r1 - r2) ∧
  (∀ r1 r2 : ℝ, u = (r1 : WithBot ℝ) → j = (r2 : WithBot ℝ) → bp ≠ r1 - r2) ∧
  (∀ r1 r2 : ℝ, u = (r1 : WithBot ℝ) → v = (r2 : WithBot ℝ) → bp ≠ r1 - r2)

/-- Finite set of tie prices associated with `NoTie4 x j u v`. -/
def tieSet4 (x j u v : WithBot ℝ) : Set ℝ :=
  {r : ℝ | ∃ u1 u2 : ℝ, x = (u1 : WithBot ℝ) ∧ j = (u2 : WithBot ℝ) ∧ r = u1 - u2} ∪
    ({r : ℝ | ∃ u1 u2 : ℝ, x = (u1 : WithBot ℝ) ∧ v = (u2 : WithBot ℝ) ∧ r = u1 - u2} ∪
      ({r : ℝ | ∃ u1 u2 : ℝ, u = (u1 : WithBot ℝ) ∧ j = (u2 : WithBot ℝ) ∧ r = u1 - u2} ∪
        {r : ℝ | ∃ u1 u2 : ℝ, u = (u1 : WithBot ℝ) ∧ v = (u2 : WithBot ℝ) ∧ r = u1 - u2}))

lemma finite_diffSet (x j : WithBot ℝ) :
    {r : ℝ | ∃ u v : ℝ, x = (u : WithBot ℝ) ∧ j = (v : WithBot ℝ) ∧ r = u - v}.Finite := by
  apply (Set.finite_singleton (WithBot.unbotD 0 x - WithBot.unbotD 0 j)).subset
  rintro r ⟨u, v, hx, hj, hr⟩
  rw [hx, hj]
  simp [hr]

lemma tieSet4_finite (x j u v : WithBot ℝ) : (tieSet4 x j u v).Finite := by
  unfold tieSet4
  exact (finite_diffSet x j).union ((finite_diffSet x v).union
    ((finite_diffSet u j).union (finite_diffSet u v)))

lemma noTie4_of_not_mem {x j u v : WithBot ℝ} {bp : ℝ} (hbp : bp ∉ tieSet4 x j u v) :
    NoTie4 x j u v bp := by
  unfold tieSet4 at hbp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r1 r2 hx hj he
    apply hbp
    exact Or.inl ⟨r1, r2, hx, hj, he⟩
  · intro r1 r2 hx hv he
    apply hbp
    exact Or.inr (Or.inl ⟨r1, r2, hx, hv, he⟩)
  · intro r1 r2 hu hj he
    apply hbp
    exact Or.inr (Or.inr (Or.inl ⟨r1, r2, hu, hj, he⟩))
  · intro r1 r2 hu hv he
    apply hbp
    exact Or.inr (Or.inr (Or.inr ⟨r1, r2, hu, hv, he⟩))

lemma labVal_launch_eq_of_noTie4 {x j u v : WithBot ℝ} {bp : ℝ}
    (hnt : NoTie4 x j u v bp) :
    labVal (max x u) (max j v) bp =
      (if max x (j + (bp : WithBot ℝ)) < max u (v + (bp : WithBot ℝ))
        then labVal u v bp else labVal x j bp) := by
  obtain ⟨hnt1, hnt2, hnt3, hnt4⟩ := hnt
  have hnt := And.intro hnt1 (And.intro hnt2 (And.intro hnt3 hnt4))
  cases x with
  | bot =>
      cases u with
      | bot =>
          cases j with
          | bot =>
              cases v with
              | bot =>
                  clear hnt hnt1 hnt2 hnt3 hnt4
                  by_cases hR : max ⊥ (⊥ + (bp : WithBot ℝ)) < max ⊥ (⊥ + (bp : WithBot ℝ))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
              | coe vb =>
                  clear hnt hnt1 hnt2 hnt3 hnt4
                  by_cases hR : max ⊥ (⊥ + (bp : WithBot ℝ)) < max ⊥ ((vb : WithBot ℝ) + (bp : WithBot ℝ))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
          | coe jb =>
              cases v with
              | bot =>
                  clear hnt hnt1 hnt2 hnt3 hnt4
                  by_cases hR : max ⊥ ((jb : WithBot ℝ) + (bp : WithBot ℝ)) < max ⊥ (⊥ + (bp : WithBot ℝ))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
              | coe vb =>
                  clear hnt hnt1 hnt2 hnt3 hnt4
                  by_cases hR : max ⊥ ((jb : WithBot ℝ) + (bp : WithBot ℝ)) < max ⊥ ((vb : WithBot ℝ) + (bp : WithBot ℝ))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
      | coe ub =>
          cases j with
          | bot =>
              cases v with
              | bot =>
                  clear hnt hnt1 hnt2 hnt3 hnt4
                  by_cases hR : max ⊥ (⊥ + (bp : WithBot ℝ)) < max (ub : WithBot ℝ) (⊥ + (bp : WithBot ℝ))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
              | coe vb =>
                  have hn3 : bp < ub - vb ∨ ub - vb < bp := lt_or_gt_of_ne (hnt.2.2.2 ub vb rfl rfl)
                  clear hnt hnt1 hnt2 hnt3 hnt4
                  by_cases hR : max ⊥ (⊥ + (bp : WithBot ℝ)) < max (ub : WithBot ℝ) ((vb : WithBot ℝ) + (bp : WithBot ℝ))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      (rcases hn3 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      (rcases hn3 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      (rcases hn3 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      (rcases hn3 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
          | coe jb =>
              cases v with
              | bot =>
                  have hn2 : bp < ub - jb ∨ ub - jb < bp := lt_or_gt_of_ne (hnt.2.2.1 ub jb rfl rfl)
                  clear hnt hnt1 hnt2 hnt3 hnt4
                  by_cases hR : max ⊥ ((jb : WithBot ℝ) + (bp : WithBot ℝ)) < max (ub : WithBot ℝ) (⊥ + (bp : WithBot ℝ))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      (rcases hn2 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      (rcases hn2 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      (rcases hn2 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      (rcases hn2 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
              | coe vb =>
                  have hn2 : bp < ub - jb ∨ ub - jb < bp := lt_or_gt_of_ne (hnt.2.2.1 ub jb rfl rfl)
                  have hn3 : bp < ub - vb ∨ ub - vb < bp := lt_or_gt_of_ne (hnt.2.2.2 ub vb rfl rfl)
                  clear hnt hnt1 hnt2 hnt3 hnt4
                  by_cases hR : max ⊥ ((jb : WithBot ℝ) + (bp : WithBot ℝ)) < max (ub : WithBot ℝ) ((vb : WithBot ℝ) + (bp : WithBot ℝ))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      (rcases hn2 with hhn | hhn) <;> (rcases hn3 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      (rcases hn2 with hhn | hhn) <;> (rcases hn3 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      (rcases hn2 with hhn | hhn) <;> (rcases hn3 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      (rcases hn2 with hhn | hhn) <;> (rcases hn3 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
  | coe xb =>
      cases u with
      | bot =>
          cases j with
          | bot =>
              cases v with
              | bot =>
                  clear hnt hnt1 hnt2 hnt3 hnt4
                  by_cases hR : max (xb : WithBot ℝ) (⊥ + (bp : WithBot ℝ)) < max ⊥ (⊥ + (bp : WithBot ℝ))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
              | coe vb =>
                  have hn1 : bp < xb - vb ∨ xb - vb < bp := lt_or_gt_of_ne (hnt.2.1 xb vb rfl rfl)
                  clear hnt hnt1 hnt2 hnt3 hnt4
                  by_cases hR : max (xb : WithBot ℝ) (⊥ + (bp : WithBot ℝ)) < max ⊥ ((vb : WithBot ℝ) + (bp : WithBot ℝ))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      (rcases hn1 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (vb + bp : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      (rcases hn1 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (vb + bp : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      (rcases hn1 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (vb + bp : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      (rcases hn1 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (vb + bp : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
          | coe jb =>
              cases v with
              | bot =>
                  have hn0 : bp < xb - jb ∨ xb - jb < bp := lt_or_gt_of_ne (hnt.1 xb jb rfl rfl)
                  clear hnt hnt1 hnt2 hnt3 hnt4
                  by_cases hR : max (xb : WithBot ℝ) ((jb : WithBot ℝ) + (bp : WithBot ℝ)) < max ⊥ (⊥ + (bp : WithBot ℝ))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      (rcases hn0 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      (rcases hn0 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      (rcases hn0 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      (rcases hn0 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> skip <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
              | coe vb =>
                  have hn0 : bp < xb - jb ∨ xb - jb < bp := lt_or_gt_of_ne (hnt.1 xb jb rfl rfl)
                  have hn1 : bp < xb - vb ∨ xb - vb < bp := lt_or_gt_of_ne (hnt.2.1 xb vb rfl rfl)
                  clear hnt hnt1 hnt2 hnt3 hnt4
                  by_cases hR : max (xb : WithBot ℝ) ((jb : WithBot ℝ) + (bp : WithBot ℝ)) < max ⊥ ((vb : WithBot ℝ) + (bp : WithBot ℝ))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      (rcases hn0 with hhn | hhn) <;> (rcases hn1 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (vb + bp : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      (rcases hn0 with hhn | hhn) <;> (rcases hn1 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (vb + bp : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      (rcases hn0 with hhn | hhn) <;> (rcases hn1 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (vb + bp : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      (rcases hn0 with hhn | hhn) <;> (rcases hn1 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (vb + bp : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
      | coe ub =>
          cases j with
          | bot =>
              cases v with
              | bot =>
                  clear hnt hnt1 hnt2 hnt3 hnt4
                  by_cases hR : max (xb : WithBot ℝ) (⊥ + (bp : WithBot ℝ)) < max (ub : WithBot ℝ) (⊥ + (bp : WithBot ℝ))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (ub : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (ub : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (ub : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      skip <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (ub : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
              | coe vb =>
                  have hn1 : bp < xb - vb ∨ xb - vb < bp := lt_or_gt_of_ne (hnt.2.1 xb vb rfl rfl)
                  have hn3 : bp < ub - vb ∨ ub - vb < bp := lt_or_gt_of_ne (hnt.2.2.2 ub vb rfl rfl)
                  clear hnt hnt1 hnt2 hnt3 hnt4
                  by_cases hR : max (xb : WithBot ℝ) (⊥ + (bp : WithBot ℝ)) < max (ub : WithBot ℝ) ((vb : WithBot ℝ) + (bp : WithBot ℝ))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      (rcases hn1 with hhn | hhn) <;> (rcases hn3 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (ub : ℝ))) <;> (by_cases hxant : ((xb : ℝ) < (vb + bp : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      (rcases hn1 with hhn | hhn) <;> (rcases hn3 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (ub : ℝ))) <;> (by_cases hxant : ((xb : ℝ) < (vb + bp : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      (rcases hn1 with hhn | hhn) <;> (rcases hn3 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (ub : ℝ))) <;> (by_cases hxant : ((xb : ℝ) < (vb + bp : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      (rcases hn1 with hhn | hhn) <;> (rcases hn3 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (ub : ℝ))) <;> (by_cases hxant : ((xb : ℝ) < (vb + bp : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
          | coe jb =>
              cases v with
              | bot =>
                  have hn0 : bp < xb - jb ∨ xb - jb < bp := lt_or_gt_of_ne (hnt.1 xb jb rfl rfl)
                  have hn2 : bp < ub - jb ∨ ub - jb < bp := lt_or_gt_of_ne (hnt.2.2.1 ub jb rfl rfl)
                  clear hnt hnt1 hnt2 hnt3 hnt4
                  by_cases hR : max (xb : WithBot ℝ) ((jb : WithBot ℝ) + (bp : WithBot ℝ)) < max (ub : WithBot ℝ) (⊥ + (bp : WithBot ℝ))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      (rcases hn0 with hhn | hhn) <;> (rcases hn2 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (ub : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      (rcases hn0 with hhn | hhn) <;> (rcases hn2 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (ub : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      (rcases hn0 with hhn | hhn) <;> (rcases hn2 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (ub : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      (rcases hn0 with hhn | hhn) <;> (rcases hn2 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (ub : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
              | coe vb =>
                  have hn0 : bp < xb - jb ∨ xb - jb < bp := lt_or_gt_of_ne (hnt.1 xb jb rfl rfl)
                  have hn1 : bp < xb - vb ∨ xb - vb < bp := lt_or_gt_of_ne (hnt.2.1 xb vb rfl rfl)
                  have hn2 : bp < ub - jb ∨ ub - jb < bp := lt_or_gt_of_ne (hnt.2.2.1 ub jb rfl rfl)
                  have hn3 : bp < ub - vb ∨ ub - vb < bp := lt_or_gt_of_ne (hnt.2.2.2 ub vb rfl rfl)
                  clear hnt hnt1 hnt2 hnt3 hnt4
                  by_cases hR : max (xb : WithBot ℝ) ((jb : WithBot ℝ) + (bp : WithBot ℝ)) < max (ub : WithBot ℝ) ((vb : WithBot ℝ) + (bp : WithBot ℝ))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      (rcases hn0 with hhn | hhn) <;> (rcases hn1 with hhn | hhn) <;> (rcases hn2 with hhn | hhn) <;> (rcases hn3 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (ub : ℝ))) <;> (by_cases hxant : ((xb : ℝ) < (vb + bp : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      (rcases hn0 with hhn | hhn) <;> (rcases hn1 with hhn | hhn) <;> (rcases hn2 with hhn | hhn) <;> (rcases hn3 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (ub : ℝ))) <;> (by_cases hxant : ((xb : ℝ) < (vb + bp : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                  · simp only [hR, reduceIte]
                    apply optBool_eq_of
                    · rw [labVal_none_iff, labVal_none_iff]
                      (rcases hn0 with hhn | hhn) <;> (rcases hn1 with hhn | hhn) <;> (rcases hn2 with hhn | hhn) <;> (rcases hn3 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (ub : ℝ))) <;> (by_cases hxant : ((xb : ℝ) < (vb + bp : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))
                    · rw [labVal_false_iff, labVal_false_iff]
                      (rcases hn0 with hhn | hhn) <;> (rcases hn1 with hhn | hhn) <;> (rcases hn2 with hhn | hhn) <;> (rcases hn3 with hhn | hhn) <;> (try simp only [wb_max_add, ne_eq, wb_max_eq_bot_iff, wb_add_bot_iff, max_lt_iff, lt_max_iff, WithBot.bot_add, ← WithBot.coe_add, WithBot.coe_lt_coe, wb_bot_eq_bot, wb_bot_eq_coe, wb_coe_eq_bot, wb_bot_lt_bot_eq, wb_bot_lt_coe_eq, wb_coe_lt_bot_eq, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, not_true_eq_false, not_false_eq_true, not_true, not_false, reduceIte] at hR ⊢) <;> (by_cases hxant : ((xb : ℝ) < (ub : ℝ))) <;> (by_cases hxant : ((xb : ℝ) < (vb + bp : ℝ))) <;> aesop (add safe tactic (by linarith)) (add 50% tactic (by linarith))


/-- Pointwise label after launch from `launchArr` on `dA, dJ` equals `launchLab`
for every site `y` when the four local `NoTie4` conditions hold at `y`. -/
lemma launchLabel_eq_of_noTie4 (dA dJ : ℤ → WithBot ℝ) (a y : ℤ) (bp : ℝ)
    (hnt : NoTie4 (dA y) (dJ y) (dA a) (dJ a) bp) :
    labVal (PriceSample.launchArr a dA y) (PriceSample.launchArr a dJ y) bp =
      PriceSample.launchLab a (fun z => max (dA z) (dJ z + (bp : WithBot ℝ)))
        (fun z => labVal (dA z) (dJ z) bp) y := by
  by_cases hy1 : y = a - 1
  · subst y
    rw [launchArr_ne_of_ne (by omega) (Or.inl rfl), launchArr_ne_of_ne (by omega) (Or.inl rfl)]
    have h := labVal_launch_eq_of_noTie4 hnt
    simpa [PriceSample.launchLab] using h
  · by_cases hy3 : y = a + 1
    · subst y
      rw [launchArr_ne_of_ne (by omega) (Or.inr rfl), launchArr_ne_of_ne (by omega) (Or.inr rfl)]
      have h := labVal_launch_eq_of_noTie4 hnt
      simpa [PriceSample.launchLab] using h
    · by_cases hya : y = a
      · subst y
        rw [launchArr_at, launchArr_at, labVal_add_one_pair]
        simp [PriceSample.launchLab]
      · rw [launchArr_far hya hy1 hy3, launchArr_far hya hy1 hy3]
        simp [PriceSample.launchLab, hy1, hy3]

end TetrominoDeposition.Exchange.PriceIdentity
