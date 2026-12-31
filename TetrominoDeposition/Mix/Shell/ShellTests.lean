/-
Le Chen. L:mix-shell, the tests of the shells: those of L:mix-cost and those for the path that
stays, taken together. They give the variables U_I, and a field that passes has the bounds of
E:mix-53 and of E:mix-58 in the shell. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.CostTests
public import TetrominoDeposition.Mix.Shell.StayTests

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Cell (RecordZ AxisZ stored)
open Shells (Layer Endpoints IsLayer)
open Shells.Variables (Band side span precision precision_ge)

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

variable {X} in
/-- Two families of tests may be asked at once. The constants of the tails add. -/
lemma Tests.inter {C₁ C₂ : ℝ} {E₁ E₂ : Band → ℕ → ℕ → Set RecordZ} (hC₁ : 1 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h₁ : ∀ I n k, MeasurableSet (E₁ I n k)) (h₂ : ∀ I n k, MeasurableSet (E₂ I n k))
    (t₁ : ∀ I n k, (X.law.map (stored X.N X.B)).real {x | ageCrop X I x ∉ E₁ I n k} ≤
      C₁ * Real.exp (-precision n k))
    (t₂ : ∀ I n k, (X.law.map (stored X.N X.B)).real {x | ageCrop X I x ∉ E₂ I n k} ≤
      C₂ * Real.exp (-precision n k)) :
    Tests X (C₁ + C₂) fun I n k => E₁ I n k ∩ E₂ I n k := by
  have := Cell.stored_prob X.clocks
  refine ⟨by linarith, fun I n k => (h₁ I n k).inter (h₂ I n k), fun I n k => ?_⟩
  rw [add_mul]
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add (t₁ I n k) (t₂ I n k)))
  refine measureReal_mono fun x hx => ?_
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
  exact hx h

/-- What the tests of the shell I give for the paths of the field Y with the budget u, at zero. -/
structure ShellPassed (A : ℝ → ℝ) (t₀ qs lam ε C : ℝ) (p : ℕ) (I : Band) (u : ℝ) (Y : AxisZ) :
    Prop where
  costs : ShellCosts X A t₀ qs lam ε C p I u Y
  stay : ∀ a b, IsLayer none a → IsLayer none b → InShell X I a b → ∀ x : ℤ,
    ∃ l, Endpoints Y none a b x x l ∧ l.Confined none {x} ∧ historyCost X l ≤
      35 * (ageBetween X a b + u + 4 * Real.log (2 + span I) + 4 * Real.log (2 + |(x:ℝ)|))

/-- **The tests of L:mix-shell and the variables they give.** From the first age t₀ on, for each
accuracy and cutoff age, almost surely every assigned field that passes the test of I, n, k has the
bounds of E:mix-53 and E:mix-58 in I with the budget `precision n k`. The price 35 of a stay is
absolute. C is the constant of L:mix-cost, C' that of the tail. -/
theorem shell_readers (H : UniformCosts.{v}) :
    ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∃ (p : ℕ) (r₀ : ℝ), 1 ≤ p ∧ t₀ ≤ r₀ ∧
      ∀ rs : ℝ, r₀ ≤ rs → ∃ C C' : ℝ, 1 ≤ C ∧ 1 ≤ C' ∧
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
        (∃ A, ScaleFrom X t₀ A) ∧ ∀ A : ℝ → ℝ, ScaleFrom X t₀ A →
          let qs := A rs ^ 2 / rs
          (∃ lam, Supports X qs lam) ∧ ∀ lam : ℝ, Supports X qs lam → ∀ D : ℝ,
            ∃ E : Band → ℕ → ℕ → Set RecordZ, Tests X C' E ∧
              ShellReaders X A t₀ D (2 * C' * Real.exp 1) (reader A t₀ D E) ∧
              ∀ᵐ w ∂fourLaw X, ∀ L i I n k, ageHalf X I (assigned X A t₀ D L i w) ∈ E I n k →
                ShellPassed X A t₀ qs lam ε C p I (precision n k) (assigned X A t₀ D L i w) := by
  obtain ⟨t₀, ht, H⟩ := cost_readers H
  refine ⟨t₀, ht, fun ε h1 h2 => ?_⟩
  obtain ⟨p, r₀, hp, hr, H⟩ := H ε h1 h2
  refine ⟨p, r₀, hp, hr, fun rs hs => ?_⟩
  obtain ⟨C, hC, H⟩ := H rs hs
  have h0 := stayConst_nonneg
  refine ⟨C, C + stayConst, hC, by linarith, fun S _ X => ⟨(H S X).1, fun A hA => ?_⟩⟩
  intro qs
  refine ⟨((H S X).2 A hA).1, fun lam hl D => ?_⟩
  obtain ⟨E, hE, -, hw⟩ := ((H S X).2 A hA).2 lam hl D
  have hT := Tests.inter hC h0 hE.meas (fun I n k => stayTest_meas X I (precision n k)) hE.tail
    fun I n k => stay_tail X I (precision n k)
  refine ⟨_, hT, readers_of A t₀ D hT, ?_⟩
  filter_upwards [hw, sound_ae X A t₀ D] with w h3 h4 L i I n k h5
  refine ⟨h3 L i I n k h5.1, fun a b ha hb hi x => ?_⟩
  obtain ⟨l, h6, h7, h8⟩ := stay_costs X (zero_le_one.trans (precision_ge n k)) (h4 L i)
    (h4.axis X L i).1 h5.2 ha hb hi x
  refine ⟨l, h6, h7, h8.trans_eq ?_⟩
  unfold stayBudget
  ring

end TetrominoDeposition.Mix.Shell
