/-
Le Chen. The search over 1, 2, 4, …, 2ⁿ windows. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Search.HitEnds
public import TetrominoDeposition.Cell.TwoProfiles.Search.FirstSuccess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Real

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell Endgame

universe u

/-- The rate κ depends only on the constants c, C of the two choices. Given
the choices at durations t/2ᵏ for k ≤ n, with scales β k ≤ b and
m ≤ (c/2) 2ᵏ (β k)², there are an event A, a size 2ᵏ of bounded mean and a
start x, all measurable, such that A fails with probability at most
4 e^{-κ 2ⁿ} and on A, for good clocks, x reaches 0 and m with flat losses at
most the cost at that size. -/
theorem search {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
      {F : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ} {t : Time} {v b : ℝ} {β : ℕ → ℝ} {m n : ℕ},
      MarkedClocks α P N M → 0 < m →
      (∀ k ≤ n, 0 < β k ∧ β k ≤ b ∧
        StepFacts P N M (F k) (t / (2 ^ k : ℕ)) v (β k) c C ∧
        (m:ℝ) ≤ c / 2 * (2 ^ k : ℕ) * β k ^ 2) →
      ∃ (A : Set (Ω × (ℕ → ℝ))) (k : Ω × (ℕ → ℝ) → ℕ) (x : Ω × (ℕ → ℝ) → ℤ),
        MeasurableSet A ∧ Measurable k ∧ Measurable x ∧
        (P.prod coins).real Aᶜ ≤ 4 * exp (-(κ * 2 ^ n)) ∧
        Integrable (fun p => (2:ℝ) ^ k p) (P.prod coins) ∧
        (∫ p, (2:ℝ) ^ k p ∂(P.prod coins)) ≤ 1 + 32 / κ ^ 2 ∧
        ∀ p ∈ A, good (N p.1) →
          passage (N p.1) (marks (M p.1)) 0 t (x p) 0 ≠ ⊥ ∧
          passage (N p.1) (marks (M p.1)) 0 t (x p) m ≠ ⊥ ∧
          height (N p.1) (M p.1) t 0 0 - fromStart (N p.1) (marks (M p.1)) t (x p) 0 ≤
            endCost N M t m v (b / c * ((C + 1) * 2 ^ k p)) p.1 ∧
          height (N p.1) (M p.1) t m 0 - fromStart (N p.1) (marks (M p.1)) t (x p) m ≤
            endCost N M t m v (b / c * ((C + 1) * 2 ^ k p)) p.1 := by
  obtain ⟨κ, hκ, hatt⟩ := attempt.{u} hc hC
  refine ⟨κ, hκ, ?_⟩
  intro Ω _ P _ N M α F t v b β m n hm hm0 hall
  classical
  let S : ℕ → Set (Ω × (ℕ → ℝ)) := fun k =>
    if k ≤ n then hit (F k) (t / (2 ^ k : ℕ)) v (β k) c C N M m (2 ^ k) else ∅
  have hSk : ∀ k ≤ n, S k = hit (F k) (t / (2 ^ k : ℕ)) v (β k) c C N M m (2 ^ k) :=
    fun k hk => by simp only [S, hk, ite_true]
  have hS : ∀ k, MeasurableSet (S k) := fun k => by
    by_cases hk : k ≤ n
    · rw [hSk k hk]; exact hit_meas hm (hall k hk).2.2.1.1 m _
    · simp only [S, hk, ite_false]; exact MeasurableSet.empty
  have hf : ∀ k ≤ n, (P.prod coins).real (S k)ᶜ ≤ 4 * exp (-(κ * 2 ^ k)) := fun k hk => by
    obtain ⟨h1, -, h3, h4⟩ := hall k hk
    rw [hSk k hk]
    have := hatt hm h1 h3 m (2 ^ k) h4
    simpa using this
  obtain ⟨A, k, hA, hk, hle, hs, hfail, hi, hmean⟩ :=
    first_success (P := P.prod coins) hS (by norm_num : (0:ℝ) ≤ 4) hκ n hf
  let X : ℕ → Ω × (ℕ → ℝ) → ℤ := fun i p => if i ≤ n then
    (onSpace (F i false) (t / (2 ^ i : ℕ))
      (shortfall c (β i) ((t / (2 ^ i : ℕ) : Time) * v)) N M (2 ^ i) m p).1 else 0
  have hX : ∀ i, Measurable (X i) := fun i => by
    by_cases hin : i ≤ n
    · simp only [X, hin, ite_true]
      exact (onSpace_meas hm ((hall i hin).2.2.1.1 false) _ _).fst
    · simp only [X, hin, ite_false]; exact measurable_const
  have hXj : Measurable (fun q : ℕ × (Ω × (ℕ → ℝ)) => X q.1 q.2) :=
    measurable_from_prod_countable_right hX
  refine ⟨A, k, fun p => X (k p) p, hA, hk, hXj.comp (hk.prodMk measurable_id), hfail, hi,
    hmean.trans (le_of_eq (by ring)), fun p hp hn => ?_⟩
  have hkn := hle p
  obtain ⟨h1, h2, -, -⟩ := hall (k p) hkn
  have hpS := hs p hp
  rw [hSk _ hkn] at hpS
  obtain ⟨e1, e2, e3, e4⟩ := hit_ends hc hC h1 hm0 (by positivity) hn hpS
  have hx : X (k p) p = (onSpace (F (k p) false) (t / (2 ^ k p : ℕ))
      (shortfall c (β (k p)) ((t / (2 ^ k p : ℕ) : Time) * v)) N M (2 ^ k p) m p).1 := by
    simp only [X, hkn, ite_true]
  have hcost : endCost N M t m v (β (k p) / c * ((C + 1) * (2 ^ k p : ℕ))) p.1 ≤
      endCost N M t m v (b / c * ((C + 1) * 2 ^ k p)) p.1 := by
    unfold endCost
    push_cast
    gcongr
  simp only [hx]
  exact ⟨e1, e2, e3.trans hcost, e4.trans hcost⟩

end TetrominoDeposition.Cell.TwoProfiles
