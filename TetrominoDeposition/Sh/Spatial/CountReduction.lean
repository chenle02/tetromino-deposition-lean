/-
Le Chen. Conditional reduction, D. The input below consists of two estimates at one
site and one choice. No construction of the successful replacements or failure events occurs
here.
-/
module

public import TetrominoDeposition.Sh.Spatial.CountAbsorb

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.AnchorMoment

open Graphical

universe u

open Cell.FixedCount (budget charge)

/-- Resolve the count at every real order from the estimates at one
site for each deterministic replacement, all in the original law.
Both mechanisms may have their own polynomial budgets. The common
winner W on the successful side has to precede the choice of i. -/
theorem count_of_charges (hw : WordLaw) (hm : PathMaxima) (hs : ScoreMaxima)
    (hrd : AnchorReader.{u}) (ha : AnchorMoments.{u})
    {lam ω : ℝ} (hl : 0 < lam) (hl' : lam < 1) (how : ω < lam/2)
    (hcost : ∀ j : ℕ, ∃ A E B D c H U p : ℝ,
      1 ≤ A ∧ 1 ≤ E ∧ 1 ≤ B ∧ 1 ≤ D ∧ 0 < c ∧ 1 ≤ H ∧ 0 ≤ U ∧ 0 ≤ p ∧
      ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (M : S → Counts), Clocks P M → ∀ t r : Time, r ≤ t → ∀ h : ℝ, H ≤ h →
          U*h^p < (r:ℝ) →
          let d := budget A h
          let m := fun l : ℕ => budget E ((2:ℝ)^l)
          let Z := fun w => count (M w) t r h
          ∃ W : S → ℤ, ∀ i : ℤ, ∃ (G : Fin d → Set S) (F : (l : ℕ) → Fin (m l) → Set S),
            (∀ q, NullMeasurableSet (G q) P) ∧ (∀ l q, NullMeasurableSet (F l q) P) ∧
            (∀ᵐ w ∂P, i ∈ sites (M w) t r h ↔
              (∃ q, w ∈ G q) ∨ ∃ l : ℕ, h ≤ D*2^l ∧ ∃ q, w ∈ F l q) ∧
            (∀ q, charge P (G q) Z 0 j ≤ ENNReal.ofReal (A * Real.exp (A*h^(1-lam))) *
              byWinner P M t r j (B*h) W d i) ∧
            (∀ l : ℕ, h ≤ D*2^l → ∀ q, charge P (F l q) Z 0 j ≤
              ENNReal.ofReal (E * Real.exp (-c * ((2:ℝ)^l)^(1-ω))) *
                byWitness P M t r j (D*2^l) (m l) i)) :
    ∃ C : ℝ → ℝ, (∀ q, 1 ≤ q → 0 < C q) ∧ AnchorCountMoments.{u} (lam/2) C := by
  have allj := orders_of_sums hw hm hs hrd ha
    (show 0 < 1 - lam/2 by linarith) (show 1-lam ≤ 1-lam/2 by linarith)
    (show 1-lam/2 < 1-ω by linarith) (by
      intro j
      obtain ⟨A,E,B,D,c,H,U,p,hA,hE,hB,hD,hc,hH,hU,hp,hpieces⟩ := hcost j
      refine ⟨A,E,B,D,c,H,U,p,hA,hE,hB,hD,hc,hH,hU,hp,?_⟩
      intro S _ P _ M hM t r hr h hh hlong
      obtain ⟨W,hW⟩ := hpieces S P M hM t r hr h hh hlong
      refine sum_charges hw hm hrd hM hA hE W ?_
      intro i
      obtain ⟨G,F,hg,hf,hcov,hwin,hbad⟩ := hW i
      exact pieces hw hm hrd hM W i G F hg hf hcov hwin hbad)
  refine count_of_large_ages hw hm hs hrd ha (by linarith) ?_
  intro j hj
  obtain ⟨C,hC,hb⟩ := allj j
  refine ⟨1,0,0,C,le_rfl,le_rfl,le_rfl,zero_lt_one.trans_le hC,?_⟩
  intro S _ P _ M hM t r hr h hh _
  have hu := hb S P M hM t r hr h hh
  rw [(mass_integral hw hm hs hrd ha hM hr hj h).1] at hu
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hu

end TetrominoDeposition.Sh.AnchorMoment
