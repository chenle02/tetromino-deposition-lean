/-
Le Chen. The full displacement penalty on a wider interval of terminals. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SpreadFull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram

universe v

/-- Pick N for the enlarged coefficient 8*K. Then 8*N boxes are covered
at the original scale, at twice the requested exponential rate. -/
lemma fine_tail_cover {k K : ℝ} (hc : 0 < k) (hK : 0 < K) :
    ∃ Q : ℝ, 4 ≤ Q ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
      {u r l D ξ : ℝ}, X.KernelInput → X.Tails k K u r l D ξ →
      0 ≤ r → 0 < l → 0 < D → ∀ z : ℝ, 1 ≤ z → ∀ F : Finset ℤ,
      (∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ Q*(D/l)) →
      X.law.real {ω | ∃ y ∈ F, ∃ x q, X.HasScore 0 r u x y ω q ∧
        z*Q/4*D < q - r*X.speed u + l/2 * |(x:ℝ)-y-ξ*r|} ≤
        Real.exp 6 * Real.exp (-(2*z)) := by
  obtain ⟨N,hN,hs⟩ := spread_full_size hc (by positivity : 0 < 8*K)
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  refine ⟨8*(N:ℝ),by linarith only [hn],?_⟩
  intro Ω _ X u r l D ξ hk ht hr hl hD z hz F hF
  have hz' : 1 ≤ 2*z := by linarith only [hz]
  have hnz := one_le_mul_of_one_le_of_one_le hz' hn
  let E (y : ℤ) := {ω | ∃ x q, X.HasScore 0 r u x y ω q ∧
    2*z*N*D < q - r*X.speed u + l/2 * |(x:ℝ)-y-ξ*r|}
  have he (G : Finset ℤ) (hG : ∀ i ∈ G, ∀ j ∈ G, (i:ℝ)-j ≤ D/l) :
      X.law.real {ω | ∃ y ∈ G, ω ∈ E y} ≤ K*Real.exp (-k*(2*z*N)) :=
    tails_piece hk ht hr hl hD le_rfl ⟨hr,le_rfl⟩ hnz G hG
  have hF' : ∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ ((8*N:ℕ):ℝ)*(D/l) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hF
  rw [show z*(8*(N:ℝ))/4 = 2*z*N by ring]
  refine (spread (div_pos hD hl) (by omega : 1 ≤ 8*N) E he F hF').trans ?_
  refine le_trans (le_of_eq ?_) (hs (2*z) hz')
  rw [Nat.cast_mul,Nat.cast_ofNat]
  ring

end TetrominoDeposition.Ages.Diagram
