/-
Le Chen. The three kinds of tests on the mesh, as families of `TestFamily`:
the routes in short boxes (`RedrawBound`), the sites reached (`ReachTest`), and the best rewards
in space (`UniformSpatialSlope` at slope one).
-/
module

public import TetrominoDeposition.Mix.TestFamily
public import TetrominoDeposition.Mix.LevelRange
public import TetrominoDeposition.Mix.LocalClosure
public import TetrominoDeposition.Mix.CoverMotionTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.SpatialTest Cell.BoxRedraw

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {om h ρ K c₀ : ℝ} {r : Time} {n : ℕ}

/-- A bound that is exponentially small in the radius is one in its power. -/
lemma linear_pays {K' c c' D p : ℝ} (hD : 1 ≤ D) (h0 : 0 < om) (hK : K' ≤ K) (hK' : 0 ≤ K')
    (hc : 0 ≤ c) (hcc : c * D ≤ c') (hp : p ≤ K' * Real.exp (-c')) :
    p ≤ K * Real.exp (-(c * D ^ (1 - om))) := by
  have g : D ^ (1 - om) ≤ D :=
    (Real.rpow_le_rpow_of_exponent_le hD (by linarith)).trans_eq (Real.rpow_one D)
  have := mul_le_mul_of_nonneg_left g hc
  exact hp.trans (mul_le_mul hK (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
    (hK'.trans hK))

lemma back_age {b : Time} (hb : b ≤ r) : r - (r - b) = b := tsub_tsub_cancel_of_le hb

/-- The tests of `RedrawBound` at finitely many places. -/
theorem calm_tests (hh : 1 ≤ h) (hρ : 0 < ρ) (hK : 3 ≤ K) (h0 : 0 < om) (h1 : om < 1) {ι : Type}
    (J : Finset ι) (x : ι → ℤ) (A B : ι → Time) (R : ι → ℝ) (card : (J.card : ℝ) ≤ K * h ^ n)
    (ok : ∀ j ∈ J, 1 ≤ R j ∧ ρ * h ≤ R j ∧ A j ≤ B j ∧ B j ≤ r ∧ ((B j:ℝ) - A j) ≤ 2 * R j) :
    Tests X om h r ρ (K + K * ρ⁻¹ ^ n) (3/31/2) n fun k ω => ∀ j ∈ J,
      RedrawTest (R j) (A j) (B j) {k + x j} (eClocks X ω) (sNoise X ω) := by
  classical
  have ev : ∀ (j : ι) (i : ℤ), ∃ F : Set (nearSites (R j) {i} → Time → ℕ × ℝ), j ∈ J →
      MeasurableSet F ∧
      (∀ᵐ ω ∂X.law, ¬ RedrawTest (R j) (A j) (B j) {i} (eClocks X ω) (sNoise X ω) →
        clocksOf X.N X.B ω ∈ boxTest X (nearSites (R j) {i}) (A j) (B j) F) ∧
      X.law.real {ω | clocksOf X.N X.B ω ∈ boxTest X (nearSites (R j) {i}) (A j) (B j) F} ≤
        3 * Real.exp (-(3 * R j)) := by
    intro j i
    by_cases hj : j ∈ J
    · obtain ⟨a1,-,a3,-,a5⟩ := ok j hj
      obtain ⟨F,f1,f2,f3⟩ := redraw_event (Y := {i}) (Bridge.noise_law X).toStickyNoise a1 a3 a5
      have loc := box_local X (nearSites (R j) {i}) a3
      refine ⟨F,fun _ => ⟨f1,?_,?_⟩⟩
      · filter_upwards [f2, loc] with ω g1 g2 g3
        exact (g2 F).2 (g1 g3)
      · refine le_trans (le_of_eq (measureReal_congr ?_)) (f3.trans (le_of_eq (by simp)))
        filter_upwards [loc] with ω g
        exact g F
    · exact ⟨∅,fun h => (hj h).elim⟩
  choose F hF using ev
  refine tests_of_one (D := fun j => 31 * R j) (v := fun j => r - B j)
    (T := fun j i => if j ∈ J then boxTest X (nearSites (R j) {i}) (A j) (B j) (F j i) else ∅)
    (x := x) hh hρ (by linarith) (by norm_num) h0 h1 J card ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨a1,a2,-⟩ := ok j hj
    exact ⟨by linarith,by linarith,tsub_le_self⟩
  · intro j hj i
    obtain ⟨a1,-,a3,a4,a5⟩ := ok j hj
    simp only [hj, ite_true]
    rw [back_age a4]
    refine (boxTest_local X (hF j i hj).1).mono (strip_grow X ?_ ?_ le_rfl)
    · rintro z ⟨y,hy,hz⟩
      rw [Finset.mem_singleton] at hy
      subst hy
      exact hz.trans (by linarith)
    · rw [tsub_le_iff_right, ← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ (by linarith)]
      linarith
  · intro j hj i
    simp only [hj, ite_true]
    exact linear_pays (by linarith [(ok j hj).1]) h0 hK (by norm_num) (by norm_num)
      (by linarith) (hF j i hj).2.2
  · have all : ∀ᵐ ω ∂X.law, ∀ j ∈ J, ∀ i : ℤ,
        ¬ RedrawTest (R j) (A j) (B j) {i} (eClocks X ω) (sNoise X ω) →
          clocksOf X.N X.B ω ∈ boxTest X (nearSites (R j) {i}) (A j) (B j) (F j i) := by
      rw [Filter.eventually_all_finset]
      exact fun j hj => ae_all_iff.2 fun i => (hF j i hj).2.1
    filter_upwards [all] with ω hω k hk j hj
    by_contra hno
    exact hk j hj (by simpa only [hj, ite_true] using hω j hj _ hno)

/-- The tests of `ReachTest` at finitely many places. -/
theorem reach_tests.{v} {S : Type v} [MeasurableSpace S] {X : Diagram S} (hT : ReachTest.{v})
    (hh : 1 ≤ h) (hρ : 0 < ρ) (hK : 2 ≤ K) (h0 : 0 < om) (h1 : om < 1) {ι : Type}
    (J : Finset ι) (x : ι → ℤ) (A B : ι → Time) (m : ι → ℕ) (card : (J.card : ℝ) ≤ K * h ^ n)
    (ok : ∀ j ∈ J, 1 ≤ (B j:ℝ) - A j ∧ ρ * h ≤ (B j:ℝ) - A j ∧ B j ≤ r ∧
      2 * (m j:ℝ) ≤ (B j:ℝ) - A j) :
    Tests X om h r ρ (K + K * ρ⁻¹ ^ n) (1/8/2) n fun k ω => ∀ j ∈ J, ∀ z : ℤ,
      |(z:ℝ) - (k + x j : ℤ)| ≤ m j → ∃ (c : List ℤ) (q : ℝ),
        NoiseRoute X.d (eClocks X ω) (sNoise X ω) (A j) true (B j) (k + x j) c z q := by
  classical
  have le {j : ι} (hj : j ∈ J) : A j ≤ B j := by
    rw [← NNReal.coe_le_coe]; linarith [(ok j hj).1]
  have ev : ∀ (j : ι) (i : ℤ), ∃ G : Set ClockField, j ∈ J →
      IsLocal (strip (closeSites i (m j)) (X.physical (A j)) (X.physical (B j))) G ∧
      X.law {ω | clocksOf X.N X.B ω ∈ G} ≤
        ENNReal.ofReal (2 * Real.exp (-((B j:ℝ) - A j) / 8)) ∧
      ∀ᵐ ω ∂X.law, clocksOf X.N X.B ω ∉ G → ∀ z : ℤ, |(z:ℝ) - i| ≤ m j →
        ∃ (c : List ℤ) (q : ℝ),
          NoiseRoute X.d (eClocks X ω) (sNoise X ω) (A j) true (B j) i c z q := by
    intro j i
    by_cases hj : j ∈ J
    · obtain ⟨G,hG⟩ := hT S X i (A j) (B j) (m j) (le hj) (ok j hj).2.2.2
      exact ⟨G,fun _ => hG⟩
    · exact ⟨∅,fun h => (hj h).elim⟩
  choose G hG using ev
  refine tests_of_one (D := fun j => (B j:ℝ) - A j) (v := fun j => r - B j) (T := G)
    (x := x) hh hρ (by linarith) (by norm_num) h0 h1 J card ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨a1,a2,-⟩ := ok j hj
    exact ⟨a1,a2,tsub_le_self⟩
  · intro j hj i
    obtain ⟨a1,-,a3,a4⟩ := ok j hj
    rw [back_age a3]
    refine (hG j i hj).1.mono (strip_grow X (fun z hz => ?_) ?_ le_rfl)
    · exact le_trans (show |(z:ℝ) - i| ≤ m j from hz)
        (by linarith [(Nat.cast_nonneg (m j) : (0:ℝ) ≤ m j)])
    · rw [tsub_le_iff_right, ← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ (by linarith)]
      linarith
  · intro j hj i
    refine linear_pays (K' := 2) (c' := ((B j:ℝ) - A j) / 8) (ok j hj).1 h0 hK (by norm_num)
      (by norm_num) (by linarith) ?_
    rw [← neg_div]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hG j i hj).2.1
  · have all : ∀ᵐ ω ∂X.law, ∀ j ∈ J, ∀ i : ℤ, clocksOf X.N X.B ω ∉ G j i →
        ∀ z : ℤ, |(z:ℝ) - i| ≤ m j → ∃ (c : List ℤ) (q : ℝ),
          NoiseRoute X.d (eClocks X ω) (sNoise X ω) (A j) true (B j) i c z q := by
      rw [Filter.eventually_all_finset]
      exact fun j hj => ae_all_iff.2 fun i => (hG j i hj).2.2
    filter_upwards [all] with ω hω k hk j hj
    exact hω j hj _ (hk j hj)

/-- The spatial tests at slope one at finitely many places: age t j, distance u j. -/
theorem space_tests.{v} {S : Type v} [MeasurableSpace S] {X : Diagram S} {C c p : ℝ}
    (hU : ∀ α : unitInterval, 0 < (α : ℝ) → ∀ b : ℝ, 0 < b → b ≤ 1 →
        ∀ (t : Time) (i : ℤ) (m : ℕ), 1 ≤ m → ∀ x : ℝ, 0 ≤ x →
          let Y : ℝ := (m : ℝ) + x
          let R : ℕ → ℝ := fun e => (2 : ℝ) ^ e * Y
          ∃ F : (e : ℕ) → Set (closeSites i (R e) → Time → ℕ × ℝ), (∀ e, MeasurableSet (F e)) ∧
            ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α →
              let box : (e : ℕ) → Set S := fun e =>
                {ω | boxInput (eClocks X) (sNoise X) (closeSites i (R e))
                  (t - (R e).toNNReal) t ω ∈ F e}
              (∀ᵐ ω ∂X.law, (∃ j : ℤ, |j - i| ≤ m ∧
                b * (m : ℝ) + x < |X.score 0 (t : ℝ) 0 j ω - X.score 0 (t : ℝ) 0 i ω|) →
                ∃ e, ω ∈ box e) ∧
              ∀ e, X.law.real (box e) ≤ C * Real.exp (-(c * b ^ p * (R e) ^ (1 - om))))
    (hh : 1 ≤ h) (hρ : 0 < ρ) (hK : 0 ≤ K) (hC : C ≤ K) (hc : 0 < c) (h0 : 0 < om) (h1 : om < 1)
    {ι : Type} (J : Finset ι) (x : ι → ℤ) (t : ι → Time) (u : ι → ℕ) (σ : ℝ) (hσ : ρ * h ≤ σ)
    (card : (J.card : ℝ) ≤ K * h ^ n) (ok : ∀ j ∈ J, 1 ≤ u j ∧ t j ≤ r) :
    Tests X om h r ρ (K + K * ρ⁻¹ ^ n) (c/2) n fun k ω => ∀ j ∈ J, ∀ z : ℤ,
      |(z:ℝ) - (k + x j : ℤ)| ≤ u j →
        |layerBest X.d (eClocks X ω) (sNoise X ω) true (t j) z -
          layerBest X.d (eClocks X ω) (sNoise X ω) true (t j) (k + x j)| ≤ u j + σ := by
  classical
  have hσ0 : 0 ≤ σ := le_trans (by positivity) hσ
  have ev : ∀ (j : ι) (i : ℤ), ∃ T : ℕ → Set ClockField, j ∈ J →
      (∀ e, IsLocal (strip (closeSites i (2 ^ e * (u j + σ)))
        (X.physical (t j - (2 ^ e * (u j + σ)).toNNReal : Time)) (X.physical (t j))) (T e)) ∧
      (∀ e, X.law.real {ω | clocksOf X.N X.B ω ∈ T e} ≤
        C * Real.exp (-(c * (2 ^ e * (u j + σ)) ^ (1 - om)))) ∧
      ∀ᵐ ω ∂X.law, (∀ e, clocksOf X.N X.B ω ∉ T e) → ∀ z : ℤ, |(z:ℝ) - i| ≤ u j →
        |layerBest X.d (eClocks X ω) (sNoise X ω) true (t j) z -
          layerBest X.d (eClocks X ω) (sNoise X ω) true (t j) i| ≤ u j + σ := by
    intro j i
    by_cases hj : j ∈ J
    · obtain ⟨F,f1,f2⟩ := hU X.α X.pos 1 one_pos le_rfl (t j) i (u j) (ok j hj).1 σ hσ0
      obtain ⟨f3,f4⟩ := f2 S X rfl
      have loc := ae_all_iff.2 fun e : ℕ => box_local X (closeSites i (2 ^ e * (u j + σ)))
        (tsub_le_self : t j - (2 ^ e * ((u j:ℝ) + σ)).toNNReal ≤ t j)
      refine ⟨fun e => boxTest X (closeSites i (2 ^ e * (u j + σ)))
        (t j - (2 ^ e * ((u j:ℝ) + σ)).toNNReal) (t j) (F e),
        fun _ => ⟨fun e => boxTest_local X (f1 e),fun e => ?_,?_⟩⟩
      · have g := f4 e
        rw [Real.one_rpow, mul_one] at g
        refine le_trans (le_of_eq (measureReal_congr ?_)) g
        filter_upwards [loc] with ω g
        exact g e (F e)
      · filter_upwards [f3, loc, layer_score X] with ω g1 g2 g3 g4 z hz
        rw [g3, g3]
        by_contra g5
        obtain ⟨e,he⟩ := g1 ⟨z,by exact_mod_cast hz,by rw [one_mul]; exact not_le.1 g5⟩
        exact g4 e ((g2 e (F e)).2 he)
    · exact ⟨fun _ => ∅,fun h => (hj h).elim⟩
  choose T hT using ev
  refine tests_of_mesh (D := fun j => (u j:ℝ) + σ) (v := fun j => r - t j)
    (T := fun e j i => T j i e) (x := x) hh hρ hK hc h0 h1 J card ?_ ?_ ?_ ?_
  · intro j hj
    have : (1:ℝ) ≤ u j := by exact_mod_cast (ok j hj).1
    exact ⟨by linarith,by linarith,tsub_le_self⟩
  · intro e j hj i
    rw [back_age (ok j hj).2]
    exact (hT j i hj).1 e
  · intro e j hj i
    exact ((hT j i hj).2.1 e).trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  · have all : ∀ᵐ ω ∂X.law, ∀ j ∈ J, ∀ i : ℤ, (∀ e, clocksOf X.N X.B ω ∉ T j i e) →
        ∀ z : ℤ, |(z:ℝ) - i| ≤ u j →
        |layerBest X.d (eClocks X ω) (sNoise X ω) true (t j) z -
          layerBest X.d (eClocks X ω) (sNoise X ω) true (t j) i| ≤ u j + σ := by
      rw [Filter.eventually_all_finset]
      exact fun j hj => ae_all_iff.2 fun i => (hT j i hj).2.2
    filter_upwards [all] with ω hω k hk j hj
    exact hω j hj _ fun e => hk e j hj

end TetrominoDeposition.Mix
