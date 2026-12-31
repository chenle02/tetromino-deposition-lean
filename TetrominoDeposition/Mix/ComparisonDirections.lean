/-
Le Chen. E:mix-11, `UniformDirections`, from the gap and L:mix-a7. If the
flat score together with its two tilts of slope J/A passed the path test, the curvature at J/A
would be too small for the scale A. So the test fails, and the starts of almost optimal paths
spread over a distance of order A². Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ComparisonStart
public import TetrominoDeposition.Mix.ComparisonSpread
public import TetrominoDeposition.Mix.AgesInputs
import TetrominoDeposition.Ages.KernelProof
import TetrominoDeposition.Ages.ScoreSupplyQuantileClosure
import TetrominoDeposition.Mix.ScoreUniform

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Mix.Comparison

open Graphical Shells.Variables Cell Cell.Direction
open Ages (Diagram)

universe v

/-- The curvature conclusion of the path test at slope zero, with constants common to all
fractions. -/
theorem curvature_test : ∃ η K : ℝ, 0 < η ∧ 0 < K ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r : ℝ), 1 ≤ r → ∀ l ∈ Ioc (0:ℝ) 1,
      ∀ H : ℝ, 1 ≤ H → X.TestAt η 0 r l H → r * X.curvature 0 (l/4) ≤ K * H := by
  have h₀ : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨c, C, hc, hC, hs⟩ := uniformScoreBounds.{v} (1/4) h₀
  have hl := Speed.lineInput.{v}
  obtain ⟨η, K, _, _, hη, hK, _, _, h⟩ := AgesAll.conditionalPathTest.{v} ⟨h₀, le_rfl⟩
    ⟨hl, c, C, hc, hC, fun Ω _ X => ⟨Ages.kernelSupply.{v} X.α hl Ω X rfl,
      Ages.quantilesSupply.{v} Ω X (1/4) c C hc hC (hs Ω X), hs Ω X⟩⟩
  exact ⟨η, K, hη.1, hK, fun S _ X r hr l hl' H hH ht =>
    (h S X 0 (by norm_num) r hr l hl' H hH ht).1⟩

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {s A : ℝ}

/-! ### Physical and sticky scores -/

lemma score_physical (s u : ℝ) (y : ℤ) (ω : S) : X.score 0 s u y ω =
    X.d * scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) y (X.physical s) ω - X.drift * s := by
  rw [Diagram.score, slab_zero]
  rfl

lemma score_center (hs : 0 ≤ s) (u : ℝ) (y : ℤ) (ω : S) : X.score 0 s u y ω - s * X.speed 0 =
    X.d * (scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) y (X.physical s) ω -
      (X.physical s : ℝ) * rate X) := by
  rw [score_physical]
  linear_combination physical_rate X hs

/-- A path gives a score. -/
lemma has_score {x y k : ℤ} {ω : S} (hk : passage (X.N ω) (marks (X.B ω)) 0 (X.physical s) x y = k) :
    X.HasScore 0 s 0 x y ω (X.d * k - X.drift * s) :=
  ⟨k, by rw [slab_zero]; exact hk, by simp⟩

/-- The flat score is the score of a path. -/
lemma flat_has {ω : S} (hn : good (X.N ω)) (y : ℤ) :
    ∃ x, X.HasScore 0 s 0 x y ω (X.score 0 s 0 y ω) := by
  obtain ⟨x, q, hq, he⟩ := flat_winner hn (marks (X.B ω)) (X.physical s) y
  have hp : passage (X.N ω) (marks (X.B ω)) 0 (X.physical s) x y = q :=
    (passage_coe hn (zero_le (a := X.physical s))).2 ⟨hq, fun r hr => by
      have := flat_offer hn hr
      rw [← he] at this
      exact_mod_cast this⟩
  refine ⟨x, ?_⟩
  have e : X.score 0 s 0 y ω = X.d * q - X.drift * s := by
    rw [score_physical, zero_div, he, ht_zero]
    rfl
  rw [e]
  exact has_score X hp

/-! ### The exceptional event -/

/-- L:mix-a7 bounds the exceptional event of the spread at every site. -/
lemma rare_of {c C : ℝ} (hs : 0 ≤ s) (hA : 0 < A)
    (hex : ∀ z : ℝ, 0 < z → ∀ i j : ℤ, i ≤ j → (j:ℝ) - i ≤ 2 * A ^ 2 →
      X.law.real (X.excess 0 s (1 / A) A 0 s z i j) ≤ C * Real.exp (-(c * z)))
    (hfl : ∀ z : ℝ, 0 < z → X.law.real {ω | z * A < |X.score 0 s 0 0 ω - s * X.speed 0|} ≤
      C * Real.exp (-(c * z))) :
    Spread.Rare X.law X.N X.B (X.physical s) (rate X) (A / X.d) (A ^ 2) C c := by
  intro u hu y
  have hd := X.d_pos
  have hu0 := zero_lt_one.trans_le hu
  rw [two_mul, add_mul]
  refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
  · have e : {ω | u * (A / X.d) < |scoreFromZero X.N (marks ∘ X.B) .output 0 y (X.physical s) ω -
        (X.physical s : ℝ) * rate X|} = X.score 0 s 0 y ⁻¹' {r | u * A < |r - s * X.speed 0|} := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage]
      rw [score_center X hs, zero_div, abs_mul, abs_of_pos hd, ← mul_div_assoc, div_lt_iff₀' hd]
    have hm : MeasurableSet {r : ℝ | u * A < |r - s * X.speed 0|} :=
      measurableSet_lt measurable_const (by fun_prop)
    have h1 := (X.score_law Speed.lineInput 0 s 0 y).measure_mem_eq hm
    rw [e]
    exact (congrArg ENNReal.toReal h1).trans_le (hfl u hu0)
  · refine le_trans (real_mono_ae ?_) (hex u hu0 y y le_rfl (by rw [sub_self]; positivity))
    filter_upwards [(depth_and_good X.clocks.1).2] with ω hn
    rintro ⟨x, q, hq, hlt⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, passage (X.N ω) (marks (X.B ω)) 0 (X.physical s) x y = k :=
      ⟨_, (passage_coe hn (zero_le (a := X.physical s))).2
        (Set.Nonempty.isGreatest_csSup ⟨q, hq⟩ (weights_finite hn (zero_le (a := X.physical s))))⟩
    have hqk : (q:ℝ) ≤ k := by
      exact_mod_cast ((passage_coe hn (zero_le (a := X.physical s))).1 hk).2 hq
    refine ⟨s, ⟨hs, le_rfl⟩, y, ⟨le_rfl, le_rfl⟩, x, X.d * k - X.drift * s, ?_, ?_⟩
    · rw [sub_self]
      exact has_score X hk
    · have h1 : u * (A / X.d) < (k:ℝ) - (X.physical s : ℝ) * rate X +
          |(x:ℝ) - y| * (A / X.d / (2 * A ^ 2)) := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 hd
      have e1 : X.d * (u * (A / X.d)) = u * A := by field_simp
      have e2 : X.d * ((k:ℝ) - (X.physical s : ℝ) * rate X +
          |(x:ℝ) - y| * (A / X.d / (2 * A ^ 2))) =
          X.d * k - X.drift * s - s * X.speed 0 + 1 / A / 2 * |(x:ℝ) - y| := by
        have h3 : X.d * (|(x:ℝ) - y| * (A / X.d / (2 * A ^ 2))) = 1 / A / 2 * |(x:ℝ) - y| := by
          field_simp
        linear_combination h3 - physical_rate X hs
      rw [e1, e2] at h2
      rwa [zero_mul, sub_zero]

/-! ### The path test fails -/

lemma rise_nonneg (u r b : ℝ) (ω : S) : 0 ≤ X.rise u r b ω :=
  Real.sSup_nonneg (by rintro _ ⟨y, -, rfl⟩; exact le_max_right _ _)

lemma rise_aemeasurable (u r b : ℝ) : AEMeasurable (X.rise u r b) X.law := by
  let f := fun (i : ℤ) ω => max (X.score 0 r u i ω - r * X.speed u) 0
  have e : X.rise u r b = fun ω => ⨆ i : {y : ℤ | |(y:ℝ)| ≤ b}, f i ω := by
    funext ω
    unfold Diagram.rise iSup
    congr 1
    ext a
    exact ⟨fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩, fun ⟨i, he⟩ => ⟨i, i.property, he⟩⟩
  rw [e]
  exact AEMeasurable.iSup fun i =>
    ((X.score_integrable Speed.lineInput 0 r u i).aemeasurable.sub_const _).sup_const _

lemma rise_tail {c C R : ℝ} (hs : 0 ≤ s) (hA : 0 < A) (hR0 : 0 ≤ R) (hR : R ≤ A ^ 2)
    (hex : ∀ z : ℝ, 0 < z → ∀ i j : ℤ, i ≤ j → (j:ℝ) - i ≤ 2 * A ^ 2 →
      X.law.real (X.excess 0 s (1 / A) A 0 s z i j) ≤ C * Real.exp (-(c * z)))
    {z : ℝ} (hz : 1 ≤ z) :
    X.law.real {ω | z * A < X.rise 0 s R ω} ≤ C * Real.exp (-(c * z)) := by
  have hz0 := zero_lt_one.trans_le hz
  have h1 : (⌊R⌋ : ℝ) ≤ R := Int.floor_le R
  have h0 : (0:ℤ) ≤ ⌊R⌋ := Int.floor_nonneg.2 hR0
  refine le_trans (real_mono_ae ?_) (hex z hz0 (-⌊R⌋) ⌊R⌋ (by omega) (by push_cast; linarith))
  filter_upwards [(depth_and_good X.clocks.1).2] with ω hn
  intro h
  change z * A < sSup _ at h
  obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
    (Set.Nonempty.image _ ⟨0, by simpa using hR0⟩) h
  have h2 := (lt_max_iff.1 hlt).resolve_right (not_lt.2 (by positivity))
  obtain ⟨x, hx⟩ := flat_has X (s := s) hn y
  have hy' := abs_le.1 (show |(y:ℝ)| ≤ R from hy)
  refine ⟨s, ⟨hs, le_rfl⟩, y, ⟨?_, Int.le_floor.2 hy'.2⟩, x, _, by rw [sub_self]; exact hx, ?_⟩
  · have : -y ≤ ⌊R⌋ := Int.le_floor.2 (by push_cast; linarith)
    omega
  · exact h2.trans_le (le_add_of_nonneg_right (by positivity))

theorem high_of {c C K η : ℝ} (p : Budget C c K η) (hs : 1 ≤ s) (hA : IsScale X s A)
    (hJ : p.J ≤ A)
    (hex : ∀ z : ℝ, 0 < z → ∀ i j : ℤ, i ≤ j → (j:ℝ) - i ≤ 2 * A ^ 2 →
      X.law.real (X.excess 0 s (1 / A) A 0 s z i j) ≤ C * Real.exp (-(c * z)))
    (hfl : ∀ r : ℝ, 0 ≤ r → r ≤ s → ∀ z : ℝ, 0 < z →
      X.law.real {ω | z * A < |X.score 0 r 0 0 ω - r * X.speed 0|} ≤ C * Real.exp (-(c * z)))
    (htest : ∀ l ∈ Ioc (0:ℝ) 1, ∀ H : ℝ, 1 ≤ H → X.TestAt η 0 s l H →
      s * X.curvature 0 (l/4) ≤ K * H) :
    η < X.law.real (high X.N X.B (X.physical s) (rate X) (p.J * (A / X.d) / A ^ 2)
      (4 * p.D * (A / X.d))) := by
  have hs0 := zero_lt_one.trans_le hs
  have hA0 := hA.pos
  have hd := X.d_pos
  have hj := p.jp
  have hD := p.dp
  by_contra! hlow
  have hR : 4 * p.D * A / (p.J / A) ≤ A ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : A ^ 2 * (p.J / A) = p.J * A := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right p.radius hA0.le
  have h2 := moment_bounds p.Cp p.cp hA0 (rise_aemeasurable X 0 s (4 * p.D * A / (p.J / A)))
    (rise_nonneg X 0 s _) (fun z hz => rise_tail X hs0.le hA0 (by positivity) hR hex hz)
    p.first p.second
  have ht : X.TestAt η 0 s (p.J / A) (4 * p.D * A) := by
    refine ⟨fun r hr => ?_, h2.2.1, h2.2.2, le_trans (le_of_eq ?_) hlow⟩
    · exact (moment_bounds p.Cp p.cp hA0
        (((X.score_integrable Speed.lineInput 0 r 0 0).aemeasurable.sub_const _).norm)
        (fun _ => norm_nonneg _) (fun z hz => hfl r hr.1 hr.2 z (zero_lt_one.trans_le hz))
        p.first p.second).1
    · congr 1
      ext ω
      have e1 : (0 + p.J / A) / X.d = p.J * (A / X.d) / A ^ 2 := by
        rw [zero_add]
        field_simp
      have e2 : (0 - p.J / A) / X.d = -(p.J * (A / X.d) / A ^ 2) := by
        rw [zero_sub]
        field_simp
      have a1 := score_center X hs0.le (0 + p.J / A) 0 ω
      have a2 := score_center X hs0.le (0 - p.J / A) 0 ω
      rw [e1] at a1
      rw [e2] at a2
      simp only [high, mem_ofPred_eq]
      rw [← mul_div_assoc, div_lt_iff₀' hd]
      constructor <;> intro h <;> linarith
  have hc := htest (p.J / A) ⟨by positivity, (div_le_one hA0).2 hJ⟩ (4 * p.D * A)
    (one_le_mul_of_one_le_of_one_le (by linarith [p.D1]) hA.1) ht
  have hg := gain_slope_mono X (one_div_pos.2 hA0) (y := p.J / A / 4) (by
    rw [div_div, div_le_div_iff₀ hA0 (by positivity)]
    nlinarith [p.J4])
  rw [hA.slope hs0, div_le_div_iff₀ hs0 (by positivity)] at hg
  have e : X.curvature 0 (p.J / A / 4) = X.speed (p.J / A / 4) - X.speed 0 := by
    rw [Diagram.curvature, zero_add, zero_sub, Speed.speed_even]
    ring
  rw [e] at hc
  have e3 : A ^ 2 * (p.J / A / 4) = p.J / 4 * A := by field_simp
  rw [e3] at hg
  have := mul_lt_mul_of_pos_right p.gap hA0
  linarith

/-! ### The directions -/

/-- **E:mix-11.** -/
theorem directions_of (hg : UniformGap.{v}) (hdis : UniformDisplacement.{v}) :
    UniformDirections.{v} := by
  obtain ⟨η, K, hη, hK, htest⟩ := curvature_test.{v}
  obtain ⟨M, c, C, hM, hc, hC, hdis⟩ := hdis
  obtain ⟨p⟩ := allocate hC hc hη K
  obtain ⟨s₀, hs₀, hgrow⟩ := scale_grows hg p.J
  have hl := p.lp
  have hj := p.jp
  have hD := p.dp
  let d := min (p.D / p.J * (η / 4)) (c / 2 / (5 + 3 * p.loss))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  refine ⟨d, d, 2 * C + Real.exp c + 1, s₀, hd, hd, by positivity, hs₀,
    fun α hα s A hs => ⟨fun τ q => (select (s / (α:ℝ)).toNNReal (p.loss * (A / √(α:ℝ))) τ q.1).1,
      fun τ => ((meas_select _ _ τ).comp measurable_fst).fst,
      fun τ x x' θ h => by simp only [select, h], ?_⟩⟩
  rintro S _ X U rfl hA - - τ
  have hs1 : 1 ≤ s := hs₀.trans hs
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hA0 := hA.pos
  have hXd := X.d_pos
  have hb : 0 < A / X.d := by positivity
  have hw : 1 ≤ A ^ 2 := one_le_pow₀ hA.1
  have hw0 : 0 < A ^ 2 := by positivity
  obtain ⟨hex, hrest⟩ := hdis S X s A hs1 hA
  have hfl : ∀ r : ℝ, 0 ≤ r → r ≤ s → ∀ z : ℝ, 0 < z →
      X.law.real {ω | z * A < |X.score 0 r 0 0 ω - r * X.speed 0|} ≤ C * Real.exp (-(c * z)) :=
    fun r h0 h1 z hz => ((hrest r h0 h1).1 z hz).1
  have hrare := rare_of X hs0.le hA0 hex (hfl s hs0.le le_rfl)
  have hhigh := high_of X p hs1 hA (hgrow S X s A hs hA) hex hfl
    fun l hl H hH ht => htest S X s hs1 l hl H hH ht
  have hprice := fun σ => Spread.priced X.clocks hrare hC hc hb hw0 hl hd (min_le_right _ _) σ
  have hmean := Spread.signed_mean (d := d) p X.clocks hrare hb hw hhigh (fun σ => (hprice σ).1)
    (min_le_left _ _) τ
  let q := chosen X.N X.B (X.physical s) (p.loss * (A / X.d)) τ
  have hcost : ∀ ω, |((q ω).1 : ℝ)| / A ^ 2 +
      max 0 (s * X.speed 0 - (X.d * (q ω).2 - X.drift * s)) / A =
      Spread.expense X.N X.B (X.physical s) (rate X) (A / X.d) (A ^ 2) p.loss τ ω := fun ω => by
    have h1 : s * X.speed 0 - (X.d * (q ω).2 - X.drift * s) =
        X.d * ((X.physical s : ℝ) * rate X - (q ω).2) := by
      linear_combination -physical_rate X hs0.le
    have h2 : max 0 (X.d * ((X.physical s : ℝ) * rate X - (q ω).2)) =
        X.d * max 0 ((X.physical s : ℝ) * rate X - (q ω).2) := by
      rw [mul_max_of_nonneg _ _ hXd.le, mul_zero]
    have h3 (r : ℝ) : X.d * r / A = r / (A / X.d) := by field_simp
    rw [h1, h2, h3]
    rfl
  refine ⟨fun ω => X.d * (q ω).2 - X.drift * s, ?_, (hprice τ).1, hmean, ?_⟩
  · filter_upwards [search_event X.clocks.1] with ω hω
    exact has_score X (at_zero.1 (outer_pick hω.1 hω.2 (marks (X.B ω)) (X.physical s)
      (mul_pos hl hb).le τ).1.1)
  · have e : (fun ω => Real.exp (d * (|((q ω).1 : ℝ)| / A ^ 2 +
        max 0 (s * X.speed 0 - (X.d * (q ω).2 - X.drift * s)) / A))) =
        fun ω => Real.exp (d * Spread.expense X.N X.B (X.physical s) (rate X) (A / X.d) (A ^ 2)
          p.loss τ ω) := by
      funext ω
      rw [hcost]
    have h1 := (hprice τ).2
    simp only at h1
    rw [← e] at h1
    exact h1

end TetrominoDeposition.Mix.Comparison
