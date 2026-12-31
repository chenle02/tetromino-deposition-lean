/-
Le Chen. L:mix-a7, step 5: the first allowance is at most a constant
times A, with one constant for every fraction, and the bounds of the path test at the scale A
follow. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Displace.Mean
public import TetrominoDeposition.Mix.Displace.Fluct
public import TetrominoDeposition.Mix.Displace.Constants
public import TetrominoDeposition.Mix.AgesInputs
import TetrominoDeposition.Ages.KernelProof
import TetrominoDeposition.Ages.ScoreSupplyQuantileClosure
import TetrominoDeposition.Cell.CommonStationaryClosure
import TetrominoDeposition.Mix.ScoreUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix.Displace

open Graphical Cell
open Ages (Diagram)
open Ages.SpeedInputProof (score_int)
open Cell.FixedSecond (penalized penalized_mean)

universe v

/-- The path test at slope zero, with constants common to all fractions. -/
theorem zero_test : ∃ η c C : ℝ, 0 < η ∧ 0 < c ∧ 0 < C ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r : ℝ), 1 ≤ r → ∀ l ∈ Ioc (0:ℝ) 1,
      ∀ H : ℝ, 1 ≤ H → X.TestAt η 0 r l H → X.Tails c C 0 r l H 0 := by
  have h₀ : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨c,C,hc,hC,hs⟩ := uniformScoreBounds.{v} (1/4) h₀
  have hl := Speed.lineInput.{v}
  obtain ⟨η,_,c',C',hη,_,hc',hC',h⟩ := AgesAll.conditionalPathTest.{v} ⟨h₀,le_rfl⟩
    ⟨hl,c,C,hc,hC,fun Ω _ X => ⟨Ages.kernelSupply.{v} X.α hl Ω X rfl,
      Ages.quantilesSupply.{v} Ω X (1/4) c C hc hC (hs Ω X),hs Ω X⟩⟩
  refine ⟨η,c',C',hη.1,hc',hC',fun S _ X r hr l hl' H hH ht => ?_⟩
  obtain ⟨_,ξ,hξ,hT⟩ := h S X 0 (by norm_num) r hr l hl' H hH ht
  rwa [hξ rfl] at hT

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The first moment at one age, from the mean loss and the fluctuations. -/
lemma age_first {ν : Measure (Profile ℝ)} (hν : X.FlatLimit ν) (hi : X.Invariant ν)
    {Co CA M c C ε z s A D r : ℝ} (hCo : 0 ≤ Co) (hM : 0 < M) (hc : 0 < c) (hC : 0 < C)
    (hε0 : 0 < ε) (hε : ε ≤ 1/2) (hz : 1 ≤ z) (hA : 1 ≤ A) (hD : A ≤ D)
    (hbdd : ∀ᵐ P ∂ν, BddAbove (range fun x : ℤ => P x - ε * |(x:ℝ)| / (2*A)))
    (hΦ : Integrable (penalized A ε) ν) (hΦ' : ∫ P, penalized A ε P ∂ν ≤ CA * A / ε^3)
    (ht : X.Tails c C 0 s (1/A) (M * D) 0) (hr : 0 ≤ r) (hrs : r ≤ s)
    (ho : ∀ m : ℕ, 1 ≤ m →
      Integrable (fun ω => Gaussian.oscillation m 0 (fun i => X.score 0 r 0 i ω)) X.law ∧
      ∫ ω, Gaussian.oscillation m 0 (fun i => X.score 0 r 0 i ω) ∂X.law ≤ Co * √m) :
    ∫ ω, |cen X r ω| ∂X.law ≤ firstBound Co CA M c C ε z A D := by
  have hA0 : 0 < A := by linarith only [hA]
  have hD1 : 1 ≤ D := hA.trans hD
  have hD0 : 0 < D := by linarith only [hD1]
  have hK : 0 < M * D := by positivity
  have hl : 0 < 1/A := by positivity
  let B := 8 * z * M + 2
  have hB : 2 ≤ B := by
    have : 0 ≤ 8 * z * M := by positivity
    simp only [B]; linarith only [this]
  have hDA : 1 ≤ D * A := one_le_mul_of_one_le_of_one_le hD1 hA
  have hBDA : 2 ≤ B * D * A := by nlinarith only [hB,hDA]
  let m := ⌈B * D * A⌉₊
  have hm : 1 ≤ m := Nat.one_le_ceil_iff.2 (by linarith only [hBDA])
  have hm₁ : B * D * A ≤ m := Nat.le_ceil _
  have hm₂ : (m:ℝ) ≤ 2 * (B * D * A) := by
    linarith only [(Nat.ceil_lt_add_one (by linarith only [hBDA] : 0 ≤ B * D * A)).le,hBDA]
  -- the fluctuations
  have hfl := fluct_le X hr hK hc (by positivity : 0 ≤ 2*C)
    (fun z hz => flat_tail X ht hl hK hr hrs 0 hz) hm
  have hR : 4 * z * (M * D / (1/A)) ≤ ((m:ℝ) - 1)/2 := by
    rw [div_div_eq_mul_div,div_one]
    have e : B * D * A = 8 * (z * (M * D * A)) + 2 * (D * A) := by simp only [B]; ring
    linarith only [e,hm₁,hDA]
  have hfar (y : ℤ) : X.law.real (farAt X r (((m:ℝ) - 1)/2) y) ≤ 2 * C * Real.exp (-(c * z)) :=
    (measureReal_mono (by rintro ω ⟨x,hx,hw⟩; exact ⟨x,hR.trans_lt hx,hw⟩)).trans
      (far_tail X ht hl hK hr hrs y hz)
  have hsq := Real.sqrt_le_sqrt (add_le_add (hfar 0) (hfar m))
  rw [← two_mul] at hsq
  have h₁ := mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ 2 * (4 * (5 + √(1536 * (2*C)) / c^2) * (M*D)) by positivity)
  obtain ⟨io,ho⟩ := ho m hm
  have h₂ : ∫ ω, |X.score 0 r 0 m ω - X.score 0 r 0 0 ω| ∂X.law ≤ Co * √(2 * (B * D * A)) := by
    have i₁ := ((score_int X 0 r 0 m).sub (score_int X 0 r 0 0)).abs
    refine (integral_mono i₁ io fun ω => ?_).trans
      (ho.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm₂) hCo))
    have hmem : (m:ℤ) ∈ Gaussian.radius m := by
      simp only [Gaussian.radius,Finset.mem_Icc]; omega
    have h := Finset.le_sup' (fun i => |X.score 0 r 0 (0+i) ω - X.score 0 r 0 0 ω|) hmem
    simp only [zero_add] at h
    simpa only [Gaussian.oscillation,zero_add,Pi.sub_apply] using h
  -- the mean
  have hg := mean_gap X hν hi hr hε0.le hε hbdd hΦ (top_mean X ht hc hC.le hl hK hr hrs)
  have h₃ : ∫ ω, |cen X r ω| ∂X.law ≤ X.fluct r 0 + (r * X.speed 0 - X.mean r 0) := by
    have i₁ : Integrable (fun ω => |X.score 0 r 0 0 ω - X.mean r 0|) X.law :=
      ((score_int X 0 r 0 0).sub (integrable_const _)).abs
    have h := integral_mono (cen_int X r).abs
      (i₁.add (integrable_const (r * X.speed 0 - X.mean r 0))) fun ω => by
        have h := abs_sub_le (X.score 0 r 0 0 ω) (X.mean r 0) (r * X.speed 0)
        rw [abs_sub_comm (X.mean r 0),abs_of_nonneg (sub_nonneg.2 (mean_le X hr))] at h
        exact h
    refine h.trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add i₁ (integrable_const _),integral_const,probReal_univ,one_smul]
    rfl
  change _ ≤ Co * √(2 * (B * D * A)) + _ + _
  linarith only [h₁,h₂,h₃,hfl,hg,hΦ']

/-- **The first allowance is at most a constant times A**, uniformly in the fraction, with the
tails of the path test at its scale. -/
theorem allow_le (ho : UniformFlatOscillation.{v}) (hp : UniformProfileUpper.{v}) :
    ∃ K₀ M c C : ℝ, 1 ≤ K₀ ∧ 2 ≤ M ∧ 0 < c ∧ 0 < C ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s A : ℝ), 1 ≤ s → IsScale X s A →
        allow X s A ≤ K₀ * A ∧ X.Tails c C 0 s (1/A) (M * allow X s A) 0 := by
  obtain ⟨O,ho⟩ := ho
  obtain ⟨Oν,hp⟩ := hp
  obtain ⟨η,c,C,hη,hc,hC,hT⟩ := zero_test.{v}
  obtain ⟨CA,hCA,hpen⟩ := penalized_mean Oν
  let O₂ := max (O 2) 0
  let Co := max (O 1) 0
  let M := max (2 + 4 * O₂) (12 / η)
  have hO₂ : 0 ≤ O₂ := le_max_right _ _
  have hCo : 0 ≤ Co := le_max_right _ _
  have hM : 2 ≤ M := by linarith only [le_max_left (2 + 4 * O₂) (12 / η),hO₂]
  have hM0 : 0 < M := by linarith only [hM]
  let Q := 2 * (1 + 40320 * (2*C) / c^8) * M^4
  have hQ : 0 ≤ Q := by positivity
  let lam := 12 * Q + 1
  have hlam : 0 < lam := by positivity
  have hQl : Q / lam^2 ≤ 1/12 := by
    rw [div_le_iff₀ (by positivity)]
    simp only [lam]; nlinarith only [hQ]
  obtain ⟨ε,z,R,hε0,hε,hz,hR,hsmall⟩ := choose_small hCo hCA.le hM0 hc hC hlam
  refine ⟨max 2 (12 * lam * R),M,c,C,one_le_two.trans (le_max_left _ _),hM,hc,hC,
    fun S _ X s A hs hA => ?_⟩
  have hs0 : 0 ≤ s := by linarith only [hs]
  have hA1 := hA.1
  have hA0 : 0 < A := by linarith only [hA1]
  let D := allow X s A
  have hAD : A ≤ D := le_allow X hs0 A
  have hD0 : 0 < D := by linarith only [hAD,hA0]
  have hK1 : 1 ≤ M * D := by nlinarith only [hM,hAD,hA1]
  have htest : X.TestAt η 0 s (1/A) (M * D) :=
    tests X hO₂ hη hs hA (le_max_left _ _) (le_max_right _ _) fun m hm => by
      obtain ⟨i,h⟩ := ho S X s hs0 2 m 0 (by norm_num) hm
      refine ⟨i,h.trans ?_⟩
      rw [show ((2:ℕ):ℝ)/2 = 1 by norm_num,Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg m)
  have ht : X.Tails c C 0 s (1/A) (M * D) 0 :=
    hT S X s hs (1/A) ⟨by positivity,(div_le_one hA0).2 hA1⟩ _ hK1 htest
  refine ⟨?_,ht⟩
  obtain ⟨ν,hν⟩ := (Cell.stationaryInputs.{v} S X).1
  obtain ⟨hi,hm⟩ := hp S X ν hν
  have := hν.1
  obtain ⟨hbdd,hΦ,hΦ'⟩ := hpen ν hν.2.1 (moments_of_osc hm) A ε hA1 hε0
    (by linarith only [hε])
  by_contra hn
  have hcase : max 2 (12 * lam * R) * A < D := not_le.1 hn
  have hhalf : ∀ r ∈ Icc 0 s, size X r ≤ D/2 := fun r hr => by
    have h₁ := (age_first X hν hi hCo hM0 hc hC hε0 hε hz hA1 hAD hbdd hΦ hΦ' ht hr.1 hr.2
      fun m hm => by
        obtain ⟨i,h⟩ := ho S X r hr.1 1 m 0 le_rfl hm
        simp only [pow_one,Nat.cast_one] at i h
        refine ⟨i,h.trans ?_⟩
        rw [← Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans
      (hsmall A D hA0.le hD0.le)
    obtain ⟨i₄,h₄⟩ := FixedSecond.fourth_moment (P := X.law) (X := cen X r)
      (cen_int X r).aemeasurable (show 0 < M * D by positivity) (show 0 ≤ 2*C by positivity) hc
      fun z hz => flat_tail X ht (by positivity) (by positivity) hr.1 hr.2 0 hz
    have h := FixedSecond.l2_half (cen_two X hr.1) i₄ hD0 hA0.le hlam hR
      (h₄.trans_eq (by simp only [Q]; ring)) hQl h₁ (le_max_right 2 _) hcase
    rwa [FixedTests.l2_eq (cen_two X hr.1)] at h
  have hsup : sSup (size X '' Icc 0 s) ≤ D/2 :=
    csSup_le ⟨_,0,⟨le_rfl,hs0⟩,rfl⟩ (by rintro _ ⟨r,hr,rfl⟩; exact hhalf r hr)
  have hD : D = A + sSup (size X '' Icc 0 s) := rfl
  have h₂ := mul_le_mul_of_nonneg_right (le_max_left 2 (12 * lam * R)) hA0.le
  linarith only [hD,hsup,hcase,h₂]

/-- **L:mix-a7.** -/
theorem displacement (ho : UniformFlatOscillation.{v}) (hp : UniformProfileUpper.{v}) :
    UniformDisplacement.{v} := by
  obtain ⟨K₀,M,c,C,hK₀,hM,hc,hC,h⟩ := allow_le ho hp
  let L := 4 * (M * K₀)
  have hL : 0 < L := by positivity
  refine ⟨K₀,c/L,2*C + Real.exp c,by positivity,by positivity,by positivity,
    fun S _ X s A hs hA => ?_⟩
  obtain ⟨hD,ht⟩ := h S X s A hs hA
  have hs0 : 0 ≤ s := by linarith only [hs]
  have hA0 : 0 < A := by linarith only [hA.1]
  have hAD : A ≤ allow X s A := le_allow X hs0 A
  have hl : 0 < 1/A := by positivity
  have hH : 0 < M * allow X s A := by nlinarith only [hM,hAD,hA0]
  have hHA : M * allow X s A ≤ M * K₀ * A := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD (by linarith only [hM])
  have hzL {z : ℝ} (hz : 0 < z) : 4 * (z / L * (M * allow X s A)) ≤ z * A := by
    have h₁ : z / L * (M * allow X s A) ≤ z / L * (M * K₀ * A) :=
      mul_le_mul_of_nonneg_left hHA (by positivity)
    have h₂ : 4 * (z / L * (M * K₀ * A)) = z * A := by simp only [L]; field_simp
    linarith only [h₁,h₂]
  have hz' {z : ℝ} (hz : 0 < z) : z / L * (M * allow X s A) ≤ z * A := by
    have : 0 ≤ z / L * (M * allow X s A) := by positivity
    linarith only [hzL hz,this]
  refine ⟨fun z hz i j hij hj => ?_,fun r hr hrs => ⟨fun z hz => ⟨?_,?_⟩,cen_sq_int X hr,?_⟩⟩
  · refine tail_all measureReal_le_one hc (by positivity) fun h₁ => ?_
    have h₂ := (ht s le_rfl (z/L) h₁).1 i j hij (hj.trans ?_)
    · rw [neg_mul] at h₂
      refine (measureReal_mono ?_).trans (h₂.trans ?_)
      · rintro ω ⟨p,hp,y,hy,x,q,hx,hq⟩
        exact ⟨p,hp,y,hy,x,q,hx,(hz' hz).trans_lt hq⟩
      · have : 0 ≤ C * Real.exp (-(c * (z/L))) := by positivity
        linarith only [this]
    · rw [div_div_eq_mul_div,div_one]
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul hM hAD hA0.le
        (by linarith only [hM])) hA0.le]
  · refine tail_all measureReal_le_one hc (by positivity) fun h₁ => ?_
    exact (measureReal_mono fun ω hω => (hz' hz).trans_lt hω).trans
      (flat_tail X ht hl hH hr hrs 0 h₁)
  · refine tail_all measureReal_le_one hc (by positivity) fun h₁ => ?_
    rw [← farAt_zero]
    refine (measureReal_mono ?_).trans (far_tail X ht hl hH hr hrs 0 h₁)
    rintro ω ⟨x,hx,hw⟩
    refine ⟨x,lt_of_le_of_lt ?_ hx,hw⟩
    rw [div_div_eq_mul_div,div_one]
    have := mul_le_mul_of_nonneg_right (hzL hz) hA0.le
    linarith only [this]
  · change ∫ ω, cen X r ω ^ 2 ∂X.law ≤ _
    rw [square_le]
    exact pow_le_pow_left₀ (size_nonneg X r)
      (by linarith only [size_le X hr hrs A,hD,hA0]) 2

/-- The statement of unit B7. -/
theorem displacementSupply : DisplacementSupply.{v} := displacement

end TetrominoDeposition.Mix.Displace
