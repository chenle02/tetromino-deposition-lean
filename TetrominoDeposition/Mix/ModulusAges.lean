/-
Le Chen. The speed modulus, first part: the comparison of ages at a
prescribed cell, with constants common to all fractions. The proof is that of
`Ages/CellAgesClosure.lean`. Its constants now come from the uniform bounds of unit F1. Book,
Chapter 14, L:power-ages and E:power-modulus-ages.
-/
module

public import TetrominoDeposition.Ages.CellAgesClosure
public import TetrominoDeposition.Mix.ScoreUniform
public import TetrominoDeposition.Mix.ScoreBias

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Graphical Cell Ages Ages.CellAgesProof

universe v

/-- `Ages.CellAges` on the band [-1/4,1/4], with the constants chosen before the fraction. -/
def UniformCellAges : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω),
      ∀ b r m T : ℝ, 0 < r → r ≤ 1 → |b| + 3*r ≤ 1/4 →
      m * r ≤ (X.speed (b+2*r) - X.speed (b+r)) - (X.speed (b-r) - X.speed (b-2*r)) →
      (X.speed (b+3*r) - X.speed (b+2*r)) - (X.speed (b-2*r) - X.speed (b-3*r)) ≤ K * m * r →
      1 ≤ T → 4 ≤ T * m → A * Real.sqrt (T * Real.log (2+T)) ≤ T * r * m →
      ∀ z : ℝ, 0 ≤ z → X.ageDistance b (T+z) T ≤ C * r

/-- The first moment of the gradient, for all fractions. -/
lemma uniform_gradient : ∃ H : ℝ, 0 < H ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω), X.GradientInput (1/4) H := by
  obtain ⟨_,_,hL⟩ := uniformScore.{v} 0 le_rfl
  have hG : 0 < 1 + 8 * (Real.exp 1 + 1) := by positivity
  refine ⟨4*(1 + 8 * (Real.exp 1 + 1))+2,by positivity,fun Ω _ X u hu =>
    ⟨fun t ht => ?_,fun T hT t ht s hs => (Speed.ageContraction.{v} Ω X u T t s hT ht hs).2.2⟩⟩
  obtain ⟨h1,h2⟩ := Speed.gradientMoment.{v} Ω X u t ht
  have h3 := (abs_le.1 (Speed.speedLipschitz.{v} Ω X u 0)).2
  rw [sub_zero] at h3
  have h4 := (hL Ω X).2.2.2.2.2
  exact ⟨h1,h2.trans (by linarith)⟩

theorem uniformCellAges : UniformCellAges.{v} := by
  intro K hK
  obtain ⟨c,C,hc,hC,hsb⟩ := uniformScoreBounds.{v} (1/4) (by norm_num)
  obtain ⟨Cb,hCb,hsc⟩ := uniformScore.{v} (1/4) (by norm_num)
  have hbias : ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω), ∀ u : ℝ, |u| ≤ 1/4 →
      ∀ T : ℝ, 1 ≤ T → T * X.speed u - X.mean T u ≤ Cb * Real.sqrt (T * Real.log (2+T)) :=
    fun Ω _ X u hu T hT => ((hsc Ω X).2.1 u hu).2.2.2.2 T hT
  obtain ⟨H,hH,hgrad⟩ := uniform_gradient.{v}
  obtain ⟨L,hL,hfail⟩ := Diagram.failure_changed.{v} hc hC hH (1/4)
  -- A is large against the bias, the Gaussian rate and one
  set A := 64*Cb + 12*4096/c + 1 with hA
  have hA1 : 1 ≤ A := by have : 0 ≤ 12*4096/c := by positivity
                         linarith
  have hA0 : 0 < A := by linarith
  have hAb : 64*Cb ≤ A := by have : 0 ≤ 12*4096/c := by positivity
                             linarith
  have hAc : 12*4096 ≤ c*A^2 := by
    have h1 : 12*4096/c ≤ A := by linarith
    rw [div_le_iff₀ hc] at h1
    nlinarith
  set Q := 8*(2*K+1) + 96*L + 8*(1+C) with hQ
  have hQ0 : 0 < Q := by positivity
  refine ⟨A, 4*(4+2*Q), hA0, by positivity, fun Ω _ X b r m T hr hr1 hb h1 h2 hT hTm hsize z hz => ?_⟩
  have hk := kernelSupply X.α lineSupply Ω X rfl
  have hs := hsb Ω X
  have hT0 : 0 < T := by linarith
  have hm : 0 < m := (mul_pos_iff_of_pos_left hT0).1 (by linarith)
  have hlip := Speed.speedLipschitz.{v} Ω X
  have hconv : ∀ x, 2 * X.speed x ≤ X.speed (x+r) + X.speed (x-r) := fun x => by
    have := (Speed.speed_convex X).2 (mem_univ (x+r)) (mem_univ (x-r))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show 1/2*(x+r) + 1/2*(x-r) = x by ring] at this
    linarith
  have hrm2 : r*m ≤ 2 := by
    have a1 := (abs_le.1 (hlip (b+2*r) (b+r))).2
    have a2 := (abs_le.1 (hlip (b-2*r) (b-r))).2
    rw [show b+2*r-(b+r) = r by ring, abs_of_pos hr] at a1
    rw [show b-2*r-(b-r) = -r by ring, abs_neg, abs_of_pos hr] at a2
    linarith
  have hband : ∀ j ∈ Finset.Icc (-3:ℤ) 3, |b+j*r| ≤ 1/4 := fun j hj => by
    have hj' : |(j:ℝ)| ≤ 3 := by
      have := abs_le.2 (Finset.mem_Icc.1 hj)
      exact_mod_cast this
    have a1 := abs_add_le b (j*r)
    rw [abs_mul, abs_of_pos hr] at a1
    have a2 := mul_le_mul_of_nonneg_right hj' hr.le
    linarith
  have hbu : |b| ≤ 1/4 := by linarith
  have hbd : ∀ u : ℝ, |u| ≤ 1/4 → 0 ≤ T*X.speed u - X.mean T u ∧
      T*X.speed u - X.mean T u ≤ Cb*Real.sqrt (T*Real.log (2+T)) := fun u hu =>
    ⟨sub_nonneg.2 ((hs.1 u (hu.trans (by norm_num))).1 T hT0.le).2.1, hbias Ω X u hu T hT⟩
  set M := T*r*m with hM
  have hM0 : 0 < M := by positivity
  set R := Real.sqrt (T*Real.log (2+T)) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hTR : Real.sqrt T ≤ R := Real.sqrt_le_sqrt (le_mul_of_one_le_right hT0.le (one_le_log hT))
  have hRM : R ≤ M := (le_mul_of_one_le_left hR0 hA1).trans hsize
  have hM1 : 1 ≤ M := (Real.one_le_sqrt.2 hT).trans (hTR.trans hRM)
  -- the number of bonds
  set N := ⌊T*m/2⌋₊ with hN
  have hNle : (N:ℝ) ≤ T*m/2 := Nat.floor_le (by positivity)
  have hNlt : T*m/2 < N + 1 := Nat.lt_floor_add_one _
  have hN1 : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hm2 : m ≤ 2 := by
    have : r*m ≤ r*2 := by
      have a1 := (abs_le.1 (hlip (b+2*r) (b+r))).2
      have a2 := (abs_le.1 (hlip (b-2*r) (b-r))).2
      rw [show b+2*r-(b+r) = r by ring, abs_of_pos hr] at a1
      rw [show b-2*r-(b-r) = -r by ring, abs_neg, abs_of_pos hr] at a2
      linarith
    exact le_of_mul_le_mul_left this hr
  have hNT : (N:ℝ) ≤ T := by nlinarith
  -- the estimate at every extra age, then its average
  have hz' : ∀ z : ℝ, 0 ≤ z → (N:ℝ)*X.ageDistance b (T+z) T ≤
      2*(X.mean (T+z) b-X.mean z b-X.mean T b) + Q*M := fun z hz => by
    have hP : X.law.real (X.reversal z T b ((2*K+1)*M) N)ᶜ ≤ 28 * ((2+T)^12)⁻¹ := by
      refine le_trans ?_ (tests_fail (N := N) (z := z) hs hc hT hA0 hAb hAc (by positivity) hrm2
        hsize hband fun j hj => hbd _ (hband j hj))
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hk.1] with ω hω hr' ht
      exact hr' (tests_reversal hω.1 hω.2 hr hT0 hm hNle hconv h1 h2 ht)
    have h3 := charge_bound (P := 96*L*M) hk hs (hgrad Ω X) hbu hT hz hN1 hNT
      (by positivity) hL (fun N E hE => hfail Speed.lineInput.{v} hk hs (hgrad Ω X) hbu hT hz N E hE)
      hP (le_mul_of_one_le_right (by positivity) hM1)
    have h4 : (1+C)*Real.sqrt T ≤ (1+C)*M := by gcongr; exact hTR.trans hRM
    have h5 : Q*M = 8*((2*K+1)*M) + 96*L*M + 8*((1+C)*M) := by rw [hQ]; ring
    linarith
  have h6 := Diagram.gradient_average Speed.lineInput.{v} hs (hgrad Ω X) hbu hT0
    (Nat.cast_nonneg N) hz' (T+z) (by linarith)
  have h7 : 4*(T*X.speed b - X.mean T b) ≤ 4*M := by
    have h8 := (hbd b hbu).2
    have h9 : Cb*R ≤ A*R := by gcongr; linarith
    linarith
  have hd0 : 0 ≤ X.ageDistance b (T+z) T := integral_nonneg fun _ => abs_nonneg _
  have h10 : T*m/4 * X.ageDistance b (T+z) T ≤ T*m/4 * (4*(4+2*Q)*r) := by
    calc T*m/4 * X.ageDistance b (T+z) T ≤ N * X.ageDistance b (T+z) T := by
          gcongr; linarith
      _ ≤ 4*M + 2*(Q*M) := by linarith
      _ = T*m/4 * (4*(4+2*Q)*r) := by rw [hM]; ring
  exact le_of_mul_le_mul_left h10 (by positivity)

end TetrominoDeposition.Mix
