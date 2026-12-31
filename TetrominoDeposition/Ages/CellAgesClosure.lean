/-
Le Chen. The comparison of ages at a prescribed cell (A03). Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.CellAgesTarget
public import TetrominoDeposition.Ages.CellAgesTests
public import TetrominoDeposition.Ages.ScoreSupplyTestClosure
public import TetrominoDeposition.Ages.PieceIntegral
public import TetrominoDeposition.Ages.FailureVariation
public import TetrominoDeposition.Ages.GradientAverage
public import TetrominoDeposition.Ages.Envelope

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages

open Graphical Cell

universe v

namespace CellAgesProof

/-- The charge at every extra age z, from the reversal event and its complement. -/
lemma charge_bound {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
    {a c C H L z T u B P : ℝ} {N : ℕ} (hk : X.KernelInput) (hs : X.ScoreBounds a c C)
    (hg : X.GradientInput a H) (hu : |u| ≤ a) (hT : 1 ≤ T) (hz : 0 ≤ z) (hN : 1 ≤ N)
    (hNT : (N:ℝ) ≤ T) (hB : 0 ≤ B) (hL : 0 < L)
    (hfail : ∀ (N : ℕ) (E : Set Ω), X.Reads (X.future z) E →
      (∫ ω in E, X.badCharge u T z N ω ∂X.law) ≤ L*(1+T+N)^4*Real.sqrt (X.law.real E))
    (hP : X.law.real (X.reversal z T u B N)ᶜ ≤ 28 * ((2+T)^12)⁻¹) (hP1 : 96*L ≤ P) :
    (N:ℝ)*X.ageDistance u (T+z) T ≤ 2*(X.mean (T+z) u-X.mean z u-X.mean T u) +
      (8*B + P + 8*((1+C)*Real.sqrt T)) := by
  have h := Speed.lineInput.{v}
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨hy, hmain⟩ := Diagram.center_charge h hs hu hT hz 0 N
  have he := Diagram.reversal_read h hk hz hT0 u B N
  have hme := he.nullSet (X.clock_cut h z).2.1
  have h1 := Diagram.piece_integral h hk hg hu hz hT0 hN hy he Subset.rfl
  have h2 : (∫ ω in (X.reversal z T u B N)ᶜ, X.centerCharge u T z N ω ∂X.law) ≤ 96*L := by
    refine (integral_mono hy.integrableOn (X.badCharge_integrable h u T z N).integrableOn
      (fun ω => X.centerCharge_le u T z N ω)).trans ((hfail N _ he.compl).trans ?_)
    have hsq : Real.sqrt (X.law.real (X.reversal z T u B N)ᶜ) ≤ 6 * ((2+T)^6)⁻¹ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, hP.trans ?_⟩
      have e : (6 * ((2+T)^6)⁻¹)^2 = 36 * ((2+T)^12)⁻¹ := by
        rw [mul_pow, inv_pow, ← pow_mul]; norm_num
      rw [e]
      gcongr
      norm_num
    have h3 : (1+T+N)^4 ≤ (2*(2+T))^4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    calc L*(1+T+N)^4*Real.sqrt (X.law.real (X.reversal z T u B N)ᶜ)
        ≤ L*(2*(2+T))^4*(6 * ((2+T)^6)⁻¹) := by gcongr
      _ = 96*L*((2+T)^2)⁻¹ := by
        have : 2+T ≠ 0 := by linarith
        field_simp
        ring
      _ ≤ 96*L*1 := by
        gcongr
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
      _ = 96*L := mul_one _
  have h4 : 8*B*X.law.real (X.reversal z T u B N) ≤ 8*B :=
    mul_le_of_le_one_right (by positivity) measureReal_le_one
  have h5 := integral_add_compl₀ hme hy
  have h6 := Diagram.envelope_upper (θ := 0) hs hu hT (by norm_num)
  linarith

end CellAgesProof

open CellAgesProof in
/-- A03: the comparison of ages at every prescribed cell of slopes, at every
positive fraction. -/
theorem cellAgesSupply : CellAgesSupply.{v} := by
  intro α hα
  obtain ⟨-, c, C, hc, hC, htest⟩ := testSupply.{v} α hα (1/4) ⟨by norm_num, le_rfl⟩
  obtain ⟨Cb, hCb, hbias⟩ := sticky_bias.{v} hα
  obtain ⟨H, hH, hgrad⟩ := gradient_input.{v} α
  obtain ⟨L, hL, hfail⟩ := Diagram.failure_changed.{v} hc hC hH (1/4)
  refine ⟨1/4, by norm_num, fun K hK => ?_⟩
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
  refine ⟨A, 4*(4+2*Q), hA0, by positivity, fun Ω _ X hX b r m T hr hr1 hb h1 h2 hT hTm hsize z hz => ?_⟩
  obtain ⟨hk, -, hs⟩ := htest Ω X hX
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
    ⟨sub_nonneg.2 ((hs.1 u (hu.trans (by norm_num))).1 T hT0.le).2.1, hbias Ω X hX u hu T hT⟩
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
    have h3 := charge_bound (P := 96*L*M) hk hs (hgrad Ω X hX) hbu hT hz hN1 hNT
      (by positivity) hL (fun N E hE => hfail Speed.lineInput.{v} hk hs (hgrad Ω X hX) hbu hT hz N E hE)
      hP (le_mul_of_one_le_right (by positivity) hM1)
    have h4 : (1+C)*Real.sqrt T ≤ (1+C)*M := by gcongr; exact hTR.trans hRM
    have h5 : Q*M = 8*((2*K+1)*M) + 96*L*M + 8*((1+C)*M) := by rw [hQ]; ring
    linarith
  have h6 := Diagram.gradient_average Speed.lineInput.{v} hs (hgrad Ω X hX) hbu hT0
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

end TetrominoDeposition.Ages
