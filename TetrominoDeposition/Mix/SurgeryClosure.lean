/-
Le Chen. The recursion for the time near a tie from the change of clocks
after one cut. Book, Chapter 19, proof of L:mix-space.
-/
module

public import TetrominoDeposition.Mix.SurgeryTimes
public import TetrominoDeposition.Mix.SiteCountClosure
public import TetrominoDeposition.Cell.ContactSurgeryClosure

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Ages Cell

universe v

/-- The short times and the marked times, with all their factors. -/
lemma surgery_budget {A Q γ : ℝ} (hA : 1 ≤ A) (hQ : 0 ≤ Q) (hγ : 0 < γ) (p : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ h R d : ℝ, ∀ J : ℕ, 1 ≤ h → 0 ≤ R → R ≤ A * h^Q → J ≤ A * h^Q → d ≤ 1 →
      0 ≤ d → R * ((2*h + d) * (1+h)^p) + A * Real.exp (A * h^γ) *
        (J * (R * ((2*J + d) * (1+J)^p))) ≤ B * Real.exp (B * h^γ) := by
  obtain ⟨C₁,hC₁,g₁⟩ := ContactSurgery.poly_exp (Q+1+p) hγ
  obtain ⟨C₂,hC₂,g₂⟩ := ContactSurgery.poly_exp (Q*((p+3 : ℕ):ℝ)) hγ
  let U := A * (3*2^p) * C₁ + A * (3*2^p) * (A^(p+3) * C₂)
  have hU : 1 ≤ U := by
    have h1 : 1 ≤ A * (3*2^p) * C₁ := by
      have : (1:ℝ) ≤ 3*2^p := by linarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := p)]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA this) hC₁
    exact h1.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨max U (1+A),hU.trans (le_max_left _ _),fun h R d J hh hR hR' hJ hd hd0 => ?_⟩
  have h0 : 0 < h := by linarith
  have hE : 1 ≤ Real.exp (A * h^γ) := Real.one_le_exp (by positivity)
  have hx : 0 ≤ A * h^Q := by positivity
  have hx1 : 1 ≤ A * h^Q := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hh hQ)
  have t₁ : R * ((2*h + d) * (1+h)^p) ≤ A * (3*2^p) * C₁ * Real.exp (h^γ) := by
    calc R * ((2*h + d) * (1+h)^p) ≤ A * h^Q * ((3*h) * (2*h)^p) := by
          gcongr <;> linarith
      _ = A * (3*2^p) * h^(Q+1+p) := by
        rw [Real.rpow_add h0, Real.rpow_add h0, Real.rpow_one, Real.rpow_natCast, mul_pow]; ring
      _ ≤ A * (3*2^p) * (C₁ * Real.exp (h^γ)) := by gcongr; exact g₁ h hh
      _ = _ := by ring
  have t₂ : (J:ℝ) * (R * ((2*J + d) * (1+J)^p)) ≤ 3*2^p * (A^(p+3) * C₂) * Real.exp (h^γ) := by
    set x := A * h^Q with hxdef
    calc (J:ℝ) * (R * ((2*J + d) * (1+J)^p)) ≤ x * (x * ((3*x) * (2*x)^p)) := by
          gcongr <;> linarith
      _ = 3*2^p * x^(p+3) := by rw [mul_pow]; ring
      _ = 3*2^p * (A^(p+3) * h^(Q*((p+3 : ℕ):ℝ))) := by
        rw [hxdef, mul_pow, Real.rpow_mul h0.le, Real.rpow_natCast]
      _ ≤ 3*2^p * (A^(p+3) * (C₂ * Real.exp (h^γ))) := by gcongr; exact g₂ h hh
      _ = _ := by ring
  calc _ ≤ A * (3*2^p) * C₁ * Real.exp (h^γ) * Real.exp (A * h^γ) + A * Real.exp (A * h^γ) *
        (3*2^p * (A^(p+3) * C₂) * Real.exp (h^γ)) :=
        add_le_add (t₁.trans (le_mul_of_one_le_right (by positivity) hE))
          (mul_le_mul_of_nonneg_left t₂ (by positivity))
    _ = U * Real.exp ((1+A) * h^γ) := by
      rw [show (1+A) * h^γ = h^γ + A * h^γ by ring, Real.exp_add]; ring
    _ ≤ _ := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _

/-- The recursion of L:mix-space from the change of clocks after one cut. -/
theorem recursion_of_surgery (hs : UniformTouchSurgery.{v}) : UniformTouchRecursion.{v} := by
  obtain ⟨η,hη,hη1,hs⟩ := hs
  refine ⟨η,hη,hη1,fun om hom hom' p => ?_⟩
  obtain ⟨A,D,c,H,Q,hA,hD,hc,hH,hQ,hs⟩ := hs om hom hom'
  obtain ⟨B,hB,budget⟩ := surgery_budget hA hQ (sub_pos.mpr hη1) p
  refine ⟨B+A,D,c,H,by linarith,hD,hc,hH,fun S _ X T hT m hm h hh => ?_⟩
  have hh1 := hH.trans hh
  have hT0 : 0 ≤ T := X.pos.le.trans hT
  have hd := unit_pos X
  obtain ⟨R,J,hR,hR',hJ,hs⟩ := hs S X T hT m hm h hh
  have hM : 0 ≤ priceMoment X T m p := zero_le_one.trans (one_le_moment X hT m p)
  set M := priceMoment X T m p
  let G := A * Real.exp (A * h^(1-η))
  have hG : 0 ≤ G := by positivity
  let V := fun (a : ℤ) (r : ℝ) => ENNReal.ofReal G *
    ∑ j ∈ Finset.range J, markLaw X T m a j R r
  let F := fun (a : ℤ) (r : ℝ) => ENNReal.ofReal A * ∑' l : ℕ, (if h ≤ D * 2^l then
    ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ) * (1-om)))) *
      X.law (touches X T r m a (D * 2^l)) else 0)
  let K := Ioc 0 T ∩ Iic R
  have hK : MeasurableSet K := measurableSet_Ioc.inter measurableSet_Iic
  have hKv : volume K ≤ ENNReal.ofReal R := by
    refine (measure_mono (show K ⊆ Ioc 0 R from fun s hs => ⟨hs.1.1,hs.2⟩)).trans ?_
    rw [Real.volume_Ioc, sub_zero]
  have hVm : ∀ a, Measurable (V a) := fun a =>
    (Finset.measurable_fun_sum (Finset.range J) (f := fun (j : ℕ) r => markLaw X T m a j R r)
      fun j _ => markLaw_meas X a j R).const_mul (ENNReal.ofReal G)
  have parts : ∀ a : ℤ, ∫⁻ r in Ioc 0 T, X.law (touches X T r m a h) ≤
      (∫⁻ r in K, X.law (touches X T r m a h)) +
        ((∫⁻ r in Ioc 0 T, V a r) + ∫⁻ r in Ioc 0 T, F a r) := by
    intro a
    rw [← lintegral_add_left (hVm a),
      ← lintegral_inter_add_sdiff _ (Ioc 0 T) (measurableSet_Iic (a := R))]
    refine add_le_add le_rfl ?_
    refine le_trans (setLIntegral_mono_ae' (measurableSet_Ioc.diff measurableSet_Iic) ?_)
      (lintegral_mono_set sdiff_subset)
    have hne : ∀ᵐ r : ℝ, r ≠ T := by
      rw [ae_iff]; simp
    filter_upwards [hne] with r hr hrK
    have hrT : r < T := lt_of_le_of_ne hrK.1.2 hr
    refine (hs r (not_le.1 hrK.2) hrT a).trans (add_le_add ?_ le_rfl)
    have hj : ∑ j ∈ Finset.range J, X.law (lastTouches X T r m a (j:ℝ) R) ≤
        ∑ j ∈ Finset.range J, markLaw X T m a (j:ℝ) R r :=
      Finset.sum_le_sum fun j _ => last_le_mark X hT0 hm a j R ⟨hrK.1.1,hrT⟩
    exact mul_le_mul_right hj (ENNReal.ofReal G)
  have marks : ∑' a : ℤ, priceWeight X p a * ∫⁻ r in Ioc 0 T, V a r ≤
      ENNReal.ofReal (G * (J * (R * ((2*J + X.d) * (1+J)^p))) * M) := by
    have e : ∀ a : ℤ, priceWeight X p a * ∫⁻ r in Ioc 0 T, V a r =
        ENNReal.ofReal G * ∑ j ∈ Finset.range J, priceWeight X p a *
          ∫⁻ r in Ioc 0 T, markLaw X T m a j R r := by
      intro a
      simp only [V]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum (Finset.range J) (f := fun (j : ℕ) r => markLaw X T m a j R r)
          fun j _ => markLaw_meas X a j R, mul_left_comm, Finset.mul_sum]
    rw [tsum_congr e, ENNReal.tsum_mul_left,
      Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    calc _ ≤ ENNReal.ofReal G * ∑ _j ∈ Finset.range J,
          ENNReal.ofReal (R * ((2*J + X.d) * (1+J)^p * M)) := by
          refine mul_le_mul_right (Finset.sum_le_sum fun j hj => ?_) _
          refine (mark_cost X hT hm p (Nat.cast_nonneg j) R).trans ?_
          rw [← ENNReal.ofReal_mul hR]
          have hj' : (j:ℝ) ≤ J := by exact_mod_cast (Finset.mem_range.1 hj).le
          refine ENNReal.ofReal_le_ofReal ?_
          gcongr
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hG]
          congr 1
          ring
  have step : touchTime X T m p h ≤ ∑' a : ℤ, priceWeight X p a *
      ((∫⁻ r in K, X.law (touches X T r m a h)) +
        ((∫⁻ r in Ioc 0 T, V a r) + ∫⁻ r in Ioc 0 T, F a r)) :=
    tsum_le_tsum fun a => mul_le_mul_right (parts a) _
  refine step.trans ?_
  simp only [mul_add]
  rw [tsum_add, tsum_add, ← add_assoc]
  refine add_le_add ?_ ?_
  · refine (add_le_add ((surgery_short X hT hm p (by linarith) hK inter_subset_left).trans
      (mul_le_mul_left hKv _)) marks).trans ?_
    rw [← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := budget h R X.d J hh1 hR hR' hJ (mesh_le_one X) hd.le
    calc _ = (R * ((2*h + X.d) * (1+h)^p) + A * Real.exp (A * h^(1-η)) *
          (J * (R * ((2*J + X.d) * (1+J)^p)))) * M := by ring
      _ ≤ B * Real.exp (B * h^(1-η)) * M := mul_le_mul_of_nonneg_right hb hM
      _ ≤ (B+A) * Real.exp ((B+A) * h^(1-η)) * M := by gcongr <;> linarith
      _ = _ := by ring
  · rw [failed_cost X hT0 hm p A D _ fun l => h ≤ D * 2^l]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

/-- E:mix-5 from the change of clocks after one cut. -/
theorem time_of_surgery (hs : UniformTouchSurgery.{v}) : UniformTouchTime.{v} :=
  time_of_recursion (recursion_of_surgery hs)

/-- E:mix-32 from the change of clocks and the two inputs of the position count. -/
theorem count_of_surgery (hs : UniformTouchSurgery.{v}) (hw : UniformWinnerCount.{v})
    (hl : UniformLateRecursion.{v}) : UniformTouchCount.{v} :=
  count_of_parts (time_of_surgery hs) hw hl

end TetrominoDeposition.Mix
