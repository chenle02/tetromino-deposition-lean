/-
Le Chen. The closure: L:mix-local with constants common to all fractions.
Book, Chapter 19, L:mix-local (E:mix-33).
-/
module

public import TetrominoDeposition.Mix.Restrict.Exits
public import TetrominoDeposition.Endgame.LocalLayer
public import TetrominoDeposition.Endgame.LocalLossTail

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Restrict

open Graphical Cell Bridge
open Ages (Diagram)
open Endgame (Cut Moment power_moment div_power combine_prices real_one)

universe v

/-- A tail at the levels m/b ≥ 1 is a tail at all levels m > 0. -/
lemma all_levels {x b C m q : ℝ} {M : ℕ} (hC : 0 ≤ C) (hb : 0 < b) (hm : 0 < m) (hq : 0 ≤ q)
    (hqM : q ≤ M) (h1 : x ≤ 1) (h : 1 ≤ m/b → x ≤ C * (m/b)^(-(M:ℝ))) :
    x ≤ (C+1) * b^q * m^(-q) := by
  rw [mul_assoc, ← div_power hm hb]
  have h0 : 0 < m/b := div_pos hm hb
  by_cases hz : 1 ≤ m/b
  · refine (h hz).trans (mul_le_mul (by linarith)
      (Real.rpow_le_rpow_of_exponent_le hz (by linarith)) (by positivity) (by linarith))
  · refine h1.trans (one_le_mul_of_one_le_of_one_le (by linarith) ?_)
    rw [Real.rpow_neg h0.le]
    exact (one_le_inv₀ (by positivity)).2 (Real.rpow_le_one h0.le (le_of_not_ge hz) hq)

section
variable {S : Type v} [MeasurableSpace S] (X : Diagram S) (μ : Gaussian.Law)
  [IsProbabilityMeasure μ]

lemma current_meas (s : ℝ) (y : ℤ) : Measurable (X.current s y) :=
  ((X.evolve_joint s y).sub measurable_fst.eval).sub measurable_const

omit [IsProbabilityMeasure μ] in
lemma loss_ae (k : Cut) (s : ℝ) (y : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    AEMeasurable (restrictLoss X k s y r) (μ.prod X.law) := by
  have hN : Measurable fun w : Profile ℝ × S => X.N w.2 := X.clocks.1.1.comp measurable_snd
  have hB : Measurable fun w : Profile ℝ × S => X.B w.2 := X.clocks.2.1.comp measurable_snd
  have hF : Measurable fun w : Profile ℝ × S => fun i => w.1 i / X.d :=
    Measurable.of_eval fun i => measurable_fst.eval.div_const _
  refine ((Endgame.height_meas hN hB hF _ y).const_mul X.d).aemeasurable.sub
    (AEMeasurable.const_mul ?_ X.d)
  refine (Endgame.read_meas hN hB hF k (X.physical s) y r).aemeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Displace.good_ae X)] with w hw
  exact Endgame.read_eq hw.1 hr

lemma loss_exit (k : Cut) (s : ℝ) (y : ℤ) {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) :
    (μ.prod X.law).real {w | u < |restrictLoss X k s y r w|} ≤
      (μ.prod X.law).real (strays X k s y r) := by
  refine mono_pair fun w hg _ hw => ?_
  by_contra h
  have e := Endgame.limited_eq hg hr h
  change u < |restrictLoss X k s y r w| at hw
  unfold restrictLoss at hw
  rw [e, sub_self, abs_zero] at hw
  exact hw.not_ge hu

end

/-- The exit bounds for every order q ≥ 0. -/
theorem exits (hD : UniformDisplacement.{v}) (U : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q) :
    ∃ J : ℝ, 0 < J ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (n A : ℝ), 1 ≤ n →
      IsScale X n A → ∀ (μ : Gaussian.Law) [IsProbabilityMeasure μ], RoughBy U μ →
      ∀ s : Time, (s:ℝ) ≤ 2*n → ∀ (y : ℤ) (m : ℝ), 1 ≤ m →
        (μ.prod X.law).real (strays X .start s y (m*A^2)) ≤ J * m^(-q) ∧
        ∀ k : Cut, (μ.prod X.law).real (strays X k s y (m*A^2)) ≤ J * n * m^(-q) := by
  obtain ⟨Q,hQ,hP⟩ := priced hD U (⌈q⌉₊+1) (by omega)
  have hqM : q ≤ ((⌈q⌉₊+1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil q]
  refine ⟨(21*Q+1) * 1153^q,by positivity,fun S _ X n A hn hA μ _ hμ s hs y m hm => ?_⟩
  obtain ⟨K,hK,hAK,hKA⟩ := scale_double hn hA
  have hP' := hP S X n A K hn hA.1 hK μ hμ
  have hA2 : 0 < A^2 := pow_pos (one_pos.trans_le hA.1) 2
  have hm0 : 0 < m := one_pos.trans_le hm
  have hpow : 0 < (1153:ℝ)^q * m^(-q) := by positivity
  constructor
  · refine (all_levels (b := 1153) hQ.le (by norm_num) hm0 hq hqM (real_one _ _) fun hz =>
      start_tail hP' hA.1 hAK hKA hz hs y ?_).trans ?_
    · have : 0 < m*A^2 := mul_pos hm0 hA2
      linarith
    · nlinarith
  · intro k
    refine (all_levels (b := 1153) (C := 21*n*Q) (by positivity) (by norm_num) hm0 hq hqM
      (real_one _ _) fun hz => path_tail hP' hQ hn hA.1 hAK hKA hz hs y ?_ k).trans ?_
    · have : 0 < m*A^2 := mul_pos hm0 hA2
      linarith
    · have : 21*n*Q+1 ≤ (21*Q+1)*n := by linarith
      calc _ = (21*n*Q+1)*((1153:ℝ)^q * m^(-q)) := by ring
        _ ≤ (21*Q+1)*n*((1153:ℝ)^q * m^(-q)) := mul_le_mul_of_nonneg_right this hpow.le
        _ = _ := by ring

/-- The moments of the gain. -/
theorem gains (hD : UniformDisplacement.{v}) (U : ℕ → ℝ) (q : ℝ) (hq : 1 ≤ q) :
    ∃ G : ℝ, ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (n A : ℝ), 1 ≤ n →
      IsScale X n A → ∀ (μ : Gaussian.Law) [IsProbabilityMeasure μ], RoughBy U μ →
      ∀ s : Time, (s:ℝ) ≤ 2*n → ∀ y : ℤ,
        Moment (μ.prod X.law) (X.current s y) q G A := by
  obtain ⟨Q,hQ,hP⟩ := priced hD U (⌈2*q⌉₊+1) (by omega)
  have hqM : 2*q ≤ ((⌈2*q⌉₊+1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil (2*q)]
  refine ⟨2*((Q+1)*5^(2*q)+1),fun S _ X n A hn hA μ _ hμ s hs y => ?_⟩
  obtain ⟨K,hK,hAK,hKA⟩ := scale_double hn hA
  have hP' := hP S X n A K hn hA.1 hK μ hμ
  have hA0 : 0 < A := one_pos.trans_le hA.1
  refine power_moment (current_meas X s y).aemeasurable (by linarith) (by positivity) hA0
    fun z hz => ?_
  refine all_levels (b := 5) hQ.le (by norm_num) (by linarith) (by linarith) hqM (real_one _ _)
    fun hz' => (mono_pair fun w hg hd hw hh => ?_).trans (hP'.safe (z/5) hz' s s.2 hs y)
  have h := gain_abs hg hd hA0 hAK hKA (by linarith) hh
  rw [show 5*(z/5*A) = A*z by ring] at h
  exact h.not_gt hw

/-- The crude tail of the loss, at every radius. -/
theorem crude (hD : UniformDisplacement.{v}) (U : ℕ → ℝ) (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (n A : ℝ), 1 ≤ n →
      IsScale X n A → ∀ (μ : Gaussian.Law) [IsProbabilityMeasure μ], RoughBy U μ →
      ∀ s : Time, (s:ℝ) ≤ 2*n → ∀ (y : ℤ) (r : ℝ), 0 ≤ r → ∀ (k : Cut) (u : ℝ), 0 < u →
        (μ.prod X.law).real {w | u < |restrictLoss X k s y r w|} ≤ C * n^p * u^(-p) := by
  obtain ⟨Q,hQ,hP⟩ := priced hD U (⌈p⌉₊+1) (by omega)
  have hpM : p ≤ ((⌈p⌉₊+1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil p]
  refine ⟨(2*Q+1)*71^p,by positivity,fun S _ X n A hn hA μ _ hμ s hs y r hr k u hu => ?_⟩
  obtain ⟨K,hK,hAK,hKA⟩ := scale_double hn hA
  have hP' := hP S X n A K hn hA.1 hK μ hμ
  have hn0 : 0 < n := by linarith
  have hAn : A ≤ n := by nlinarith [scale_square hn0.le hA, hA.1]
  refine (all_levels (b := 71*n) (C := 2*Q) (by positivity) (by positivity) hu hp.le hpM
    (real_one _ _) fun hz => ?_).trans_eq (by rw [Real.mul_rpow (by norm_num) hn0.le]; ring)
  refine (mono_pair (F := {w | ¬ Safe X A K (u/(71*n)) s y w.2 w.1} ∪
    {w | ¬ Quiet X (4*n*(u/(71*n))) 0 s y w.2}) fun w hg hd hw => ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add (hP'.safe _ hz s s.2 hs y)
      (hP'.still _ hz s hs y)).trans_eq (by ring)))
  by_contra hh
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hh
  have h := loss_crude hn hA.1 hAn hAK hKA hz hs hg hd hh.1 hh.2 hr k
  rw [mul_div_cancel₀ _ (by positivity : 71*n ≠ 0)] at h
  exact h.not_gt hw

/-- The moments of the loss. -/
theorem losses (hD : UniformDisplacement.{v}) (U : ℕ → ℝ) (q H c ε : ℝ) (hq : 1 ≤ q)
    (hH : 0 < H) (hc : 0 < c) (hε : 0 < ε) :
    ∃ E : ℝ, ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (n A : ℝ), 1 ≤ n →
      IsScale X n A → ∀ (μ : Gaussian.Law) [IsProbabilityMeasure μ], RoughBy U μ →
      ∀ s : Time, (s:ℝ) ≤ 2*n → ∀ (y : ℤ) (m : ℝ), 1 ≤ m → c*n^ε ≤ m → ∀ k : Cut,
        Moment (μ.prod X.law) (restrictLoss X k s y (m*A^2)) q E (n^(-H)) := by
  set a : ℝ := (H+1)*(2*(2*q)) with ha
  have ha0 : 0 < a := by positivity
  set e : ℝ := (a+1)/ε with he
  have he0 : 0 < e := by positivity
  obtain ⟨J,hJ,hout⟩ := exits hD U e he0.le
  obtain ⟨C,hC,hcr⟩ := crude hD U (2*(2*q)) (by positivity)
  refine ⟨2*((J*c^(-e)+C)+1),fun S _ X n A hn hA μ _ hμ s hs y m hm hcm k => ?_⟩
  have hn0 : 0 < n := by linarith
  have hr : 0 ≤ m*A^2 := by positivity
  refine power_moment (loss_ae X μ k s y hr) (by linarith) (by positivity) (by positivity)
    fun z hz => ?_
  have hz0 : 0 < z := by linarith
  refine combine_prices (T := n) (M := H) (p := 2*q) hn0 hz0 hC (by positivity)
    measureReal_nonneg ?_ ?_
  · refine (loss_exit X μ k s y hr (by positivity)).trans
      (((hout S X n A hn hA μ hμ s hs y m hm).2 k).trans ?_)
    have h1 : m^(-e) ≤ (c*n^ε)^(-e) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hcm (by linarith)
    have h2 : n * (c*n^ε)^(-e) = c^(-e) * n^(-a) := by
      rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hn0.le,
        show ε * -e = -(a+1) by rw [he]; field_simp]
      rw [mul_left_comm]
      congr 1
      nth_rewrite 1 [← Real.rpow_one n]
      rw [← Real.rpow_add hn0]
      congr 1
      ring
    calc J*n*m^(-e) ≤ J*n*(c*n^ε)^(-e) := by gcongr
      _ = J*c^(-e)*n^(-a) := by rw [mul_assoc, h2, mul_assoc]
  · exact hcr S X n A hn hA μ hμ s hs y _ hr k _ (by positivity)

/-- **L:mix-local** from the displacement bound of B7. -/
theorem uniformRestriction (hD : UniformDisplacement.{v}) : UniformRestriction.{v} := by
  intro U
  have hG := fun (q : ℝ) (hq : 1 ≤ q) => gains hD U q hq
  have hJ := fun (q : ℝ) (hq : 1 ≤ q) => exits hD U q (by linarith)
  have hE := fun (q H c ε : ℝ) (h : 1 ≤ q ∧ 0 < H ∧ 0 < c ∧ 0 < ε) =>
    losses hD U q H c ε h.1 h.2.1 h.2.2.1 h.2.2.2
  classical
  refine ⟨fun q => if h : 1 ≤ q then (hG q h).choose else 0,
    fun q => if h : 1 ≤ q then (hJ q h).choose else 0,
    fun q H c ε => if h : 1 ≤ q ∧ 0 < H ∧ 0 < c ∧ 0 < ε then (hE q H c ε h).choose else 0,
    fun S _ X n A hn hA μ _ hμ s hs hs2 y q hq => ?_⟩
  lift s to ℝ≥0 using hs
  refine ⟨?_,fun m hm => ?_,fun H c ε hH hc hε m hm hcm k => ?_⟩
  · simp only [dite_eq_left hq]
    exact (hG q hq).choose_spec S X n A hn hA μ hμ s hs2 y
  · simp only [dite_eq_left hq]
    obtain ⟨h1,h2⟩ := (hJ q hq).choose_spec.2 S X n A hn hA μ hμ s hs2 y m hm
    exact ⟨h1,h2 .path⟩
  · have h : 1 ≤ q ∧ 0 < H ∧ 0 < c ∧ 0 < ε := ⟨hq,hH,hc,hε⟩
    simp only [dite_eq_left h]
    exact (hE q H c ε h).choose_spec S X n A hn hA μ hμ s hs2 y m hm hcm k

/-- The unit G2. -/
theorem restrictionSupply : RestrictionSupply.{v} := ⟨walkRough,uniformRestriction⟩

end TetrominoDeposition.Mix.Restrict
