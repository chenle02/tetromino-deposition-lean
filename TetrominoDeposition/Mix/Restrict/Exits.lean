/-
Le Chen. The prices of the good events with one constant, the two exit
bounds and the crude bound of the loss. Book, Chapter 19, proof of L:mix-local.
-/
module

public import TetrominoDeposition.Mix.Restrict.Scale
public import TetrominoDeposition.Mix.Restrict.Tails
public import TetrominoDeposition.Endgame.LocalEvent

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Restrict

open Graphical Cell Bridge
open Ages (Diagram)
open Endgame (Cut linearProfile exp_price)

universe v

/-- Every good event at the level z fails with probability at most Q z^(-M). -/
structure Priced {S : Type v} [MeasurableSpace S] (X : Diagram S) (μ : Gaussian.Law)
    (n A K Q : ℝ) (M : ℕ) : Prop where
  safe : ∀ z : ℝ, 1 ≤ z → ∀ s : ℝ, 0 ≤ s → s ≤ 2*n → ∀ y : ℤ,
    (μ.prod X.law).real {w | ¬ Safe X A K z s y w.2 w.1} ≤ Q * z^(-(M:ℝ))
  calm : ∀ z : ℝ, 1 ≤ z → ∀ p : ℝ, 0 ≤ p → p ≤ 2*n → ∀ (a : ℝ) (y : ℤ),
    (μ.prod X.law).real {w | ¬ Calm X K z a p y w.2} ≤ Q * z^(-(M:ℝ))
  quiet : ∀ z : ℝ, 1 ≤ z → ∀ a t : Time, a ≤ t → (t:ℝ) - a ≤ 1 → ∀ x : ℤ,
    (μ.prod X.law).real {w | ¬ Quiet X (10*z) a t x w.2} ≤ Q * z^(-(M:ℝ))
  still : ∀ z : ℝ, 1 ≤ z → ∀ s : Time, (s:ℝ) ≤ 2*n → ∀ x : ℤ,
    (μ.prod X.law).real {w | ¬ Quiet X (4*n*z) 0 s x w.2} ≤ Q * z^(-(M:ℝ))

/-- One constant Q for all fractions, scales, and laws with the moment constants U. -/
theorem priced (hD : UniformDisplacement.{v}) (U : ℕ → ℝ) (M : ℕ) (hM : 1 ≤ M) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (n A K : ℝ), 1 ≤ n →
      1 ≤ A → IsScale X (2*n) K → ∀ (μ : Gaussian.Law) [IsProbabilityMeasure μ], RoughBy U μ →
        Priced X μ n A K Q M := by
  obtain ⟨_,c,C,_,hc,hC,hD⟩ := hD
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  obtain ⟨G,hG,hrough⟩ := rough_tail U M hM
  obtain ⟨E,hE,hexp⟩ := exp_price hc hM0
  obtain ⟨F,hF,hexp1⟩ := exp_price one_pos hM0
  refine ⟨G + 2*(C*E) + 2*F,by positivity,fun S _ X n A K hn hA hK μ _ hμ => ?_⟩
  have hK0 : 0 < K := one_pos.trans_le hK.1
  have ht : Tested X c C (2*n) K := by
    obtain ⟨h1,h2⟩ := hD S X (2*n) K (by linarith) hK
    refine fun z hz => ⟨h1 z hz 0 0 le_rfl (by rw [sub_self]; positivity),
      fun r hr hr' => ((h2 r hr hr').1 z hz).1⟩
  have up {x g e f w : ℝ} (hw : 0 < w) (hg : g ≤ G) (he : e ≤ 2*(C*E)) (hf : f ≤ 2*F)
      (h : x ≤ (g+e+f)*w) : x ≤ (G + 2*(C*E) + 2*F)*w :=
    h.trans (mul_le_mul_of_nonneg_right (by linarith) hw.le)
  have hCE : 0 < C*E := mul_pos hC hE
  have cost (z : ℝ) (hz : 1 ≤ z) : C * Real.exp (-(c*z)) ≤ C*E*z^(-(M:ℝ)) := by
    rw [mul_assoc, ← neg_mul]
    exact mul_le_mul_of_nonneg_left (hexp z hz) hC.le
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz s hs hsn y
    refine up (g := G) (e := 2*(C*E)) (f := 0) (Real.rpow_pos_of_pos (by linarith) _)
      le_rfl le_rfl (by positivity) ?_
    refine (safe_tail μ hz ht (hrough μ hμ A z hA hz y) hK0 hs hsn).trans ?_
    linarith [cost z hz]
  · intro z hz p hp hpn a y
    refine up (g := 0) (e := 2*(C*E)) (f := 0) (Real.rpow_pos_of_pos (by linarith) _)
      hG.le le_rfl (by positivity) ?_
    have h0 : 0 < z^(-(M:ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    refine (real_second μ _).trans_le
      ((calm_tail ht hK0 (one_pos.trans_le hz) hp hpn a y).trans ((cost z hz).trans ?_))
    nlinarith [mul_pos hCE h0]
  · intro z hz a t hat h1 x
    refine up (g := 0) (e := 0) (f := 2*F) (Real.rpow_pos_of_pos (by linarith) _)
      hG.le (by positivity) le_rfl ?_
    refine (real_second μ _).trans_le ((quiet_tail hat h1 x hz).trans ?_)
    linarith [hexp1 z hz]
  · intro z hz s hs x
    refine up (g := 0) (e := 0) (f := 2*F) (Real.rpow_pos_of_pos (by linarith) _)
      hG.le (by positivity) le_rfl ?_
    refine (real_second μ _).trans_le ((still_tail bot_le x _).trans ?_)
    have he := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have h2 : Real.exp 1/2 * ((s:ℝ) - ((0:Time):ℝ)) - 4*n*z ≤ -1*z := by
      rw [NNReal.coe_zero, sub_zero]
      have h3 : Real.exp 1/2 * (s:ℝ) ≤ 3*n := by nlinarith [s.2]
      have h4 : n ≤ n*z := le_mul_of_one_le_right (by linarith) hz
      have h5 : z ≤ n*z := le_mul_of_one_le_left (by linarith) hn
      linarith
    refine (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 h2).trans (hexp1 z hz))
      zero_le_two).trans_eq ?_
    ring

variable {S : Type v} [MeasurableSpace S] {X : Diagram S} {μ : Gaussian.Law}
  [IsProbabilityMeasure μ] {n A K Q z r : ℝ} {M : ℕ} {s : Time}

/-- Inclusion outside a null set, for the product law. -/
lemma mono_pair {E F : Set (Profile ℝ × S)}
    (h : ∀ w : Profile ℝ × S, good (X.N w.2) → exactDepth (X.N w.2) → w ∈ E → w ∈ F) :
    (μ.prod X.law).real E ≤ (μ.prod X.law).real F := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Displace.good_ae X)] with w hw
  exact h w hw.1 hw.2

/-- **Starts.** -/
theorem start_tail (hP : Priced X μ n A K Q M) (hA : 1 ≤ A) (hAK : A ≤ K) (hKA : K ≤ 2*A)
    (hz : 1 ≤ z) (hs : (s:ℝ) ≤ 2*n) (y : ℤ) (hr : 64*(z*A^2) ≤ r) :
    (μ.prod X.law).real (strays X .start s y r) ≤ Q * z^(-(M:ℝ)) := by
  refine (mono_pair fun w hn hd hw hh => ?_).trans (hP.safe z hz s s.2 hs y)
  exact start_near hn hd (one_pos.trans_le hA) hAK hKA (by linarith) hh hr hw

/-- **Paths.** The grid has at most 4n steps of length at most one. -/
theorem path_tail (hP : Priced X μ n A K Q M) (hQ : 0 < Q) (hn : 1 ≤ n) (hA : 1 ≤ A)
    (hAK : A ≤ K) (hKA : K ≤ 2*A) (hz : 1 ≤ z) (hs : (s:ℝ) ≤ 2*n) (y : ℤ)
    (hr : 1152*(z*A^2) < r) (k : Cut) :
    (μ.prod X.law).real (strays X k s y r) ≤ 21*n*Q * z^(-(M:ℝ)) := by
  classical
  set N : ℕ := ⌈(s:ℝ)⌉₊ + 1 with hNdef
  have hN : 0 < N := Nat.succ_pos _
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hsN : (s:ℝ) ≤ N := by
    rw [hNdef]; push_cast; linarith [Nat.le_ceil (s:ℝ)]
  have hNn : (N:ℝ) ≤ 4*n := by
    rw [hNdef]; push_cast; linarith [(Nat.ceil_lt_add_one (NNReal.coe_nonneg s))]
  let T : ℕ → Time := fun j => (j:ℝ≥0) * (s / (N:ℝ≥0))
  have hTr (j : ℕ) : ((T j : Time) : ℝ) = j * ((s:ℝ)/N) := by simp [T]
  have hT0 : T 0 = 0 := by simp [T]
  have hTN : T N = s := mul_div_cancel₀ s (by exact_mod_cast hN.ne')
  have hmono : Monotone T := fun i j h => by
    change (i:ℝ≥0) * _ ≤ (j:ℝ≥0) * _
    gcongr
  have hstep (j : ℕ) : ((T (j+1):Time):ℝ) - T j ≤ 1 := by
    rw [hTr, hTr]; push_cast
    have : (s:ℝ)/N ≤ 1 := (div_le_one hNr).2 hsN
    linarith
  have hle (j : ℕ) (hj : j < N) : T (j+1) ≤ s := hTN ▸ hmono hj
  have hle' (j : ℕ) (hj : j < N) : ((T j : Time) : ℝ) ≤ s := by
    exact_mod_cast (hmono j.le_succ).trans (hle j hj)
  let R : ℤ := (⌊r⌋₊:ℕ)
  let B (j : ℕ) : Set (Profile ℝ × S) := {w | ¬ Calm X K z (T j) ((s:ℝ) - T j) y w.2} ∪
    (({w | ¬ Safe X A K z (T (j+1)) (y+R) w.2 w.1} ∪
        {w | ¬ Quiet X (10*z) (T j) (T (j+1)) (y+R) w.2}) ∪
      ({w | ¬ Safe X A K z (T (j+1)) (y-R) w.2 w.1} ∪
        {w | ¬ Quiet X (10*z) (T j) (T (j+1)) (y-R) w.2}))
  set b := Q * z^(-(M:ℝ)) with hb
  have hb0 : 0 < b := mul_pos hQ (Real.rpow_pos_of_pos (by linarith) _)
  have hB (j : ℕ) (hj : j < N) : (μ.prod X.law).real (B j) ≤ 5*b := by
    have h1 := hP.calm z hz ((s:ℝ) - T j) (sub_nonneg.2 (hle' j hj))
      (by linarith [NNReal.coe_nonneg (T j)]) (T j) y
    have hsj : ((T (j+1) : Time) : ℝ) ≤ 2*n := le_trans (by exact_mod_cast hle j hj) hs
    have h2 (x : ℤ) := hP.safe z hz (T (j+1)) (T (j+1)).2 hsj x
    have h3 (x : ℤ) := hP.quiet z hz (T j) (T (j+1)) (hmono j.le_succ) (hstep j) x
    refine (measureReal_union_le _ _).trans (((add_le_add h1 ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add (h2 (y+R)) (h3 (y+R))))
        ((measureReal_union_le _ _).trans (add_le_add (h2 (y-R)) (h3 (y-R))))))).trans_eq ?_))
    ring
  have hsub : (μ.prod X.law).real (strays X k s y r) ≤ (μ.prod X.law).real
      ({w | ¬ Safe X A K z s y w.2 w.1} ∪ ⋃ j ∈ Finset.range N, B j) := by
    refine mono_pair fun w hg hd hw => ?_
    by_contra hh
    simp only [mem_union, mem_iUnion, not_or, not_exists, Finset.mem_range] at hh
    obtain ⟨hy,hh⟩ := hh
    refine path_near hg hd hA hAK hKA hz hr (not_not.1 hy) T N hT0 hTN hmono hstep
      (fun j hj => ?_) (fun j hj x hx => ?_) hN k hw
    · by_contra hc
      exact hh j hj (Or.inl hc)
    · by_contra hc
      rcases not_and_or.1 hc with hc | hc <;> rcases hx with rfl | rfl
      · exact hh j hj (Or.inr (Or.inl (Or.inl hc)))
      · exact hh j hj (Or.inr (Or.inr (Or.inl hc)))
      · exact hh j hj (Or.inr (Or.inl (Or.inr hc)))
      · exact hh j hj (Or.inr (Or.inr (Or.inr hc)))
  refine hsub.trans ((measureReal_union_le _ _).trans ?_)
  have h2 : (μ.prod X.law).real (⋃ j ∈ Finset.range N, B j) ≤ N*(5*b) := by
    refine (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun j hj => hB j (Finset.mem_range.1 hj)).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 := hP.safe z hz s s.2 hs y
  have h3 := mul_le_mul_of_nonneg_right hNn (show 0 ≤ 5*b by positivity)
  have h4 : b ≤ n*b := le_mul_of_one_le_left hb0.le hn
  calc _ ≤ b + N*(5*b) := add_le_add h1 h2
    _ ≤ 21*(n*b) := by linarith
    _ = _ := by rw [hb]; ring

/-- The loss is at most the gain, the mean growth and the S noise of the path that stays. -/
lemma loss_crude (hn : 1 ≤ n) (hA : 1 ≤ A) (hAn : A ≤ n) (hAK : A ≤ K) (hKA : K ≤ 2*A)
    (hz : 1 ≤ z) (hs : (s:ℝ) ≤ 2*n) {y : ℤ} {w : Profile ℝ × S} (hg : good (X.N w.2))
    (hd : exactDepth (X.N w.2)) (hy : Safe X A K z s y w.2 w.1)
    (hq : Quiet X (4*n*z) 0 s y w.2) (hr : 0 ≤ r) (k : Cut) :
    |restrictLoss X k s y r w| ≤ 71*n*z := by
  have hz0 : 0 < z := one_pos.trans_le hz
  have h0 : 0 ≤ restrictLoss X k s y r w := by
    unfold restrictLoss
    have := mul_le_mul_of_nonneg_left (Endgame.limited_le (k := k) (y := y) (b := X.B w.2)
      (s := X.physical s) (X := fun i => w.1 i / X.d) hg hr) X.d_pos.le
    linarith
  rw [abs_of_nonneg h0]
  have h1 := mul_le_mul_of_nonneg_left (limited_marks (b := X.B w.2) hg hr k (X.physical s) y
    (fun i => w.1 i / X.d)) X.d_pos.le
  rw [mul_add, mul_div_cancel₀ _ X.d_pos.ne', clock_eq] at h1
  have h2 := marks_noise X hg.1 (show (0:Time) ≤ s from bot_le) y
  rw [clock_zero, NNReal.coe_zero, sub_zero] at h2
  have h3 := (abs_le.1 (hq 0 ⟨le_rfl,bot_le⟩)).1
  have h4 := (le_abs_self _).trans (gain_abs hg hd (one_pos.trans_le hA) hAK hKA hz0.le hy)
  change X.evolve s w.1 w.2 y - w.1 y - s * X.speed 0 ≤ _ at h4
  obtain ⟨-,-,he,hg0⟩ := sticky_speed X
  have he1 := Real.exp_one_lt_d9
  have hg1 : 0 ≤ X.speed 0 := by simpa using (he 0).2
  have h5 : (s:ℝ) * X.speed 0 ≤ 62*n := by
    have : X.speed 0 ≤ 31 := by linarith
    have := mul_le_mul hs this hg1 (by linarith)
    linarith
  have h6 : z*A ≤ n*z := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hAn hz0.le
  have h7 : n ≤ n*z := le_mul_of_one_le_right (by linarith) hz
  unfold restrictLoss
  rw [height_evolve, clock_eq]
  linarith

end TetrominoDeposition.Mix.Restrict
