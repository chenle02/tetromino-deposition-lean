/-
Le Chen. T:sh-order. The covariance at the radii r and 2r. A gain restricted to r
does not distinguish them. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Response.Slope

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh

open Graphical Cell Endgame Endgame.Curvature

universe u

namespace Response

variable {ρ v z p : ℝ} {n : Counts} {s : Time} {X U V : Profile ℝ} {t k : ℕ}
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0} {K : Ω → ℕ}
  {g : Ω × Profile ℝ → ℝ}

/-! ### The covariance at two radii -/

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
lemma cov_swap [SFinite P] [SFinite ν] (hg : Reads ρ v N s g) (hn : ∀ᵐ ω ∂P, good (N ω)) (r : ℕ) :
    slabGainCov ρ v ν P N s r = covariance g (squareInc r) (P.prod ν) := by
  have e₁ : (fun w : Ω × Profile ℝ => gainAt ρ v N s 0 w.swap) =ᵐ[P.prod ν] g := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn] with w h
    exact (hg.eq w.1 w.2 h).symm
  have i₁ : (∫ w, gainAt ρ v N s 0 w ∂ν.prod P) = ∫ w, g w ∂P.prod ν := by
    rw [← integral_prod_swap]; exact integral_congr_ae e₁
  have i₂ : (∫ w : Profile ℝ × Ω, deltaWalk r w.1 ^ 2 ∂ν.prod P) =
      ∫ w, squareInc r w ∂P.prod ν := by
    rw [← integral_prod_swap]; rfl
  unfold slabGainCov covariance
  rw [i₁, i₂, ← integral_prod_swap]
  refine integral_congr_ae ?_
  filter_upwards [e₁] with w h
  rw [h]; rfl

/-- The gain with inputs up to r only, cut below at -L. -/
structure Clips (ρ v : ℝ) (N : Ω → Counts) (s : Time) (r : ℕ) (L : ℝ)
    (c : Ω × Profile ℝ → ℝ) : Prop where
  meas : Measurable c
  eq : ∀ ω X, good (N ω) →
    c (ω, X) = max (boxed ρ .start 0 r (N ω) full s X - s * v - X 0) (-L)

omit [IsProbabilityMeasure P] in
lemma exists_clips (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (v : ℝ) (s : Time) (r : ℕ)
    (L : ℝ) : ∃ c, Clips ρ v N s r L c := by
  obtain ⟨⟨R, hR, he⟩, -⟩ := (slabPaths.2.2.2.2.1 ρ hρ s 0).2 .start r (Nat.cast_nonneg r)
  refine ⟨fun w => max (R ((N w.1, full), w.2) - s * v - w.2 0) (-L), ?_, fun ω X hn => ?_⟩
  · exact (((hR.comp (((hN.1.comp measurable_fst).prodMk measurable_const).prodMk
      measurable_snd)).sub_const _).sub measurable_snd.eval).max measurable_const
  · change max (R ((N ω, full), X) - s * v - X 0) (-L) = _
    rw [he _ _ _ hn]

lemma boxed_compare (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (r : ℕ)
    (h : ∀ x : ℤ, |x| ≤ (r : ℤ) → U x ≤ V x + z) :
    boxed ρ .start 0 r n full s U ≤ boxed ρ .start 0 r n full s V + z := by
  have hm (X : Profile ℝ) := ((slabPaths.2.1 ρ hρ n hn full X s 0 r (Nat.cast_nonneg r)).1 .start).1
  obtain ⟨cs, x, a, hp, hin, he⟩ := (hm U).1
  have hv := (hm V).2 ⟨cs, x, a, hp, hin, rfl⟩
  have hx : |x| ≤ (r : ℤ) := by
    change |(x : ℝ) - ((0 : ℤ) : ℝ)| ≤ (r : ℝ) at hin
    rw [Int.cast_zero, sub_zero] at hin
    exact_mod_cast hin
  rw [he]
  linarith [h x hx]

variable {c : Ω × Profile ℝ → ℝ} {L : ℝ} {r : ℕ}

omit [MeasurableSpace Ω] in
lemma overlap_self {k : ℕ} (hk : r ≤ k) {x : ℤ} (hx : |x| ≤ (r : ℤ)) (p : ℝ) (X : Profile ℝ) :
    shifted k p X x = X x + p * (x : ℝ) := by
  change X x + p * overlap (-k) k x = _
  rw [overlap_symm (hx.trans (by exact_mod_cast hk))]

lemma clip_shift (hρ : ρ ∈ Icc (0 : ℝ) 1) (hc : Clips ρ v N s r L c) {ω : Ω} (hn : good (N ω))
    {k : ℕ} (hk : r ≤ k) (p : ℝ) (X : Profile ℝ) :
    c (ω, shifted k p X) = c (ω, shifted r p X) := by
  have e (x : ℤ) (hx : |x| ≤ (r : ℤ)) : shifted k p X x = shifted r p X x := by
    rw [overlap_self hk hx, overlap_self le_rfl hx]
  have h₁ := boxed_compare (s := s) (z := 0) hρ hn r fun x hx =>
    ((e x hx).trans (add_zero _).symm).le
  have h₂ := boxed_compare (s := s) (z := 0) hρ hn r fun x hx =>
    ((e x hx).symm.trans (add_zero _).symm).le
  rw [hc.eq _ _ hn, hc.eq _ _ hn, e 0 (by simp), le_antisymm (h₁.trans_eq (add_zero _))
    (h₂.trans_eq (add_zero _))]

lemma clip_int (hρ : ρ ∈ Icc (0 : ℝ) 1) (hc : Clips ρ v N s r L c) {ω : Ω} (hn : good (N ω))
    (hf : MemLp (fun X => c (ω, X)) 2 ν) {k : ℕ} (hk : r ≤ k) (p : ℝ) :
    Integrable (fun X => c (ω, shifted k p X)) ν := by
  have hm : Measurable fun X => c (ω, shifted k p X) :=
    hc.meas.comp (measurable_const.prodMk (shifted_meas k p))
  refine ((hf.integrable one_le_two).norm.add (integrable_const (|p| * r + |L|))).mono'
    hm.aestronglyMeasurable (.of_forall fun X => ?_)
  have h0 : shifted k p X 0 = X 0 := by rw [overlap_self hk (by simp)]; simp
  have hb := boxed_compare (s := s) (U := shifted k p X) (V := X) (z := |p| * r) hρ hn r
    fun x hx => by
      rw [overlap_self hk hx]
      have hx' : |(x : ℝ)| ≤ r := by exact_mod_cast hx
      exact add_le_add le_rfl ((le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left hx' (abs_nonneg p))))
  have hpr : 0 ≤ |p| * (r : ℝ) := by positivity
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [hc.eq _ _ hn, hc.eq _ _ hn, h0]
  set a := boxed ρ .start 0 r (N ω) full s (shifted k p X) - s * v - X 0
  set b := boxed ρ .start 0 r (N ω) full s X - s * v - X 0
  have hab : a ≤ b + |p| * r := by simp only [a, b]; linarith only [hb]
  have hL := le_abs_self L
  have hu := le_abs_self (max b (-L))
  have hnn := abs_nonneg (max b (-L))
  rw [abs_le]
  constructor
  · linarith only [le_max_right a (-L), hL, hnn, hpr]
  · refine max_le ?_ ?_
    · linarith only [hab, le_max_left b (-L), hu, abs_nonneg L]
    · linarith only [neg_le_abs L, hnn, hpr]

lemma clip_cancel (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hw : Gaussian.Walk ν d) (hd : 0 < d)
    (hc : Clips ρ v N s r L c) (hr : 0 < r) (hf : MemLp c 2 (P.prod ν)) :
    covariance c (squareInc (2 * r)) (P.prod ν) = covariance c (squareInc r) (P.prod ν) := by
  rw [← integral_row hw hf, ← integral_row hw hf]
  refine integral_congr_ae ?_
  filter_upwards [(depth_and_good hN).2, hf.integrable_sq.prod_right_ae] with ω hn hi
  have hm : Measurable fun X => c (ω, X) := hc.meas.comp measurable_prodMk_left
  have hf' : MemLp (fun X => c (ω, X)) 2 ν :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  have hk : r ≤ 2 * r := by omega
  have he : fixedMean ν (fun X => c (ω, X)) (2 * r) = fixedMean ν (fun X => c (ω, X)) r := by
    funext p
    exact integral_congr_ae (.of_forall fun X => clip_shift hρ hc hn hk p X)
  unfold row
  rw [fixed_test hd hw (by omega : 0 < 2 * r) hm hf' (clip_int hρ hc hn hf' hk),
    fixed_test hd hw hr hm hf' (clip_int hρ hc hn hf' le_rfl), he]

lemma cov_diff (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hw : Gaussian.Walk ν d) (hd : 0 < d)
    (hc : Clips ρ v N s r L c) (hr : 0 < r) (hg : MemLp g 2 (P.prod ν))
    (hf : MemLp (g - c) 2 (P.prod ν)) :
    covariance g (squareInc (2 * r)) (P.prod ν) - covariance g (squareInc r) (P.prod ν) =
      covariance (g - c) (squareInc (2 * r)) (P.prod ν) -
      covariance (g - c) (squareInc r) (P.prod ν) := by
  have hj : MemLp c 2 (P.prod ν) := by simpa only [sub_sub_cancel] using hg.sub hf
  rw [covariance_sub_left hg hj (square_mem P hw _), covariance_sub_left hg hj (square_mem P hw _),
    clip_cancel hN hρ hw hd hc hr hj, sub_sub_sub_cancel_right]

/-- The gain and its restriction differ by a high power of the relative radius. -/
lemma clip_error (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hg : Reads ρ v N s g)
    {B A H M : ℝ} (hB : 1 ≤ B) (hM : 0 < M) (hr : B ^ 2 ≤ r)
    (hc : Clips ρ v N s r (B * (r / B ^ 2)) c)
    (hm : Moment (ν.prod P) (gainAt ρ v N s 0) (2 * M + 2) A B)
    (hx : (ν.prod P).real (exitAt ρ N .start s 0 r) ≤ H * ((r : ℝ) / B ^ 2) ^ (-(2 * M + 2))) :
    Second (P.prod ν) (g - c) (4 * (A + H)) (B * ((r : ℝ) / B ^ 2) ^ (-M)) := by
  have hB' := zero_lt_one.trans_le hB
  have hr₀ : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  let a := (r : ℝ) / B ^ 2
  have ha : 0 < a := zero_lt_one.trans_le ((one_le_div (by positivity)).mpr hr)
  let f := gainAt ρ v N s 0
  let w := fun q : Profile ℝ × Ω => f q - lossAt ρ N .start s 0 r q
  have ew (q : Profile ℝ × Ω) :
      w q = boxed ρ .start 0 r (N q.2) full s q.1 - s * v - q.1 0 := by
    change slabGain ρ v (N q.2) full s 0 q.1 - (run ρ (N q.2) full 0 q.1 s 0 - _) = _
    rw [Gains.gain_eq]; ring
  have mw : AEMeasurable w (ν.prod P) := hm.1.sub (Gains.loss_ae hN hρ .start s 0 hr₀)
  have hs : ∀ᵐ q ∂ν.prod P, w q ≤ f q ∧ (q ∉ exitAt ρ N .start s 0 r → w q = f q) := by
    filter_upwards [Gains.good_ae hN ν] with q hq
    have h := (slabPaths.2.1 ρ hρ _ hq full q.1 s 0 r hr₀).1 .start
    refine ⟨sub_le_self _ (sub_nonneg.mpr h.2.2.1), fun hn => ?_⟩
    change f q - (run ρ (N q.2) full 0 q.1 s 0 - boxed ρ .start 0 r (N q.2) full s q.1) = f q
    rw [h.2.2.2 hn, sub_self, sub_zero]
  obtain ⟨hint, hcost⟩ := clip_integral (by positivity : 0 < 2 * M) (mul_pos hB' ha) hm.1 mw
    hm.2.1 hs
  let F := fun q => (f q - max (w q) (-(B * a))) ^ 2
  have e : (fun q : Ω × Profile ℝ => F q.swap) =ᵐ[P.prod ν] fun q => (g - c) q ^ 2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (depth_and_good hN).2] with q hq
    simp only [F, Pi.sub_apply]
    rw [ew, show q = (q.1, q.2) from rfl, hg.eq _ _ hq, hc.eq _ _ hq]
    rfl
  have hi : Integrable (fun q : Ω × Profile ℝ => F q.swap) (P.prod ν) := hint.swap
  refine ⟨(memLp_two_iff_integrable_sq (hg.meas.sub hc.meas).aestronglyMeasurable).mpr
    (hi.congr e), ?_⟩
  rw [← integral_congr_ae e, integral_prod_swap]
  exact hcost.trans ((add_le_add (mul_le_mul_of_nonneg_left hm.2.2 (by positivity))
    (mul_le_mul_of_nonneg_right hx (by positivity))).trans_eq (clip_scale hB' ha))

end Response
end TetrominoDeposition.Sh
