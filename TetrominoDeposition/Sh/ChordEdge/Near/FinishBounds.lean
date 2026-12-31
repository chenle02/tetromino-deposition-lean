/- Le Chen. P:sh-chord B3. A common upper bound for the two squared
errors, using the loss of the tilted winner and the reach variances. -/
module

public import TetrominoDeposition.Sh.ReachTail

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set

namespace TetrominoDeposition.Sh.ChordEdge.Near

/-- A single envelope in reward units. -/
def envelope (u M r H R L : ℝ) : ℝ :=
  8*M*H + 6*u^2*((R-r)^2 + (L-r)^2)

/-- The tilt rewards displacement. Comparing to a flat winner bounds the
loss H by u times the total reach. The centred reach errors then control
the part of H above twice M. -/
lemma envelope_bounds {u M r F G Q D R L : ℝ} (hu : 0 < u) (hM : 0 ≤ M)
    (hur : u*r = M) (hq : Q ≤ F) (hd : D ≤ R) (hg : Q + u*D = G) (hl : F - u*L ≤ G) :
    (F-Q)^2 ≤ envelope u M r (F + u*R - G) R L ∧
      u^2 * (D-r)^2 ≤ envelope u M r (F + u*R - G) R L := by
  let H := F + u*R - G
  let S := (R-r)^2 + (L-r)^2
  have hs : 0 ≤ S := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hd' : 0 ≤ u*(R-D) := mul_nonneg hu.le (sub_nonneg.mpr hd)
  have he : H = F-Q + u*(R-D) := by dsimp [H]; rw [← hg]; ring
  have h₀ : 0 ≤ H := he.symm ▸ add_nonneg (sub_nonneg.mpr hq) hd'
  have hb : H - 2*M ≤ u*((R-r)+(L-r)) := by
    dsimp [H]
    linarith only [hur,hl]
  have h₂ : H^2 ≤ 4*M*H + 2*u^2*S := by
    rcases le_total H (2*M) with h|h
    · linarith only [mul_le_mul_of_nonneg_right h h₀,mul_nonneg hM h₀,
        mul_nonneg (sq_nonneg u) hs]
    have ha : ((R-r)+(L-r))^2 ≤ 2*S := by dsimp [S]; linarith only [sq_nonneg (R-L)]
    have hw := pow_le_pow_left₀ (sub_nonneg.mpr h) hb 2
    rw [mul_pow] at hw
    linarith only [hw,mul_le_mul_of_nonneg_left ha (sq_nonneg u),sq_nonneg M]
  change (F-Q)^2 ≤ 8*M*H + 6*u^2*S ∧ u^2*(D-r)^2 ≤ 8*M*H + 6*u^2*S
  constructor
  · have h := pow_le_pow_left₀ (sub_nonneg.mpr hq) (show F-Q ≤ H by linarith only [he,hd']) 2
    linarith only [h,h₂,mul_nonneg hM h₀,mul_nonneg (sq_nonneg u) hs]
  · have h := pow_le_pow_left₀ hd' (show u*(R-D) ≤ H by linarith only [he,hq]) 2
    have h' : (D-r)^2 ≤ 2*(R-D)^2 + 2*S := by
      dsimp [S]
      linarith only [sq_nonneg ((R-D)+(R-r)),sq_nonneg (L-r)]
    rw [mul_pow] at h
    linarith only [h,h₂,mul_le_mul_of_nonneg_left h' (sq_nonneg u)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {u M r ε α : ℝ} {H R L X : Ω → ℝ}

/-- The pointwise bound is also an integrability certificate. -/
lemma square_of_envelope (hH : Integrable H P) (he : (∫ ω, H ω ∂P) ≤ (ε*M)^2)
    (hX : AEStronglyMeasurable X P) (hu : 0 < u) (hM : u*r = M)
    (h : ∀ᵐ ω ∂P, u^2*(X ω)^2 ≤ H ω) :
    Integrable (fun ω => (X ω)^2) P ∧ (∫ ω, (X ω)^2 ∂P) ≤ (ε*r)^2 := by
  have hi : Integrable (fun ω => (X ω)^2) P := by
    refine (hH.div_const (u^2)).mono' ((hX.aemeasurable.pow_const (2:ℕ)).aestronglyMeasurable) ?_
    filter_upwards [h] with ω hω
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),le_div_iff₀ (sq_pos_of_pos hu),mul_comm]
    exact hω
  refine ⟨hi,le_of_mul_le_mul_left ?_ (sq_pos_of_pos hu)⟩
  rw [← mul_pow u (ε*r),mul_left_comm u ε r,hM,← integral_const_mul]
  exact (integral_mono_ae (hi.const_mul _) hH h).trans he

variable [IsProbabilityMeasure P]

lemma reach_square (hR : MemLp R 2 P) (hmean : (∫ ω, R ω ∂P) = r)
    (hv : variance R P ≤ 4*r) :
    Integrable (fun ω => (R ω-r)^2) P ∧ (∫ ω, (R ω-r)^2 ∂P) ≤ 4*r := by
  rw [variance_eq_integral hR.aemeasurable,hmean] at hv
  exact ⟨(hR.sub (memLp_const r)).integrable_sq,hv⟩

omit [IsProbabilityMeasure P] in
lemma envelope_mean (hr' : 0 ≤ r) (hM : 0 ≤ M) (hur : u*r = M)
    (hα : α ≤ ε^2/16) (hr : 96 ≤ ε^2*r)
    (hi : Integrable H P) (hm : (∫ ω, H ω ∂P) ≤ α*M)
    (hR : Integrable (fun ω => (R ω-r)^2) P ∧ (∫ ω, (R ω-r)^2 ∂P) ≤ 4*r)
    (hL : Integrable (fun ω => (L ω-r)^2) P ∧ (∫ ω, (L ω-r)^2 ∂P) ≤ 4*r) :
    let J := fun ω => envelope u M r (H ω) (R ω) (L ω)
    Integrable J P ∧ (∫ ω, J ω ∂P) ≤ (ε*M)^2 := by
  have hu : Integrable (fun ω => 6*u^2*((R ω-r)^2 + (L ω-r)^2)) P := (hR.1.add hL.1).const_mul (6*u^2)
  refine ⟨(hi.const_mul _).add hu,?_⟩
  dsimp only [envelope]
  rw [integral_add (hi.const_mul _) hu,integral_const_mul,integral_const_mul,
    integral_add hR.1 hL.1]
  have h₁ := mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_right hα hM))
    (show 0 ≤ 8*M by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hR.2 hL.2) (show 0 ≤ 6*u^2 by positivity)
  have h₃ : 96*u^2*r ≤ ε^2*M^2 := by
    rw [← hur]
    linarith only [mul_le_mul_of_nonneg_right hr (mul_nonneg (sq_nonneg u) hr')]
  linarith only [h₁,h₂,h₃]

end TetrominoDeposition.Sh.ChordEdge.Near
