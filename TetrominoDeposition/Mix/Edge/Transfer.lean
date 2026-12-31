/-
Le Chen. The edge, module 21: from the film model back to a diagram on
its sticky clock. The statements of `Mix.ChordTarget` read sizes as 80th norms of sticky
scores; here they are the integrals of `Triple`, with the factor √α.
-/
module

public import TetrominoDeposition.Mix.ChordTarget
public import TetrominoDeposition.Mix.Edge.High
public import TetrominoDeposition.Cell.Edge.MeanTools
public import TetrominoDeposition.Cell.FilmSpeed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix.Edge

open Ages Graphical Cell Chord Cell.Edge

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma phys_age {r : ℝ} (hr : 0 ≤ r) : (X.α : ℝ) * X.physical r = r := by
  have h : (X.physical r : ℝ) = r / X.α := Real.coe_toNNReal _ (div_nonneg hr X.pos.le)
  rw [h]; exact mul_div_cancel₀ _ X.pos.ne'

/-- The sticky scale is √α times the physical one. -/
lemma scale_age {r : ℝ} (hr : 0 ≤ r) (K : ℝ) :
    K * r ^ (1/16 : ℝ) / √(X.α : ℝ) = Mu X.α K (X.physical r) := by
  rw [Mu, phys_age X hr, Cell.Edge.ae]

/-- Near the edge at slope one gives the lower bound at every slope, in physical units. -/
lemma near_all {ε : ℝ} (h : NearEdge X ε) {u : ℝ} (hu : 0 ≤ u) :
    velocity X.law X.N (marks ∘ X.B) 0 + X.α * u - ε * √(X.α : ℝ) * max 1 (√(X.α : ℝ) * u) ≤
      velocity X.law X.N (marks ∘ X.B) u := by
  obtain ⟨hε, hn⟩ := h
  obtain ⟨hcv, hl, -, -⟩ := sticky_speed X
  have hd : 0 < √(X.α : ℝ) := X.d_pos
  have hq : √(X.α : ℝ) * √(X.α : ℝ) = X.α := Real.mul_self_sqrt X.pos.le
  obtain ⟨w, hw⟩ : ∃ w, w = √(X.α : ℝ) * u := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have key : X.speed 0 + w - ε * max 1 w ≤ X.speed w := by
    rcases le_total w 1 with h1 | h1
    · have h2 := hl 1 w
      rw [abs_of_nonneg (show 0 ≤ 1 - w by linarith)] at h2
      rw [max_eq_left h1]
      linarith [(abs_le.mp h2).2]
    · have hwp : 0 < w := by linarith
      have h2 := hcv.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ w)
        (show 0 ≤ 1 - 1 / w by rw [sub_nonneg, div_le_one hwp]; exact h1)
        (show 0 ≤ 1 / w by positivity) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add] at h2
      rw [one_div_mul_cancel hwp.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hwp.le
      have e : w * ((1 - 1 / w) * X.speed 0 + 1 / w * X.speed w) =
          (w - 1) * X.speed 0 + X.speed w := by field_simp
      rw [e] at h3
      have h4 := mul_le_mul_of_nonneg_left hn hwp.le
      rw [max_eq_right h1]
      nlinarith
  have hs : ∀ z : ℝ, velocity X.law X.N (marks ∘ X.B) (z / √(X.α : ℝ)) =
      √(X.α : ℝ) * (X.speed z + X.drift) := fun z => by
    have e : X.d = √(X.α : ℝ) := rfl
    simp only [Diagram.speed, e]; field_simp; ring
  have h0 := hs 0
  rw [zero_div] at h0
  have h1 := hs w
  rw [show w / √(X.α : ℝ) = u by rw [hw]; field_simp] at h1
  have h2 := mul_le_mul_of_nonneg_left key hd.le
  rw [h0, h1, ← hw]
  have e : (X.α : ℝ) * u = √(X.α : ℝ) * w := by rw [hw, ← mul_assoc, hq]
  rw [e]
  linarith

/-! ### Norms -/

section Film

variable {P : Measure Film} [IsProbabilityMeasure P] {g : S → Film}

omit [IsProbabilityMeasure P] in
/-- A norm of a sticky quantity against the moment of the physical one on the film. -/
lemma norm_iff (hg : MeasurePreserving g X.law P) {F : S → ℝ} {Z : Film → ℝ} {d : ℝ}
    (hF : F =ᵐ[X.law] fun ω => d * Z (g ω)) (hd : 0 < d) (hZ : AEMeasurable Z P) {p : ℕ}
    (hp : p ≠ 0) (hi : Integrable (fun f => |Z f| ^ p) P) :
    MemLp F p X.law ∧ ∀ A : ℝ, 0 ≤ A →
      ((eLpNorm F p X.law).toReal ≤ A ↔ ∫ f, |Z f| ^ p ∂P ≤ (A / d) ^ p) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp
  have hpt : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hdZ : AEStronglyMeasurable (fun f => d * Z f) P := (hZ.const_mul d).aestronglyMeasurable
  have en : ∀ f, ‖d * Z f‖ ^ (p : ℝ≥0∞).toReal = d ^ p * |Z f| ^ p := fun f => by
    rw [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_of_pos hd,
      mul_pow]
  have hM : MemLp (fun f => d * Z f) p P := by
    rw [← integrable_norm_rpow_iff hdZ hp0 hpt]
    simp only [en]
    exact hi.const_mul _
  have hMX : MemLp (fun ω => d * Z (g ω)) p X.law := hM.comp_measurePreserving hg
  refine ⟨hMX.ae_eq hF.symm, fun A hA => ?_⟩
  have e1 : eLpNorm F p X.law = eLpNorm (fun f => d * Z f) p P :=
    (eLpNorm_congr_ae hF).trans (eLpNorm_comp_measurePreserving hdZ hg)
  have hI0 : 0 ≤ ∫ f, |Z f| ^ p ∂P := integral_nonneg fun f => by positivity
  have hpR : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  rw [e1, hM.eLpNorm_eq_integral_rpow_norm hp0 hpt, ENNReal.toReal_ofReal (by positivity)]
  simp only [en]
  rw [integral_const_mul, ENNReal.toReal_natCast,
    Real.rpow_inv_le_iff_of_pos (by positivity) hA hpR, Real.rpow_natCast, div_pow,
    le_div_iff₀ (by positivity), mul_comm]

/-! ### Scores on the film -/

variable (hcP : MarkedClocks X.α P frames flags)
  (htape : ∀ᵐ ω ∂X.law, tape (g ω) = (X.N ω, marks (X.B ω)))

omit [IsProbabilityMeasure P] in
include htape in
lemma flat_film : ∀ᵐ ω ∂X.law, ∀ (t : Time) (y : ℤ),
    Cell.Edge.flat X.N X.B t y ω = Cell.Edge.flat frames flags t y (g ω) := by
  filter_upwards [htape] with ω h t y
  have h1 : frames (g ω) = X.N ω := congrArg Prod.fst h
  have h2 : marks (flags (g ω)) = marks (X.B ω) :=
    congrArg Prod.snd ((tape_eq (g ω)).symm.trans h)
  show lineScore (X.N ω) (marks (X.B ω)) y (initialWindow t) .output 0 =
    lineScore (frames (g ω)) (marks (flags (g ω))) y (initialWindow t) .output 0
  rw [h1, h2]

include hcP in
lemma v0_film : velocity X.law X.N (marks ∘ X.B) = velocity P frames (marks ∘ flags) :=
  velocity_model X.clocks hcP

include hcP htape in
/-- The centred sticky score is √α times the centred physical score on the film. -/
lemma score_film : ∀ᵐ ω ∂X.law, ∀ r : ℝ, 0 ≤ r → ∀ y : ℤ,
    X.score 0 r 0 y ω - r * X.speed 0 = √(X.α : ℝ) *
      (Cell.Edge.flat frames flags (X.physical r) y (g ω) - X.physical r * v0 P) := by
  filter_upwards [flat_film X htape] with ω h r hr y
  have e := dev_eq X (X.physical r) y ω
  rw [phys_age X hr, h, v0_film X hcP] at e
  exact e

include hcP htape in
lemma excess_film {r : ℝ} (hr : 0 ≤ r) :
    excess X r =ᵐ[X.law] fun ω => √(X.α : ℝ) * Xs P X.α (X.physical r) (g ω) := by
  filter_upwards [score_film X hcP htape] with ω h
  have hd : 0 ≤ √(X.α : ℝ) := Real.sqrt_nonneg _
  have hset : sites (age X.α (X.physical r)) = Finset.Icc (-⌊r⌋) ⌊r⌋ := by
    unfold sites
    rw [age_coe, phys_age X hr, Int.natCast_floor_eq_floor hr]
  have hf0 : (0:ℤ) ≤ ⌊r⌋ := Int.floor_nonneg.mpr hr
  have hne : Nonempty (Finset.Icc (-⌊r⌋) ⌊r⌋) := ⟨⟨0, by simp [hf0]⟩⟩
  have hterm : ∀ y : ℤ, max (X.score 0 r 0 y ω - r * X.speed 0) 0 = √(X.α : ℝ) *
      max (Cell.Edge.flat frames flags (X.physical r) y (g ω) - X.physical r * v0 P) 0 :=
    fun y => by rw [h r hr y, mul_max_of_nonneg _ _ hd, mul_zero]
  unfold excess
  simp only [hterm]
  apply le_antisymm
  · refine ciSup_le fun y => mul_le_mul_of_nonneg_left ?_ hd
    exact Finset.le_sup' (fun y => max (Cell.Edge.flat frames flags (X.physical r) y (g ω) -
      X.physical r * v0 P) 0) (by rw [hset]; exact y.2)
  · obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_sup' ⟨0, zero_mem_sites (age X.α (X.physical r))⟩
      (fun y => max (Cell.Edge.flat frames flags (X.physical r) y (g ω) -
        X.physical r * v0 P) 0)
    rw [Xs, he]
    rw [hset] at hy
    exact le_ciSup (f := fun y : Finset.Icc (-⌊r⌋) ⌊r⌋ => √(X.α : ℝ) *
      max (Cell.Edge.flat frames flags (X.physical r) y (g ω) - X.physical r * v0 P) 0)
      (Set.finite_range _).bddAbove ⟨y, hy⟩

include hcP htape in
lemma shortfall_film {r : ℝ} (hr : 0 ≤ r) :
    shortfall X r =ᵐ[X.law] fun ω => √(X.α : ℝ) * Ys P (X.physical r) (g ω) := by
  filter_upwards [score_film X hcP htape] with ω h
  have h0 := h r hr 0
  rw [shortfall, Ys, mul_max_of_nonneg _ _ (Real.sqrt_nonneg _), mul_zero]
  congr 1
  linarith

/-! ### The sizes -/

include hcP htape in
/-- `EdgeSize` is the size clause of `Triple`, and its integrability always holds. -/
lemma size_iff (hg : MeasurePreserving g X.law P) {K r : ℝ} (hK : 1 ≤ K) (hr : 1 ≤ r) :
    ((MemLp (excess X r) 80 X.law ∧
        (eLpNorm (excess X r) 80 X.law).toReal ≤ K * r ^ (1/16 : ℝ)) ∧
      MemLp (shortfall X r) 80 X.law ∧
        (eLpNorm (shortfall X r) 80 X.law).toReal ≤ K * r ^ (1/16 : ℝ)) ↔
    ∫ f, |Xs P X.α (X.physical r) f| ^ pe ∂P ≤ Mu X.α K (X.physical r) ^ pe ∧
      ∫ f, |Ys P (X.physical r) f| ^ pe ∂P ≤ Mu X.α K (X.physical r) ^ pe := by
  have hr0 : 0 ≤ r := by linarith
  have hd : 0 < √(X.α : ℝ) := X.d_pos
  have hflat : ∀ y, AEMeasurable (Cell.Edge.flat frames flags (X.physical r) y) P :=
    fun y => flat_aemeas hcP _ y
  have hXm : AEMeasurable (Xs P X.α (X.physical r)) P :=
    aemeasurable_sup' _ fun y _ => ((hflat y).sub_const _).max aemeasurable_const
  have hYm : AEMeasurable (Ys P (X.physical r)) P :=
    ((hflat 0).const_sub _).max aemeasurable_const
  obtain ⟨C, -, hh⟩ := size_high
  obtain ⟨⟨iX, -⟩, iY, -⟩ := hh X.α P hcP X.pos (X.physical r) (by rw [phys_age X hr0]; exact hr)
  have low : ∀ Z : Film → ℝ, AEMeasurable Z P → (∀ f, 0 ≤ Z f) →
      Integrable (fun f => (√(X.α : ℝ) * Z f) ^ (2 * pe)) P →
      Integrable (fun f => |Z f| ^ pe) P := by
    intro Z hZ h0 hi
    refine (((integrable_const (1:ℝ)).add hi).div_const (√(X.α : ℝ) ^ pe)).mono'
      ((continuous_abs.measurable.comp_aemeasurable hZ).pow_const pe).aestronglyMeasurable
      (ae_of_all _ fun f => ?_)
    rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg (h0 f), le_div_iff₀ (by positivity),
      mul_comm, ← mul_pow]
    exact pow_le_one_add_pow (mul_nonneg hd.le (h0 f)) (by norm_num [pe])
  have hA : 0 ≤ K * r ^ (1/16 : ℝ) := by positivity
  obtain ⟨mX, nX⟩ := norm_iff X hg (excess_film X hcP htape hr0) hd hXm (p := pe)
    (by norm_num [pe]) (low _ hXm (Xs_nonneg P X.α _) iX)
  obtain ⟨mY, nY⟩ := norm_iff X hg (shortfall_film X hcP htape hr0) hd hYm (p := pe)
    (by norm_num [pe]) (low _ hYm (Ys_nonneg P _) iY)
  have nX' := nX _ hA
  have nY' := nY _ hA
  have ep : ((pe : ℕ) : ℝ≥0∞) = 80 := by norm_num [pe]
  rw [scale_age X hr0, ep] at nX' nY'
  rw [ep] at mX mY
  rw [nX', nY']
  exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨mX, h.1⟩, mY, h.2⟩⟩

end Film

end TetrominoDeposition.Mix.Edge
