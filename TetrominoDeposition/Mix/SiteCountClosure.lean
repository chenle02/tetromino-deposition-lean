/-
Le Chen. The position count E:mix-32 from the time near a tie E:mix-5,
the moments of the near winners E:mix-28 and the recursion away from the final age. The
constants come from the constants of these inputs alone. Book, Chapter 19, proof of
L:mix-pair.
-/
module

public import TetrominoDeposition.Mix.PriceClosure
public import TetrominoDeposition.Mix.SiteCountTarget
public import TetrominoDeposition.Cell.PairedContactsClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Ages Graphical Cell IncrementSupply Competition

universe v

/-- Divide 1 + |Y| by its norm of order p + 2. -/
lemma normal_power {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : ∀ k : ℕ, Integrable (fun ω => (1 + |Y ω|)^k) P) (p : ℕ) :
    ∃ Z : Ω → ℝ≥0∞, AEMeasurable Z P ∧ (∫⁻ ω, Z ω ∂P) = 1 ∧
      ∀ (ω : Ω) (k : ℕ), ENNReal.ofReal ((1 + |Y ω|)^p) * k ≤
        ENNReal.ofReal ((∫ ω, (1 + |Y ω|)^(p+2) ∂P) ^ ((p:ℝ)/(p+2))) *
          (Z ω + (k:ℝ≥0∞)^(p+2)) := by
  let W := fun ω => 1 + |Y ω|
  have hx : ∀ ω, 1 ≤ W ω := fun ω => le_add_of_nonneg_right (abs_nonneg _)
  let U := ∫ ω, W ω^(p+2) ∂P
  have hU : 1 ≤ U := by
    have h := integral_mono (integrable_const (1:ℝ)) (hY (p+2)) (fun ω => one_le_pow₀ (hx ω))
    simpa only [integral_const, probReal_univ, one_smul] using h
  have hp : 0 < U := by linarith
  let d := U ^ ((p+2 : ℕ):ℝ)⁻¹
  have hd : 0 < d := Real.rpow_pos_of_pos hp _
  have hdq : d ^ (p+2) = U := Real.rpow_inv_natCast_pow hp.le (by omega)
  have hdp : d ^ p = U ^ ((p:ℝ)/(p+2)) := by
    unfold d
    rw [← Real.rpow_mul_natCast hp.le, mul_comm, ← div_eq_mul_inv]
    push_cast
    rfl
  let V := fun ω => (W ω / d)^(p+2)
  have hv ω : 0 ≤ V ω := pow_nonneg (div_nonneg (zero_le_one.trans (hx ω)) hd.le) _
  have eq : V = fun ω => W ω ^ (p+2) / U := by funext ω; rw [← hdq, ← div_pow]
  have hvi : Integrable V P := eq.symm ▸ (hY (p+2)).div_const U
  refine ⟨fun ω => ENNReal.ofReal (V ω),hvi.aemeasurable.ennreal_ofReal,?_,fun ω k => ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hvi (Eventually.of_forall hv), eq,
      integral_div, show (∫ ω, W ω ^ (p+2) ∂P) = U from rfl, div_self hp.ne', ENNReal.ofReal_one]
  have hxw : 0 ≤ W ω := zero_le_one.trans (hx ω)
  change ENNReal.ofReal (W ω ^ p) * k ≤ ENNReal.ofReal (U ^ ((p:ℝ)/(p+2))) * _
  rw [← hdp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (hv ω) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (PairedEnd.mixed_power p k
    (div_nonneg hxw hd.le)) (pow_nonneg hd.le p))
  rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hd.ne']

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {T : ℝ}

/-- The expected number of near winners at a contact. -/
def countCut (T : ℝ) (m : ℕ) (a : ℤ) (h r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, (touches X T r m a h).indicator (nearCount X T r m a h) ω ∂X.law

lemma countCut_eq (m : ℕ) (a : ℤ) (h r : ℝ) : countCut X T m a h r =
    countAt X.law X.N X.B (X.physical T) m a (h / X.d) (X.physical r) := rfl

lemma physical_le {r : ℝ} (hr : r ≤ T) : X.physical r ≤ X.physical T :=
  Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right hr X.pos.le)

lemma cut_meas (hT : 0 ≤ T) {m : ℕ} (hm : 1 ≤ m) (a : ℤ) (h : ℝ) :
    AEMeasurable (countCut X T m a h) (volume.restrict (Ioc 0 T)) := by
  have hp : (0:ℝ) < X.α := X.pos
  have h1 := count_meas X.clocks (X.physical T) m (by exact_mod_cast hm) a (h / X.d)
  have hq : QuasiMeasurePreserving (fun r : ℝ => r / X.α)
      (volume.restrict (Ioc 0 T)) (volume.restrict (Ioc (0:ℝ) (X.physical T))) := by
    have h2 : QuasiMeasurePreserving (fun r : ℝ => r / X.α) volume volume := by
      have h3 := Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ))
        (inv_ne_zero hp.ne')
      simpa only [smul_eq_mul, inv_mul_eq_div] using h3
    refine h2.restrict fun r hr => ?_
    rw [physical_cast X hT]
    exact ⟨div_pos hr.1 hp,div_le_div_of_nonneg_right hr.2 hp.le⟩
  exact h1.comp_quasiMeasurePreserving hq

lemma touchCount_mono (m p : ℕ) {h h' : ℝ} (hh : h ≤ h') :
    touchCount X T m p h ≤ touchCount X T m p h' := by
  have hd := div_le_div_of_nonneg_right hh (unit_pos X).le
  refine tsum_le_tsum fun a => mul_le_mul_right ?_ _
  refine setLIntegral_mono' measurableSet_Ioc fun r hr => lintegral_mono_ae ?_
  filter_upwards [search_event X.clocks.1] with ω hω
  have e (b : ℝ) : ((b - h'/X.d : ℝ) : WithBot ℝ) ≤ ((b - h/X.d : ℝ) : WithBot ℝ) := by
    exact_mod_cast (by linarith : b - h'/X.d ≤ b - h/X.d)
  by_cases hC : ω ∈ touches X T r m a h
  · have hC' : ω ∈ touches X T r m a h' := ⟨(e _).trans hC.1,(e _).trans hC.2⟩
    rw [indicator_of_mem hC, indicator_of_mem hC']
    exact Nat.cast_le.mpr (ncard_le_ncard (fun i hi => (e _).trans hi)
      (near_finite hω.1 (physical_le X hr.2) (marks (X.B ω)) m a _))
  · rw [indicator_of_notMem hC]
    exact bot_le

/-- One cut: the price window and the two single sources. -/
lemma cut_cost (hT : X.α ≤ T) {m : ℕ} (hm : 1 ≤ m) (p : ℕ) {h r : ℝ} (hh : 0 ≤ h)
    (hr : r ≤ T) :
    ∑' a, priceWeight X p a * countCut X T m a h r ≤
      ENNReal.ofReal ((2*h + X.d) * (1+h)^p) * (ENNReal.ofReal (priceMoment X T m p) *
        ((1 + winnerMoment X T r 0 (p+2) h) + (1 + winnerMoment X T r m (p+2) h))) := by
  have hd := unit_pos X
  have hst := physical_le X hr
  have hy : 1 ≤ (m:ℤ) := by exact_mod_cast hm
  obtain ⟨Z,hZ,hz,hz'⟩ := normal_power (gap_int X hT m) p
  let K := fun (i : ℤ) (ω : S) => (FixedCount.count (X.N ω) (marks (X.B ω))
    (X.physical T) (X.physical r) i (h / X.d) : ℝ≥0∞)
  have hK (i : ℤ) : AEMeasurable (fun ω => (K i ω)^(p+2)) X.law :=
    ((MeasurableEmbedding.natCast (α := ℝ≥0∞)).measurable.comp_aemeasurable
      (FixedCount.count_aemeasurable X.clocks hst i _)).pow_const _
  let g := fun a i => eventInd (Counted i (h / X.d)) X.N X.B (X.physical T) m a (X.physical r)
  have hg : ∀ a i, AEMeasurable (g a i) X.law :=
    fun a i => event_meas (counted_local i _) X.clocks hst m hy a
  have eq : ∀ a, priceWeight X p a * countCut X T m a h r =
      ∫⁻ ω, priceWeight X p a * ∑' i, g a i ω ∂X.law := by
    intro a
    rw [lintegral_const_mul'' _ (AEMeasurable.tsum (hg a)), lintegral_tsum (hg a),
      countCut_eq, count_sum X.clocks hst m hy]
  simp_rw [eq]
  rw [← lintegral_tsum (fun a => (AEMeasurable.tsum (hg a)).const_mul (priceWeight X p a))]
  refine le_trans (b := ∫⁻ ω, ENNReal.ofReal ((2*h + X.d) * (1+h)^p) *
    (ENNReal.ofReal (priceMoment X T m p) *
      ((Z ω + (K 0 ω)^(p+2)) + (Z ω + (K m ω)^(p+2)))) ∂X.law) ?_ ?_
  · refine lintegral_mono_ae ?_
    filter_upwards [search_event X.clocks.1] with ω hω
    refine (mesh_sum hd hh (priceGap X T m ω) p (fun a => ∑' i, g a i ω) (K 0 ω + K m ω)
      (fun a ha => ?_) (fun a => PairedEnd.site_cap hω.1 hst m a _)).trans ?_
    · have h1 := PairedEnd.site_price hω.1 hst hy a _ ha
      rw [le_div_iff₀ hd] at h1
      rw [gap_diff, ← mul_sub, abs_mul, abs_of_pos hd, mul_comm]
      exact h1
    · refine mul_le_mul_right ?_ _
      rw [mul_add, mul_add]
      exact add_le_add (hz' ω _) (hz' ω _)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left' (f := fun ω => Z ω + (K 0 ω)^(p+2)) (hZ.add (hK 0)),
      lintegral_add_left' hZ, lintegral_add_left' hZ, hz]
    exact le_rfl

/-- The part of J*(h) with at most 3h^P of sticky time left at the cut. -/
def endCount (T : ℝ) (m p : ℕ) (h P : ℝ) : ℝ≥0∞ :=
  ∑' a : ℤ, priceWeight X p a * ∫⁻ r in Ioc 0 (min T (3 * h^P)), countCut X T m a h r

lemma count_split (m p : ℕ) {h : ℝ} (hh : 1 ≤ h) (P : ℝ) :
    touchCount X T m p h = endCount X T m p h P + lateCount X T m p h P := by
  unfold endCount lateCount touchCount
  rw [← tsum_add]
  refine tsum_congr fun a => ?_
  rw [← mul_add]
  change _ * ∫⁻ r in Ioc 0 T, countCut X T m a h r =
    _ * (_ + ∫⁻ r in Ioc (3 * h^P) T, countCut X T m a h r)
  rcases le_total (3*h^P) T with ht | ht
  · rw [min_eq_right ht, ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc (by positivity) ht]
  · simp [min_eq_left ht, Ioc_eq_empty_of_le ht]

lemma end_cost (hT : X.α ≤ T) {m : ℕ} (hm : 1 ≤ m) (p : ℕ) {h : ℝ} (hh : 1 ≤ h) (P : ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hw : ∀ r : ℝ, 0 ≤ r → r ≤ T → r ≤ 3*h^P → ∀ i : ℤ,
      winnerMoment X T r i (p+2) h ≤ ENNReal.ofReal L) :
    endCount X T m p h P ≤ ENNReal.ofReal
      ((3*h * (1+h)^p) * (priceMoment X T m p * ((1+L)+(1+L))) * (3*h^P)) := by
  have hT0 : 0 ≤ T := X.pos.le.trans hT
  have hM : 0 ≤ priceMoment X T m p := zero_le_one.trans (one_le_moment X hT m p)
  let I := Ioc 0 (min T (3*h^P))
  have hs : I ⊆ Ioc 0 T := Ioc_subset_Ioc_right (min_le_left _ _)
  have hc (a : ℤ) : AEMeasurable (countCut X T m a h) (volume.restrict I) :=
    (cut_meas X hT0 hm a h).mono_measure (Measure.restrict_mono hs le_rfl)
  let A := ENNReal.ofReal (3*h * (1+h)^p) * (ENNReal.ofReal (priceMoment X T m p) *
    ((1 + ENNReal.ofReal L) + (1 + ENNReal.ofReal L)))
  calc endCount X T m p h P
      = ∫⁻ r in I, ∑' a : ℤ, priceWeight X p a * countCut X T m a h r := by
        rw [lintegral_tsum fun a => (hc a).const_mul _]
        exact tsum_congr fun a => (lintegral_const_mul'' _ (hc a)).symm
    _ ≤ ∫⁻ _r in I, A := by
        refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
        have h1 := (hs hr).2
        have h2 := hr.2.trans (min_le_right _ _)
        refine (cut_cost X hT hm p (by linarith) h1).trans ?_
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (mul_le_mul_right
          (add_le_add (add_le_add le_rfl (hw r hr.1.le h1 h2 0))
            (add_le_add le_rfl (hw r hr.1.le h1 h2 m))) _)
        exact mul_le_mul_of_nonneg_right (by linarith [mesh_le_one X]) (by positivity)
    _ ≤ A * ENNReal.ofReal (3*h^P) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (3*h * (1+h)^p) *
            (priceMoment X T m p * ((1+L)+(1+L)))),
          ENNReal.ofReal_mul (by positivity : 0 ≤ 3*h * (1+h)^p), ENNReal.ofReal_mul hM,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add zero_le_one hL, ENNReal.ofReal_one]

/-- E:mix-32 from E:mix-5, E:mix-28 and the recursion away from the final age. -/
theorem count_of_parts (hp : UniformTouchTime.{v}) (hw : UniformWinnerCount.{v})
    (hl : UniformLateRecursion.{v}) : UniformTouchCount.{v} := by
  obtain ⟨lp,C,hp0,_,price⟩ := hp
  obtain ⟨le',P₁,he0,he1,hP₁,win⟩ := hw
  obtain ⟨η,hη,hη1,late⟩ := hl
  let lam := min η (min lp le') / 2
  have hq : 0 < min η (min lp le') := by positivity
  have h0 : 0 < lam := half_pos hq
  have hmin : lam < min η (min lp le') := half_lt_self hq
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hmin
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  let om := lam / 10
  obtain ⟨P₀,_,recur⟩ := late om (by positivity) (by unfold om; linarith)
  let P := max P₁ P₀
  have hP : 1 ≤ P := hP₁.trans (le_max_left _ _)
  obtain ⟨W,hW⟩ := win P (le_max_left _ _)
  have per_order : ∀ p : ℕ, ∃ K : ℝ,
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), X.α ≤ T → ∀ m : ℕ, 1 ≤ m →
        ∀ h : ℝ, 1 ≤ h → touchCount X T m p h ≤
          ENNReal.ofReal (K * priceMoment X T m p * Real.exp (K * h ^ (1 - lam))) := by
    intro p
    let B' := max (W (p+2)) 1
    have hB' : 1 ≤ B' := le_max_right _ _
    obtain ⟨E,_,hE⟩ := PairedEnd.cost (sub_pos.mpr he1) hP hB' p
    have early : ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), X.α ≤ T →
        ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, 1 ≤ x → endCount X T m p x P ≤
          ENNReal.ofReal (E * priceMoment X T m p * Real.exp (E * x ^ (1 - le'))) := by
      intro S _ X T hT m hm x hx
      refine le_trans ?_ (hE x hx _ (zero_le_one.trans (one_le_moment X hT m p)))
      refine end_cost X hT hm p hx P (by positivity) fun r hr hrT hrP i => ?_
      refine (hW _ (by omega : 1 ≤ p+2) S X T r hT hr hrT i x hx hrP).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hb : W (p+2) ≤ B' := le_max_left _ _
      exact mul_le_mul hb (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (by positivity)))
        (Real.exp_nonneg _) (by linarith)
    obtain ⟨A,B,D,c,H,ha,hb,hd,hc,hh,step⟩ := recur P (le_max_right _ _) p
    obtain ⟨L,hL,cost⟩ := PairedBound.costs (E := E) (C := C p) ha hb
      (show 1-η ≤ 1-lam by linarith) (show 1-lp ≤ 1-lam by linarith)
      (show 1-le' ≤ 1-lam by linarith)
    obtain ⟨K,_,absorb⟩ := PairedBound.absorb (A := A) (D := D) (by positivity)
      (by positivity) hc (show 0 < 1-lam by linarith)
      (show 1-lam < 1-om by unfold om; linarith) hL hh
    refine ⟨K,fun S _ X T hT m hm => ?_⟩
    have hT0 : 0 ≤ T := X.pos.le.trans hT
    have hM : 0 ≤ priceMoment X T m p := zero_le_one.trans (one_le_moment X hT m p)
    refine absorb (touchCount X T m p) _ (max T 1) hM (le_max_right _ _)
      (fun _ _ hxy => touchCount_mono X m p hxy) ?_ ?_
    · intro x hx
      have hx1 := (le_max_right T 1).trans hx
      have hpow : x ≤ x^P := by simpa using Real.rpow_le_rpow_of_exponent_le hx1 hP
      have hcut : T ≤ 3 * x^P := by linarith [(le_max_left T 1).trans hx]
      have hearly := early S X T hT m hm x hx1
      rw [endCount, min_eq_left hcut] at hearly
      exact hearly.trans ((le_add_of_nonneg_right bot_le).trans (cost x hx1 _ hM))
    · intro x hx
      have hx1 := hh.trans hx
      have hbx : 1 ≤ B*x := one_le_mul_of_one_le_of_one_le hb hx1
      rw [count_split X m p hx1 P]
      refine (add_le_add (early S X T hT m hm x hx1) (step S X T hT m hm x hx)).trans ?_
      rw [← add_assoc]
      exact add_le_add ((add_le_add le_rfl
        (mul_le_mul_right (price S X T hT m hm p _ hbx) _)).trans (cost x hx1 _ hM)) le_rfl
  choose K hK using per_order
  exact ⟨lam,K,h0,h₁.trans hη1,fun S _ X T hT m hm p => hK p S X T hT m hm⟩

/-- The same from the two recursions and the moments. -/
theorem count_of_recursions (hr : UniformTouchRecursion.{v}) (hw : UniformWinnerCount.{v})
    (hl : UniformLateRecursion.{v}) : UniformTouchCount.{v} :=
  count_of_parts (time_of_recursion hr) hw hl

end TetrominoDeposition.Mix
