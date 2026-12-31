/- The continuum maximum on a common event for all output sites. -/
module

public import TetrominoDeposition.Goe.StationaryBSlice
public import TetrominoDeposition.Goe.BrownianLineTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe

namespace StationaryB

variable {T Ω S : Type} [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace S]
  {μ : Measure T} [IsProbabilityMeasure μ] {N : T → ℤ → ℝ≥0 → ℕ}
  {A : T → ℤ × ℕ → Bool} {c : ℝ} {n : ℕ → ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Field} {h : ℝ}
  {Q : Measure S} [IsProbabilityMeasure Q] {B : S → ℝ → ℝ} {D : ℝ≥0}

lemma slice_cont (hl : StationarySliceLimit μ N A c n h P K) (ω : Ω) :
    Continuous (fun p : ℝ × ℝ => step h (K ω) p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let R := max 1 (max |p.1| |p.2| + 1)
  obtain ⟨I, L, hL, -⟩ := hl R (le_max_left _ _)
  have hi : |p.1| < R := lt_of_lt_of_le (by linarith [le_max_left |p.1| |p.2|])
    (le_max_right _ _)
  have hj : |p.2| < R := lt_of_lt_of_le (by linarith [le_max_right |p.1| |p.2|])
    (le_max_right _ _)
  have hc : ContinuousOn (fun q : ℝ × ℝ => step h (K ω) q.1 q.2)
      (Icc (-R) R ×ˢ Icc (-R) R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f : ↥(Icc (-R) R ×ˢ Icc (-R) R) → Square R :=
      fun q => (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩)
    exact ((L ω).continuous.comp (show Continuous f by unfold f; fun_prop)).congr
      fun q => hL ω (f q).1 (f q).2
  exact hc.continuousAt (prod_mem_nhds (Icc_mem_nhds (abs_lt.mp hi).1 (abs_lt.mp hi).2)
    (Icc_mem_nhds (abs_lt.mp hj).1 (abs_lt.mp hj).2))

/-- Simultaneously measurable version of every evaluation, using one null set for
the countably many compact restrictions. -/
lemma slice_meas (hl : StationarySliceLimit μ N A c n h P K) :
    AEMeasurable (fun ω => step h (K ω)) P := by
  have ex (j : ℕ) : ∃ L : Ω → C(Square (j + 1 : ℝ), ℝ),
      (∀ ω x y, L ω (x,y) = step h (K ω) x y) ∧ AEMeasurable L P := by
    obtain ⟨I, L, hL, hconv, -⟩ := hl (j + 1) (by simp)
    exact ⟨L, hL, hconv.aemeasurable_limit⟩
  choose L e m using ex
  have cover (x y : ℝ) : ∃ (j : ℕ) (p : Square (j + 1 : ℝ)), p.1.val = x ∧ p.2.val = y := by
    obtain ⟨j, hj⟩ := exists_nat_gt (max |x| |y|)
    exact ⟨j, (⟨x, abs_le.mp (by linarith [le_max_left |x| |y|])⟩,
      ⟨y, abs_le.mp (by linarith [le_max_right |x| |y|])⟩), rfl, rfl⟩
  choose j p hx hy using cover
  refine ⟨fun ω x y => (m (j x y)).mk (L (j x y)) ω (p x y), ?_, ?_⟩
  · refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun y => ?_
    exact (continuous_eval_const (p x y)).measurable.comp (m _).measurable_mk
  · filter_upwards [ae_all_iff.mpr fun i => (m i).ae_eq_mk] with ω hw
    funext x y
    rw [← hw (j x y)]
    exact (e _ ω (p x y).1 (p x y).2 |>.trans (by rw [hx, hy])).symm

def pinned (k : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (y : ℝ) := forward k b y - forward k b 0

omit [IsProbabilityMeasure Q] in
lemma pinned_meas (hl : StationarySliceLimit μ N A c n h P K) (hb : LineBrownian Q D B) :
    AEMeasurable (fun p : Ω × S => pinned (step h (K p.1)) (B p.2)) (P.prod Q) := by
  let d := range fun q : ℚ => (q : ℝ)
  have hd : Dense d := Rat.denseRange_cast
  let : Countable d := (countable_range _).to_subtype
  let g := fun (a : (ℝ → ℝ → ℝ) × (ℝ → ℝ)) (y : ℝ) => ⨆ x : d, a.2 x + a.1 x y
  have mg (y : ℝ) : Measurable fun a => g a y := by
    unfold g
    exact Measurable.iSup fun x => by fun_prop
  have mf : Measurable fun a y => g a y - g a 0 :=
    measurable_pi_iff.mpr fun y => (mg y).sub (mg 0)
  have e (p : Ω × S) (y : ℝ) :
      g (step h (K p.1), B p.2) y = forward (step h (K p.1)) (B p.2) y :=
    hd.ciSup' ((hb.continuous p.2).add ((slice_cont hl p.1).comp
      (continuous_id.prodMk (continuous_const (y := y)))))
  refine (mf.comp_aemeasurable (((slice_meas hl).comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst).prodMk
      (hb.measurable.comp measurable_snd).aemeasurable)).congr (Eventually.of_forall ?_)
  intro p
  funext y
  exact congrArg₂ (· - ·) (e p y) (e p 0)

omit [IsProbabilityMeasure P] in
private lemma ae_exists_of_exp (C : ℝ) (f : ℝ → Ω → Prop)
    (e : ∀ u, 1 ≤ u → P {ω | ¬ f u ω} ≤ ENNReal.ofReal (C * Real.exp (-u))) :
    ∀ᵐ ω ∂P, ∃ u, 1 ≤ u ∧ f u ω := by
  rw [ae_iff]
  have he : Tendsto (fun u : ℝ => ENNReal.ofReal (C * Real.exp (-u))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto he ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  refine le_trans (measure_mono ?_) (e u hu)
  intro ω hω hf
  exact hω ⟨u, hu, hf⟩

private lemma local_max {k : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hk : Continuous (fun p : ℝ × ℝ => k p.1 p.2)) (hb : Continuous b)
    {a d M c A : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hg : ∀ x, |b x| ≤ M * (1 + |x|))
    (hu : ∀ y ∈ Icc a d, ∀ x, k x y ≤ -(c * (y - x) ^ 2) + A)
    (hl : ∀ y ∈ Icc a d, -A ≤ k y y) {y : ℝ} (hy : y ∈ Ioo a d) :
    ContinuousAt (forward k b) y ∧
      IsGreatest (range fun x => b x + k x y) (forward k b y) := by
  let L := |a| + |d|
  have hL : 0 ≤ L := by unfold L; positivity
  let W := 2 * M * (1 + L) + 2 * |A| + 1
  have hw : 0 < W := by unfold W; positivity
  let R := L + (M + W) / c + 1
  have hr : L ≤ R := by unfold R; linarith [show 0 < (M + W) / c by positivity]
  have bound (z : ℝ) (hz : z ∈ Icc a d) : |z| ≤ L := by
    unfold L
    exact abs_le.mpr ⟨by linarith [hz.1, neg_le_abs a, abs_nonneg d],
      by linarith [hz.2, le_abs_self d, abs_nonneg a]⟩
  have eq (z : ℝ) (hz : z ∈ Icc a d) :
      forward k b z = sSup ((fun x => b x + k x z) '' Icc (-R) R) ∧
      IsGreatest (range fun x => b x + k x z) (forward k b z) := by
    have hzr : z ∈ Icc (-R) R := abs_le.mp ((bound z hz).trans hr)
    have hcont : Continuous fun x => b x + k x z :=
      hb.add (hk.comp (continuous_id.prodMk (continuous_const (y := z))))
    obtain ⟨x, hx, hbest⟩ := isCompact_Icc.exists_isMaxOn ⟨z, hzr⟩ hcont.continuousOn
    have best : IsGreatest (range fun v => b v + k v z) (b x + k x z) := by
      refine ⟨⟨x, rfl⟩, ?_⟩
      rintro _ ⟨v, rfl⟩
      by_cases hv : |v| ≤ R
      · exact hbest (abs_le.mp hv)
      refine le_trans ?_ (hbest hzr)
      have hdist : |v| ≤ L + |z - v| := by
        have := abs_sub_le v z 0
        rw [sub_zero, sub_zero, abs_sub_comm v z] at this
        linarith [bound z hz]
      have hd1 : 1 ≤ |z - v| := by
        unfold R at hv
        linarith [show 0 < (M + W) / c by positivity]
      have hd2 : M + W ≤ |z - v| * c := by
        apply (div_le_iff₀ hc).mp
        unfold R at hv
        linarith
      have hcost := mul_le_mul_of_nonneg_left hd2 (abs_nonneg (z-v))
      rw [← mul_assoc, ← sq, sq_abs] at hcost
      have hcost' : M * |z-v| + W ≤ c * (z-v)^2 := by
        nlinarith [mul_le_mul_of_nonneg_left hd1 hw.le]
      unfold W at hcost'
      dsimp
      nlinarith [hu z hz v, hl z hz, (abs_le.mp (hg v)).2, (abs_le.mp (hg z)).1,
        mul_le_mul_of_nonneg_left hdist hM, mul_le_mul_of_nonneg_left (bound z hz) hM, le_abs_self A]
    have hmax : IsGreatest ((fun v => b v + k v z) '' Icc (-R) R) (b x + k x z) :=
      ⟨⟨x, hx, rfl⟩, fun _ ⟨v, hv, he⟩ => he ▸ hbest hv⟩
    change sSup _ = _ ∧ IsGreatest _ (sSup _)
    rw [best.csSup_eq, hmax.csSup_eq]
    exact ⟨rfl, best⟩
  have hcont := isCompact_Icc.continuous_sSup
    (K := Icc (-R) R) (f := fun z x => b x + k x z)
    (show Continuous (fun p : ℝ × ℝ => b p.2 + k p.2 p.1) from
      (hb.comp continuous_snd).add (hk.comp continuous_swap))
  exact ⟨hcont.continuousAt.congr (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Icc a d, Icc_mem_nhds hy.1 hy.2, fun z hz => (eq z hz).1.symm⟩), (eq y (Ioo_subset_Icc_self hy)).2⟩


theorem max_ae (growth : LineGrowth) (hh : 0 < h)
    (hl : StationarySliceLimit μ N A c n h P K) (hs : StationarySliceStrip P K h)
    (hb : LineBrownian Q D B) :
    ∀ᵐ p ∂P.prod Q, Continuous (forward (step h (K p.1)) (B p.2)) ∧
      ∀ y : ℝ, IsGreatest (range fun x => B p.2 x + K p.1 0 x h y)
        (forward (step h (K p.1)) (B p.2) y) := by
  obtain ⟨b, C, k, hb0, _, hs⟩ := hs
  obtain ⟨V, hv, hV⟩ := growth D
  have hlin : ∀ᵐ s ∂Q, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |B s x| ≤ M * (1 + |x|) := by
    have ha := ae_exists_of_exp (P := Q) V
      (fun u s => ¬ ∃ z : ℝ, V * √u * (√1 + |z - 0| / √1) < |B s z - B s 0|)
      (fun u hu => by simpa only [not_not] using (hV S Q B hb).1 1 0 u one_pos hu)
    filter_upwards [ha] with s hs
    obtain ⟨u, hu, he⟩ := hs
    refine ⟨V * √u, by positivity, fun x => ?_⟩
    simpa [hb.pinned] using not_lt.mp (fun hl => he ⟨x, hl⟩)
  let d := h ^ (2 / 3 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hstrip : ∀ᵐ ω ∂P, ∀ a : ℚ, ∃ u : ℝ, 1 ≤ u ∧
      ∀ y ∈ Icc (a : ℝ) (a + d), ∀ x : ℝ,
        -(C * ((y-x)^2 / h)) - C * h ^ (1 / 3 : ℝ) * u^k ≤ step h (K ω) x y ∧
        step h (K ω) x y ≤ -(b * ((y-x)^2 / h)) + C * h ^ (1 / 3 : ℝ) * u^k :=
    ae_all_iff.mpr fun a => ae_exists_of_exp C _ (hs a)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hstrip,
    Measure.quasiMeasurePreserving_snd.ae hlin] with p he hg
  obtain ⟨M, hm, hg⟩ := hg
  rw [continuous_iff_continuousAt, ← forall_and]
  intro y
  obtain ⟨a, ha, hay⟩ := exists_rat_btwn (show y-d < y by linarith)
  obtain ⟨u, _, hu⟩ := he a
  refine local_max (a := a) (d := a + d) (c := b/h) (A := C * h ^ (1/3:ℝ) * u^k)
    (slice_cont hl p.1) (hb.continuous p.2) (by positivity) hm hg ?_ ?_ ⟨hay, by linarith⟩
  · intro z hz x
    convert (hu z hz x).2 using 1
    ring
  · intro z hz
    simpa using (hu z hz z).1

end StationaryB
end TetrominoDeposition.Goe
