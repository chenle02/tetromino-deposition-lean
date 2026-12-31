/- U7 candidate CM2a, joint convergence at moving cuts. The closed-set argument uses the grid and
compact-maximum tools of StationaryB. We sample the independent input directly from the
Brownian path. -/
module

public import TetrominoDeposition.Goe.CandidateMeanJointTarget
import TetrominoDeposition.Goe.ConstantsLaw
import TetrominoDeposition.Goe.Line.Growth
import TetrominoDeposition.Goe.StationaryBFinite
import TetrominoDeposition.Endgame.LocalGain

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2400000

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe.FlatTransfer

open Graphical StationaryB

theorem jointGainConvergence : JointGainConvergence := by
  intro α _ D _ T _ μ _ X hm ν _ hw sc lb n hp hn Ω _ P _ K hK hl _
    S _ Q _ B hB m r h L hh hL ht hr hb
  let a (j : ℕ) := n j ^ (1/3 : ℝ)
  have ha (j : ℕ) : 0 < a j := Real.rpow_pos_of_pos (hp j) _
  have ha2 (j : ℕ) : a j ^ 2 = n j ^ (2/3 : ℝ) := by
    unfold a
    rw [← Real.rpow_mul_natCast (hp j).le]
    norm_num
  have ha3 (j : ℕ) : a j ^ 3 = n j := by
    unfold a
    rw [← Real.rpow_mul_natCast (hp j).le]
    norm_num
  -- The same Brownian path gives the profile and the two endpoints.
  let Y (j : ℕ) (s : S) : Profile ℝ := fun i => a j * B s (site (n j) i)
  have ypin (j : ℕ) (s : S) : Y j s 0 = 0 := by simp [Y, site, hB.pinned]
  have my (j : ℕ) : Measurable (Y j) :=
    measurable_pi_iff.mpr fun i => measurable_const.mul ((measurable_pi_apply _).comp hB.measurable)
  have ylaw (j : ℕ) : HasLaw (Y j) ν Q := by
    let t := site (n j)
    have mono : Monotone t := by
      intro i l hil
      exact div_le_div_of_nonneg_right (by exact_mod_cast hil) (ha2 j ▸ sq_nonneg (a j))
    let Δ (i : ℤ) (s : S) := Y j s (i+1) - Y j s i
    have inc (i : ℤ) : HasLaw (Δ i) (gaussianReal 0 D) Q := by
      have hi := mono (show i ≤ i+1 by omega)
      have e : (NNReal.mk (a j ^ 2) (sq_nonneg _)) * (D * (t (i+1) - t i).toNNReal) = D := by
        apply NNReal.eq
        rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.mpr hi)]
        change a j ^ 2 * ((D : ℝ) * (t (i+1) - t i)) = _
        unfold t site
        rw [← ha2 j]
        push_cast
        have := ha j
        field_simp
        ring
      have hg := gaussianReal_const_mul (hB.gaussian _ _ hi) (a j)
      rw [mul_zero, e] at hg
      exact hg.congr (.of_forall fun s => (mul_sub (a j) _ _).symm)
    have ind : iIndepFun Δ Q := by
      refine iIndepFun_iff_finset.mpr fun J => ?_
      obtain ⟨l, hl'⟩ := J.finite_toSet.bddBelow
      let f (i : J) := (i.val - l).toNat
      have hf (i : J) : (f i : ℤ) + l = i.val := by
        have : l ≤ i.val := hl' i.property
        unfold f
        omega
      have inj : Function.Injective f := fun i k e =>
        Subtype.ext (by rw [← hf i, ← hf k, e])
      let times (i : ℕ) := t (i + l)
      have mt : Monotone times := fun i k hik => mono (by omega)
      have hi := ((hB.independent.nat mt).precomp inj).comp (fun _ x => a j * x)
        (fun _ => measurable_const_mul _)
      convert hi using 2 with i
      funext s
      change Y j s (i.val+1) - Y j s i.val =
        a j * (B s (times (f i + 1)) - B s (times (f i)))
      have e : ((f i + 1 : ℕ) : ℤ) + l = i.val + 1 := by have := hf i; omega
      unfold times
      rw [e, hf, mul_sub]
    have hs : HasLaw (Gaussian.stepRecord ∘ Y j)
        (Measure.infinitePi fun _ : ℤ => gaussianReal 0 D) Q :=
      (iIndepFun_iff_hasLaw_Pi_infinitePi inc
        (Gaussian.stepRecord_meas.comp (my j)).aemeasurable).mp ind
    have hn' : HasLaw Gaussian.stepRecord (Measure.infinitePi fun _ : ℤ => gaussianReal 0 D) ν :=
      (iIndepFun_iff_hasLaw_Pi_infinitePi hw.2.2 Gaussian.stepRecord_meas.aemeasurable).mp hw.2.1
    refine ⟨(my j).aemeasurable, ?_⟩
    have e := congrArg (Measure.map Gaussian.pinSteps) (hs.map_eq.trans hn'.map_eq.symm)
    rw [Measure.map_map Gaussian.pinSteps_meas (Gaussian.stepRecord_meas.comp (my j)),
      Measure.map_map Gaussian.pinSteps_meas Gaussian.stepRecord_meas] at e
    refine (Measure.map_congr (Eventually.of_forall fun s => ?_)).trans
      (e.trans ((Measure.map_congr (hw.1.mono fun y hy => ?_)).trans Measure.map_id))
    · funext i
      simp [pinSteps_stepRecord, ypin]
    · funext i
      simp [pinSteps_stepRecord, hy]
  let τ (j : ℕ) := (m j : ℝ) / n j
  have age (j : ℕ) : n j * τ j = m j := mul_div_cancel₀ _ (hp j).ne'
  have age' (j : ℕ) : (n j * τ j).toNNReal = (m j : Time) := by rw [age]; simp
  let Z (j : ℕ) (w : T × Profile ℝ) :=
    (X.gain (m j) 0 w / a j, Endgame.deltaWalk (r j) w.2 / a j)
  let Z' (w : Ω × S) := (forward (step h (K w.1)) (B w.2) 0, B w.2 L - B w.2 (-L))
  have mz (j : ℕ) : Measurable (Z j) := by
    apply Measurable.prodMk ((Endgame.gain_meas (D := X) hm (m j) 0).div_const _)
    unfold Endgame.deltaWalk
    fun_prop
  have sl := sliceLimit hl hh
  have mz' : Measurable Z' := by
    let I := range fun q : ℚ => (q : ℝ)
    have hd : Dense I := Rat.denseRange_cast
    let : Countable I := (countable_range _).to_subtype
    have mb (x : ℝ) : Measurable fun q : Ω × S => B q.2 x :=
      ((measurable_pi_apply x).comp hB.measurable).comp measurable_snd
    refine Measurable.prodMk ?_ ((mb L).sub (mb (-L)))
    have eq (p : Ω × S) : (⨆ x : I, B p.2 x + K p.1 0 x h 0) =
        forward (step h (K p.1)) (B p.2) 0 :=
      hd.ciSup' ((hB.continuous p.2).add ((slice_cont sl p.1).comp
        (continuous_id.prodMk (continuous_const (y := (0:ℝ))))))
    simp_rw [← eq]
    have mk : Measurable (fun p : Ω × S => K p.1) := hK.measurable.comp measurable_fst
    exact Measurable.iSup fun x => (mb x).add mk.eval.eval.eval.eval
  let W := (μ.prod μ).prod Q
  let f (j : ℕ) : (T × T) × S → T × Profile ℝ := Prod.map Prod.snd (Y j)
  have hf (j : ℕ) : HasLaw (f j) (μ.prod ν) W := by
    refine ⟨(measurable_snd.prodMap (my j)).aemeasurable, ?_⟩
    unfold f W
    rw [← Measure.map_prod_map _ _ measurable_snd (my j), (ylaw j).map_eq]
    simp
  refine weak (Y := Z) (Z := Z') (fun j => (mz j).aemeasurable) mz'.aemeasurable ?_
  intro δ hd C hc
  have prob (j : ℕ) : (μ.prod ν) (Z j ⁻¹' C) = W ((Z j ∘ f j) ⁻¹' C) := by
    rw [← (hf j).map_eq, Measure.map_apply_of_aemeasurable (hf j).aemeasurable
      (mz j hc.measurableSet)]
    rfl
  simp_rw [prob]
  -- First capture the maximizing start with probability at least 1-δ/2.
  obtain ⟨A, hA, hb⟩ := hb
  obtain ⟨F, hF, hstart⟩ := lb.2.1 1 one_pos
  let z := max 1 (F / (δ / 2))
  have hz : 1 ≤ z := le_max_left _ _
  have hz0 : 0 < z := one_pos.trans_le hz
  have hz' : F * z ^ (-(1 : ℝ)) ≤ δ / 2 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hz0, mul_comm]
    exact (div_le_iff₀ (half_pos hd)).mp (le_max_right _ _)
  let M := A * (h+1) + 1
  have mt : Tendsto m atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    exact (ht.pos_mul_atTop hh hn).congr fun j => div_mul_cancel₀ _ (hp j).ne'
  have hwidth : ∀ᶠ j in atTop, X.width (m j) ≤ M ^ 2 * n j ^ (2/3 : ℝ) := by
    filter_upwards [mt.eventually sc.choose_spec.2, hb,
      ht.eventually (gt_mem_nhds (show h < h+1 by linarith))] with j hj hb' hcut
    have hbj : 0 < X.B (m j) := lt_of_lt_of_le one_pos hj.1
    have hscale : X.B (m j) / a j ≤ M := by
      have h3 : (X.B (m j) / a j) ^ 3 ≤ A * (h+1) := by
        rw [div_pow, ha3, div_le_iff₀ (hp j), mul_assoc]
        exact hb'.trans (mul_le_mul_of_nonneg_left ((div_lt_iff₀ (hp j)).mp hcut).le hA.le)
      by_contra! ho
      have h1 : 1 ≤ X.B (m j) / a j := by unfold M at ho; nlinarith
      have hle := pow_le_pow_right₀ h1 (show 1 ≤ 3 by decide)
      rw [pow_one] at hle
      unfold M at ho
      linarith
    rw [← ha2, ← mul_pow]
    exact pow_le_pow_left₀ hbj.le ((div_le_iff₀ (ha j)).mp hscale) _
  let radius (l : ℕ) := max (max 1 (z * M ^ 2)) (l : ℝ)
  have hradius : Tendsto radius atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_natCast_atTop_atTop
  refine exhaust (fun l q => Captured (step h (K q.1)) (B q.2) (radius l) 0) ?_ ?_
  · filter_upwards [max_ae Line.lineGrowth hh sl (sliceStrip hK hh) hB] with q hq
    exact captured_atTop (hq.2 0) hradius
  intro l
  let R := radius l
  have hR : 1 ≤ R := le_max_of_le_left (le_max_left _ _)
  have hRz : z * M ^ 2 ≤ R := le_max_of_le_left (le_max_right _ _)
  -- Restrict the full compact field at the moving time, inside a fixed
  -- positive-time slab. Clamping only affects finitely many indices.
  let J := Icc (h/2) (h+1)
  let M' := max R (h+1)
  let η := min 1 (h/2)
  let Box := spaceTimeBox M' η
  have hm' : 1 ≤ M' := hR.trans (le_max_left _ _)
  have he' : 0 < η := lt_min one_pos (half_pos hh)
  have he1 : η ≤ 1 := min_le_left _ _
  have closed : IsClosed Box := by
    unfold Box spaceTimeBox
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const (by fun_prop))
  let : LocallyCompactSpace Box := closed.locallyCompactSpace
  have hj : h ∈ J := ⟨by linarith, by linarith⟩
  let clamp := projIcc (h/2) (h+1) (le_trans hj.1 hj.2)
  have eqclamp : clamp h = (⟨h, hj⟩ : J) := projIcc_of_mem _ hj
  let e (u : J) : C(Square R, Box) :=
    ⟨fun p => ⟨![0, (p.1 : ℝ), u.val, (p.2 : ℝ)], by
      constructor
      · intro i
        fin_cases i
        · simpa using (show 0 ≤ M' by linarith)
        · exact (abs_le.mpr p.1.2).trans (le_max_left _ _)
        · have hu : 0 ≤ u.val := (half_pos hh).le.trans u.2.1
          exact (abs_of_nonneg hu).le.trans (u.2.2.trans (le_max_right _ _))
        · exact (abs_le.mpr p.2.2).trans (le_max_left _ _)
      · change η ≤ u.val - 0
        rw [sub_zero]
        exact (min_le_right _ _).trans u.2.1⟩, by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop⟩
  let slice (p : C(Box, ℝ) × J) := p.1.comp (e p.2)
  have cs : Continuous slice := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    refine continuous_eval.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) ?_)
    change Continuous (fun p : (C(Box, ℝ) × J) × Square R => e p.1.2 p.2)
    unfold e
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  obtain ⟨I, I', hI, hI', law⟩ := hl.boxes M' η hm' he' he1
  have pathM : Measurable (path hB) :=
    ContinuousMap.measurable_iff_eval.mpr fun x => (measurable_pi_apply x).comp hB.measurable
  let G (k j : ℕ) (w : (T × T) × S) :=
    τ j ∈ J ∧ good (X.N w.1.2) ∧
    f j w ∉ X.exits .start (m j) 0 (z * X.width (m j)) ∧
    ¬ FarFromField (wholeAxis X.N X.A w.1) X.v (n j) M' η (tol k)
  have gm : ∀ k l : ℕ, k ≤ l → ∀ j w, G l j w → G k j w := by
    rintro k k' hk j w ⟨ht', hg, he, hx⟩
    refine ⟨ht', hg, he, ?_⟩
    rintro ⟨u, v, x, y, ha, hn⟩
    exact hx ⟨u, v, x, y, ha, hn.imp_right ((tol_anti hk).trans_lt ·)⟩
  -- Put the scale condition into the good events to make the
  -- sequential test valid even at the first finitely many indices.
  let G' (k j : ℕ) (w : (T × T) × S) :=
    X.width (m j) ≤ M ^ 2 * n j ^ (2/3 : ℝ) ∧ G k j w
  have gb (k : ℕ) : ∀ᶠ j in atTop, Often W δ (G' k j) := by
    have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (hl.close M' η hm' he' he1 _ (tol_pos k))
    rw [ENNReal.toReal_zero] at ht'
    filter_upwards [hwidth, mt.eventually hstart, ht'.eventually_le_const (half_pos hd),
      ht.eventually (Icc_mem_nhds (half_lt_self hh) (by linarith : h < h+1))]
      with j hwidth' hstart' hclose hτ
    have hg := Often.of_ae (Endgame.good_pair (D := X) hm ν)
    have hs : Often (μ.prod ν) (δ/2) (fun p =>
        p ∉ X.exits .start (m j) 0 (z * X.width (m j))) := by
      simpa only [Often, not_not, ofPred_mem_eq] using
        (hstart' (m j) (by simp [two_mul]) 0 z hz).trans hz'
    have ho : Often (μ.prod μ) (δ/2) (fun w =>
        ¬FarFromField (wholeAxis X.N X.A w) X.v (n j) M' η (tol k)) := by
      simp only [Often, not_not]
      exact hclose
    have hfst : HasLaw Prod.fst (μ.prod μ) W := ⟨measurable_fst.aemeasurable, by simp [W]⟩
    refine ((((hg.and hs).pull (hf j)).and (ho.pull hfst)).mono ?_).enlarge (by linarith)
    exact fun w h => ⟨hwidth', hτ, h.1.1, h.1.2, h.2⟩
  refine closed_upper (joint law (tendstoInDistribution_const pathM.aemeasurable))
    (fun j => Z j ∘ f j) Z' G' (fun k l hkl j w hw => ⟨hw.1, gm k l hkl j w hw.2⟩)
    (δ := δ) gb (fun q => Captured (step h (K q.1)) (B q.2) R 0) ?_ hc
  refine Eventually.of_forall fun q hq ι w hι hg hconv => ?_
  have pathlim : Tendsto (fun k => path hB (w k).2) atTop (𝓝 (path hB q.2)) := (continuous_snd.tendsto _).comp hconv
  have clampLim : Tendsto (fun k => clamp (τ (ι k))) atTop (𝓝 (⟨h,hj⟩ : J)) := by
    rw [← eqclamp]
    exact (continuous_projIcc.tendsto _).comp (ht.comp hι)
  let I₀ (k : ℕ) := slice (I (ι k) (w k).1, clamp (τ (ι k)))
  let I₁ := slice (I' q.1, ⟨h,hj⟩)
  have Ilim : Tendsto I₀ atTop (𝓝 I₁) :=
    (cs.tendsto _).comp (((continuous_fst.tendsto _).comp hconv).prodMk_nhds clampLim)
  have eval (x y : Segment R) : I₁ (x,y) = K q.1 0 x h y :=
    hI' q.1 (e ⟨h,hj⟩ (x,y))
  refine Tendsto.prodMk_nhds (mx := fun k => (Z (ι k) (f (ι k) (w k))).1)
    (my := fun k => (Z (ι k) (f (ι k) (w k))).2) (x := (Z' q).1) (y := (Z' q).2) ?_ ?_
  · -- The compact grid test needs only the values at the mesh sites.
    refine test_limit (n := n ∘ ι) (I := I₀) (X := fun k => path hB (w k).2)
      (v := fun k => (Z (ι k) (f (ι k) (w k))).1)
      (fun k => hp _) (hn.comp hι) hq.1 (Ilim.prodMk_nhds pathlim) ?_ ?_ ?_
    · intro k
      let j := ι k
      let p : Sample T := ((w k).1, Y j (w k).2)
      obtain ⟨hwd, hj', hg', hexit, hfar⟩ := hg k
      have htj : 0 < τ j := (half_pos hh).trans_le hj'.1
      have hcl : clamp (τ j) = (⟨τ j,hj'⟩ : J) := projIcc_of_mem _ hj'
      have goodN : good (X.N p.1.2) := hg'
      have app : SliceApproximation (wholeAxis X.N X.A p.1) X.v (n j) (τ j) R (tol k) (I₀ k) := by
        intro i y hi hy
        let point := e ⟨τ j,hj'⟩ (⟨_, hi⟩, ⟨_, hy⟩)
        have hz' : latticePoint (n j) 0 (τ j) i y ∈ Box := point.2
        have hn' := fun hf' => hfar (show FarFromField _ _ _ _ _ _ from
          ⟨0, τ j, i, y, hz', hf'⟩)
        change _ ∧ |rescaledReward _ _ _ _ _ _ _ -
          I j p.1 (e (clamp (τ j)) (⟨_,hi⟩,⟨_,hy⟩))| ≤ _
        rw [hcl, hI]
        exact ⟨Classical.byContradiction fun hbad => hn' (Or.inl hbad),
          not_lt.mp fun hbad => hn' (Or.inr hbad)⟩
      have hzero : site (n j) 0 ∈ Icc (-R) R := by simp [site]; linarith
      have lev : (Z j (f j (w k))).1 = level X.N X.A X.v (n j) (τ j) p 0 := by
        change (Endgame.height _ _ (m j) 0 (Y j (w k).2) - ((m j : Time) : ℝ) * X.v -
          Y j (w k).2 0) / a j = _
        unfold level raw
        rw [ypin, sub_zero, age', sub_zero, mul_assoc, age, mul_comm X.v]
        simp [p, f, a]
      have ongrid (i : ℤ) : (path hB (w k).2) (site (n j) i) = p.2 i / a j := by
        change B _ _ = a j * B _ _ / a j
        rw [mul_div_cancel_left₀ _ (ha j).ne']
      change Test R _ (n j) (index (n j) 0) _ _ (Z j (f j (w k))).1
      rw [show index (n j) 0 = 0 by simp [index], lev]
      refine ⟨hzero, ?_, ?_⟩
      · intro i hi
        obtain ⟨top, err⟩ := app i 0 hi hzero
        have le := (raw_max (A := X.A) (hp j) htj goodN 0).2 ⟨i, _, top.1, rfl⟩
        have le' := div_le_div_of_nonneg_right le (ha j).le
        rw [ongrid, level, sub_div]
        rw [add_div] at le'
        rw [rescaledReward, sub_div] at err
        unfold a at *
        unfold site
        linarith only [le', (abs_le.mp err).1]
      · -- Use an actual maximizing route. The exit event excludes
        -- every tie with a start outside the stated radius.
        obtain ⟨⟨cs,i,z'⟩, hroute, hval⟩ :=
          (Cell.profile_max (b := Cell.marks (X.A p.1.2)) (s := 0) (t := m j)
            (y := 0) goodN p.2).1
        have hstart : Endgame.Within .start 0 (z * X.width (m j)) (cs,i,z') :=
          Classical.byContradiction fun hn' => hexit ⟨(cs,i,z'),hroute,hval,hn'⟩
        have hi : site (n j) i ∈ Icc (-R) R := by
          have hn0 := hp j
          change |(i : ℝ) - ((0:ℤ) : ℝ)| ≤ _ at hstart
          rw [Int.cast_zero, sub_zero] at hstart
          apply abs_le.mp
          have hw0 : 0 < n j ^ (2/3 : ℝ) := Real.rpow_pos_of_pos hn0 _
          rw [site, abs_div, abs_of_pos hw0, div_le_iff₀ hw0]
          calc
            _ ≤ z * X.width (m j) := hstart
            _ ≤ z * (M ^ 2 * n j ^ (2/3:ℝ)) := mul_le_mul_of_nonneg_left hwd hz0.le
            _ = z * M ^ 2 * n j ^ (2/3:ℝ) := (mul_assoc _ _ _).symm
            _ ≤ R * n j ^ (2/3:ℝ) := mul_le_mul_of_nonneg_right hRz hw0.le
        have hcut : (z' : ℝ) ∈ cutRewards (wholeAxis X.N X.A p.1)
            (n j * 0) (n j * τ j) i 0 := by
          have hin : z' ∈ Cell.weightsAt (X.N p.1.2) (Cell.marks (X.A p.1.2))
              0 (m j) i 0 := ⟨cs,hroute⟩
          rw [← Shells.PassageAgreement.endpoint_values goodN.1 _
            (Cell.stored X.N X.A p.1.1) (show (0 : Time) ≤ m j from bot_le)] at hin
          obtain ⟨p', hm', hv'⟩ := hin
          refine ⟨p', ?_, congrArg Int.cast hv'⟩
          simpa [Shells.PassageAgreement.pre, age, wholeAxis, Shells.PassageAgreement.axis,
            Prod.map, Cell.stored] using! hm'
        have heq : raw X.N X.A (n j) (τ j) p 0 = p.2 i + z' := by
          rw [raw, age']
          exact hval.symm
        refine ⟨i, hi, ?_⟩
        obtain ⟨top, err⟩ := app i 0 hi hzero
        have le' := div_le_div_of_nonneg_right (top.2 hcut) (ha j).le
        rw [ongrid, level, heq, sub_div, add_div]
        rw [rescaledReward, sub_div] at err
        unfold a at *
        unfold site
        linarith only [le', (abs_le.mp err).2]
    · intro x
      rw [eval]
      exact hq.2.1.2 ⟨x, rfl⟩
    · obtain ⟨x, hx, hv⟩ := hq.2.2
      refine ⟨⟨x, abs_le.mp hx.le⟩, hx, ?_⟩
      rw [eval]
      exact hv
  · -- The endpoint evaluations move with the same input path.
    have hp' := (continuous_eval.tendsto (path hB q.2, L)).comp
      (pathlim.prodMk_nhds (hr.comp hι))
    have hm' := (continuous_eval.tendsto (path hB q.2, -L)).comp
      (pathlim.prodMk_nhds (hr.comp hι).neg)
    apply (hp'.sub hm').congr
    intro k
    let j := ι k
    change B (w k).2 ((r j : ℝ) / n j ^ (2/3 : ℝ)) -
        B (w k).2 (-((r j : ℝ) / n j ^ (2/3 : ℝ))) =
      (Y j (w k).2 (r j) - Y j (w k).2 (-(r j : ℤ))) / a j
    simp [Y, site, neg_div, ← mul_sub, mul_div_cancel_left₀ _ (ha j).ne']

end TetrominoDeposition.Goe.FlatTransfer
