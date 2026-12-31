/- Le Chen. L:goe-drift. The step readers and L² estimate in Supply.SiteMean and
Supply.TailMoment are used. The assumptions on the evolution here include the two U6
conclusions. -/
module

public import TetrominoDeposition.Goe.CandidateMeanIdentificationTarget
import TetrominoDeposition.Goe.Line.Maximal
import TetrominoDeposition.Goe.Supply.TailMoment

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3600000

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe.FlatTransfer

theorem identifyCurrent : IdentifyCurrent := by
  intro drift tilt Ω _ P _ K D Λ h hD _ hh hK e tail _ lin short
  obtain ⟨j,hj0,hmean⟩ := lin
  intro H p hH S _ Q _ B hB
  let μ := P.prod Q
  let F (t : ℝ) (g : ℝ → ℝ) (w : Ω × S) :=
    forward (stepsOf K t w.1) (fun x => B w.2 x + g x) 0
  let line (q x : ℝ) := q * x
  have full (t q : ℝ) (ht : 0 < t) :
      Integrable (F t (line q)) μ ∧ ∫ w, F t (line q) w ∂μ = t * j q := by
    simpa only [hB.pinned, mul_zero, add_zero, sub_zero] using! hmean t q 0 ht S Q B hB
  refine ⟨(full H p hH).1, (full H p hH).2.trans ?_⟩
  have even : j (-p) = j p := by
    let k := stepsOf K 1
    let k' (ω : Ω) (x y : ℝ) := k ω (-x) (-y)
    let L (s : S) (x : ℝ) := B s (-x) + -p * x
    have flip := Line.line_flip hB
    have hm := (hmean 1 (-p) 0 one_pos S Q _ flip).2
    simp only [neg_zero, hB.pinned, mul_zero, add_zero, sub_zero, one_mul] at hm
    have law : IdentDistrib k' k P P := hK.reflection.comp (u := step 1)
      (measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun y =>
        (measurable_pi_apply y).comp ((measurable_pi_apply (1:ℝ)).comp
          ((measurable_pi_apply x).comp (measurable_pi_apply (0:ℝ)))))
    have mk : Measurable k := Supply.steps_meas e _
    have mk' : Measurable k' := measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun y =>
      (measurable_pi_apply (-y)).comp ((measurable_pi_apply (-x)).comp mk)
    have ml : Measurable L := measurable_pi_iff.mpr fun x =>
      ((measurable_pi_apply (-x)).comp hB.measurable).add_const _
    have cl (s : S) : Continuous (L s) := (flip.continuous s).add (by fun_prop)
    let G : (ℝ → ℝ → ℝ) × (ℝ → ℝ) → ℝ := fun w => ⨆ x : ℚ, w.2 x + w.1 x 0
    have mg : Measurable G := Measurable.iSup fun x =>
      ((measurable_pi_apply (x:ℝ)).comp measurable_snd).add
        ((measurable_pi_apply (0:ℝ)).comp ((measurable_pi_apply (x:ℝ)).comp measurable_fst))
    have maps : μ.map (Prod.map k L) = μ.map (Prod.map k' L) := by
      unfold μ
      rw [← Measure.map_prod_map P Q mk ml, ← Measure.map_prod_map P Q mk' ml, law.map_eq]
    have h1 : j (-p) = ∫ w, G (Prod.map k L w) ∂μ := by
      rw [← hm]
      exact integral_congr_ae (.of_forall fun w =>
        Supply.forward_rat (Supply.steps_cont e one_pos w.1) (cl w.2) 0)
    rw [h1, ← integral_map (mk.prodMap ml).aemeasurable mg.aestronglyMeasurable, maps,
      integral_map (mk'.prodMap ml).aemeasurable mg.aestronglyMeasurable]
    have h2 := (full 1 p one_pos).2
    rw [one_mul] at h2
    rw [← h2]
    refine integral_congr_ae (.of_forall fun w => ?_)
    have ck : Continuous (uncurry (k' w.1)) := (Supply.steps_cont e one_pos w.1).comp
      (by fun_prop : Continuous fun z : ℝ × ℝ => (-z.1, -z.2))
    change (⨆ x : ℚ, L w.2 x + k' w.1 x 0) = _
    rw [← Supply.forward_rat ck (cl w.2) 0]
    unfold F forward
    rw [← (Equiv.neg ℝ).iSup_comp]
    simp [L, k', k, line]
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  let A := ‖p‖₊
  have meas (t : ℝ) (_ : 0 < t) := Supply.steps_meas e t
  have cont (t : ℝ) (ht : 0 < t) := Supply.steps_cont e ht
  obtain ⟨M,hM,mom⟩ := Supply.step_moment meas cont tail A
  obtain ⟨C,n,hC,hbad⟩ := tail A
  obtain ⟨E,δ,hE,hδ,est⟩ := tilt D p (M ^ 2) hD (by positivity)
  have scale (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : (A : ℝ) * t ^ (1/3:ℝ) ≤ A :=
    mul_le_of_le_one_right (by positivity) (Real.rpow_le_one ht.le ht1 (by norm_num))
  have moment (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (g : ℝ → ℝ)
      (hg : LipschitzWith A g) (hg0 : g 0 = 0) :
      Measurable (F t g) ∧ MemLp (F t g) 2 μ ∧
      (∫ w, F t g w ^ 2 ∂μ) ≤ M ^ 2 * t ^ (2/3:ℝ) := by
    have win (k : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : windowOutput k univ f 0 = forward k f 0 := by
      refine congrArg sSup ?_
      ext z
      simp
    have m : Measurable (F t g) := by
      have mH : Measurable fun w : Ω × S => fun x => B w.2 x + g x :=
        measurable_pi_iff.mpr fun x =>
          (((measurable_pi_apply x).comp hB.measurable).comp measurable_snd).add_const _
      simpa only [win] using! Supply.window_meas ((meas t ht).comp measurable_fst)
        (fun w => cont t ht w.1) mH (fun w => (hB.continuous w.2).add hg.continuous)
        (univ_nonempty (α := ℝ)) 0
    have bound : eLpNorm (F t g) 2 μ ≤ ENNReal.ofReal (M * t ^ (1/3:ℝ)) := by
      simpa only [win, hB.pinned, hg0, add_zero, sub_zero] using!
        mom S Q B hB A g hg t 0 ht (scale t ht ht1) univ isClosed_univ (mem_univ _)
    have mem : MemLp (F t g) 2 μ :=
      (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (bound.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨m,mem,?_⟩
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) mem] at bound
    have b := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp bound
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs,
      ← one_div, ← Real.sqrt_eq_rpow] at b
    have b' := (Real.sqrt_le_iff.mp b).2
    rw [mul_pow, ← Real.rpow_mul_natCast ht.le, show (1/3:ℝ) * ((2:ℕ):ℝ) = 2/3 by norm_num] at b'
    exact b'
  let U (t : ℝ) (w : Ω × S) := forward (step t (K w.1)) (B w.2) 0
  let Z (t : ℝ) (w : Ω × S) := B w.2 (Real.sqrt t) - B w.2 (-Real.sqrt t)
  let W (t q : ℝ) (w : Ω × S) :=
    U t w * Real.exp (q / D * Z t w - Real.sqrt t * q ^ 2 / D)
  let clip (t q x : ℝ) := q * (clampTo (-Real.sqrt t) (Real.sqrt t) x -
    clampTo (-Real.sqrt t) (Real.sqrt t) 0)
  have lip (q : ℝ) (hq : ‖q‖₊ = A) : LipschitzWith A (line q) := by
    rw [← hq]
    exact LipschitzWith.of_dist_le_mul fun a b => by
      unfold line
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]; rfl
  have cl (t q : ℝ) (hq : ‖q‖₊ = A) : LipschitzWith A (clip t q) := by
    have hc : LipschitzWith 1 (clampTo (-Real.sqrt t) (Real.sqrt t)) := by
      have cf (a : ℝ) : LipschitzWith 1 (fun _ : ℝ => a) := by intro x y; simp
      simpa using! (cf (-Real.sqrt t)).max ((cf (Real.sqrt t)).min LipschitzWith.id)
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    refine ((lip q hq).dist_le_mul _ _).trans ?_
    rw [dist_sub_right]
    exact mul_le_mul_of_nonneg_left (by simpa using hc.dist_le_mul a b) (by positivity)
  -- Tilt the input on [-√t, √t]. The rational supremum is measurable on
  -- the entire path space and agrees with the forward value on both inputs.
  have changeLaw (t q : ℝ) (ht : 0 < t) (hq : ‖q‖₊ = A) (hw : Integrable (W t q) μ)
      (hf : Integrable (F t (clip t q)) μ) :
      ∫ w, W t q w ∂μ = ∫ w, F t (clip t q) w ∂μ := by
    rw [integral_prod _ hw, integral_prod _ hf]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    let k := stepsOf K t ω
    let G (f : ℝ → ℝ) := ⨆ x : ℚ, f x + k x 0
    have mg : Measurable G := Measurable.iSup fun x => (measurable_pi_apply (x:ℝ)).add_const _
    let d (s : S) := ENNReal.ofReal (driftWeight D q (-Real.sqrt t) (Real.sqrt t) (B s))
    have md : Measurable d := by
      have m (x : ℝ) : Measurable fun s => B s x := (measurable_pi_apply x).comp hB.measurable
      unfold d driftWeight
      exact (((measurable_const.mul ((m _).sub (m _))).sub_const _).exp).ennreal_ofReal
    let L (s : S) (x : ℝ) := B s x + clip t q x
    have ml : Measurable L := measurable_pi_iff.mpr fun x =>
      ((measurable_pi_apply x).comp hB.measurable).add_const _
    have law : (Q.withDensity d).map B = Q.map L :=
      drift S Q D B hD hB q _ _ (neg_le_self (Real.sqrt_nonneg _))
    calc
      _ = ∫ s, G (B s) ∂Q.withDensity d := by
        rw [integral_withDensity_eq_integral_toReal_smul md
          (.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (.of_forall fun s => ?_)
        have r : forward k (B s) 0 = G (B s) :=
          Supply.forward_rat (cont t ht ω) (hB.continuous s) 0
        change W t q (ω,s) = (d s).toReal • G (B s)
        rw [← r, smul_eq_mul, mul_comm]
        unfold d driftWeight
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,
          show (√t - -√t) * q ^ 2 / (2 * (D:ℝ)) = √t * q ^ 2 / D by ring]
        rfl
      _ = ∫ s, G (L s) ∂Q := by
        rw [← integral_map hB.measurable.aemeasurable mg.aestronglyMeasurable, law,
          integral_map ml.aemeasurable mg.aestronglyMeasurable]
      _ = _ := integral_congr_ae (.of_forall fun s =>
        (Supply.forward_rat (cont t ht ω) ((hB.continuous s).add (cl t q hq).continuous) 0).symm)
  let time (k : ℕ) := h / (2:ℝ) ^ k
  have hh0 : 0 < h := one_pos.trans_le hh.1
  have pos (k : ℕ) : 0 < time k := by unfold time; positivity
  have zero : Tendsto time atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop h
  have vanish (a : ℝ) (ha : 0 < a) : Tendsto (fun k => time k ^ a) atTop (𝓝 0) := by
    simpa [Real.zero_rpow ha.ne'] using zero.rpow_const (p := a) (Or.inr ha.le)
  -- Choose u so that the tail is smaller than t³ while the displacement
  -- bound is at most √t. This works for every finite polynomial degree n.
  let b := -1 / (12 * ((n:ℝ) + 1))
  have hb : b < 0 := by unfold b; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have bp : 0 < 1/6 + b * (n:ℝ) := by
    unfold b
    field_simp
    linarith [(show (0:ℝ) ≤ n by positivity)]
  let u (k : ℕ) := time k ^ b
  have hu : Tendsto u atTop atTop := (tendsto_rpow_neg_nhdsGT_zero hb).comp
    (tendsto_nhdsWithin_iff.mpr ⟨zero, Eventually.of_forall pos⟩)
  have expSmall : ∀ᶠ k in atTop, Real.exp (-u k) ≤ time k ^ 3 := by
    have hu' := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-3/b) 1 one_pos).comp hu
    filter_upwards [hu'.eventually (gt_mem_nhds one_pos)] with k hk
    change u k ^ (-3/b) * Real.exp (-1 * u k) < 1 at hk
    have eq : u k ^ (-3/b) = (time k ^ 3)⁻¹ := by
      unfold u
      rw [← Real.rpow_mul (pos k).le, mul_div_cancel₀ _ hb.ne, Real.rpow_neg (pos k).le,
        Real.rpow_ofNat]
    rw [eq, neg_one_mul, inv_mul_lt_iff₀ (pow_pos (pos k) _), mul_one] at hk
    exact hk.le
  have small : ∀ᶠ k in atTop, C * time k ^ (2/3:ℝ) * u k ^ n ≤ Real.sqrt (time k) := by
    have lim : Tendsto (fun k => C * time k ^ (1/6 + b * (n:ℝ))) atTop (𝓝 0) := by
      simpa using (vanish _ bp).const_mul C
    filter_upwards [lim.eventually (gt_mem_nhds one_pos)] with k hk
    have ht := pos k
    have aux := mul_le_mul_of_nonneg_right hk.le (Real.sqrt_nonneg (time k))
    rw [one_mul, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add ht] at aux
    unfold u
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le, mul_assoc, ← Real.rpow_add ht,
      show (2:ℝ)/3 + b * n = 1/6 + b * n + 1/2 by ring]
    exact aux
  let err (t : ℝ) := 2 * M ^ 2 * t ^ (2/3:ℝ) + 2 * C * t
  have compare (t v q : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hv : 1 ≤ v)
      (hv' : Real.exp (-v) ≤ t ^ 3) (hwid : C * t ^ (2/3:ℝ) * v ^ n ≤ √t)
      (hq : ‖q‖₊ = A) (hw : Integrable (W t q) μ) :
      |t * j q - ∫ w, W t q w ∂μ| ≤ t * err t := by
    let f := F t (line q)
    let g := F t (clip t q)
    obtain ⟨mf,pf,sf⟩ := moment t ht ht1 _ (lip q hq) (mul_zero _)
    obtain ⟨mg,pg,sg⟩ := moment t ht ht1 _ (cl t q hq) (by simp [clip])
    have fi : Integrable f μ := pf.integrable (by norm_num)
    have gi : Integrable g μ := pg.integrable (by norm_num)
    rw [changeLaw t q ht hq hw gi, ← (full t q ht).2]
    let Bad := {w | f w ≠ g w}
    have mb : MeasurableSet Bad := (measurableSet_eq_fun mf mg).compl
    let val (w : Ω × S) (l : ℝ → ℝ) (x : ℝ) := B w.2 x + l x + stepsOf K t w.1 x 0
    let hit (l : ℝ → ℝ) (w : Ω × S) :=
      ∃ x : ℝ, |x| ≤ √t ∧ IsMaxOn (val w l) univ x
    have fail (l : ℝ → ℝ) (hl : LipschitzWith A l) :
        μ {w | ¬hit l w} ≤ ENNReal.ofReal (C * t ^ 3) := by
      refine le_trans (measure_mono ?_) ((hbad S Q B hB A l hl t 0 v ht
        (scale t ht ht1) hv).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hv' hC.le)))
      intro w hn yes
      have res := yes 0 ⟨le_rfl,by simp; positivity⟩ univ isClosed_univ (mem_univ _)
      obtain ⟨x,hx,top⟩ := res.1
      have near := (res.2.2 x hx top).trans hwid
      rw [sub_zero] at near
      exact hn ⟨x,near,top⟩
    have same (x : ℝ) (hx : |x| ≤ √t) : clip t q x = line q x := by
      obtain ⟨a,b⟩ := abs_le.mp hx
      simp [clip, line, clampTo, min_eq_right b, max_eq_right a, Real.sqrt_nonneg]
    have attained (w : Ω × S) (l : ℝ → ℝ) (x : ℝ) (hx : IsMaxOn (val w l) univ x) :
        F t l w = val w l x :=
      (show IsGreatest (range (val w l)) (val w l x) from
        ⟨⟨x,rfl⟩, by rintro _ ⟨y,rfl⟩; exact hx (mem_univ y)⟩).csSup_eq
    have cover : Bad ⊆ {w | ¬hit (line q) w} ∪ {w | ¬hit (clip t q) w} := by
      intro w hne
      by_contra hn
      simp only [mem_union, mem_ofPred, not_or, not_not] at hn
      obtain ⟨⟨x,hx,tx⟩,⟨y,hy,ty⟩⟩ := hn
      apply hne
      unfold f g
      rw [attained w _ _ tx, attained w _ _ ty]
      have ax : val w (clip t q) x = val w (line q) x := by simp only [val, same x hx]
      have ay : val w (clip t q) y = val w (line q) y := by simp only [val, same y hy]
      exact le_antisymm (ax.ge.trans (ty (mem_univ x))) (ay.le.trans (tx (mem_univ y)))
    have prob : μ.real Bad ≤ 2 * (C * t ^ 3) := by
      have le := (measure_mono cover).trans ((measure_union_le _ _).trans
        (add_le_add (fail _ (lip q hq)) (fail _ (cl t q hq))))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at le
      rw [two_mul]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top le).trans
        (ENNReal.toReal_ofReal (by positivity)).le
    -- Young's inequality needs the exceptional probability only for the
    -- measurable disagreement of the two outputs.
    let I := Bad.indicator (fun _ => t⁻¹)
    have ii : Integrable I μ := (integrable_const _).indicator mb
    have ii' : ∫ w, I w ∂μ = μ.real Bad * t⁻¹ := by
      unfold I
      rw [integral_indicator mb, setIntegral_const, smul_eq_mul]
    have pt (w : Ω × S) : |f w - g w| ≤ t * (f w ^ 2 + g w ^ 2) + I w := by
      by_cases hw' : w ∈ Bad
      · unfold I
        rw [indicator_of_mem hw']
        apply abs_le.mpr
        constructor
        · apply le_of_mul_le_mul_left _ ht
          rw [mul_neg, mul_add, mul_inv_cancel₀ ht.ne']
          nlinarith [sq_nonneg (t * f w + 1/2), sq_nonneg (t * g w - 1/2)]
        · apply le_of_mul_le_mul_left _ ht
          rw [mul_add, mul_inv_cancel₀ ht.ne']
          nlinarith [sq_nonneg (t * f w - 1/2), sq_nonneg (t * g w + 1/2)]
      · have eq : f w = g w := not_not.mp hw'
        unfold I
        rw [indicator_of_notMem hw', eq, sub_self, abs_zero]
        positivity
    have fi2 : Integrable (fun w => f w ^ 2) μ := (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mp pf
    have gi2 : Integrable (fun w => g w ^ 2) μ := (memLp_two_iff_integrable_sq mg.aestronglyMeasurable).mp pg
    have ti : Integrable (fun w => t * (f w ^ 2 + g w ^ 2)) μ := (fi2.add gi2).const_mul t
    change |(∫ w, f w ∂μ) - ∫ w, g w ∂μ| ≤ _
    rw [← integral_sub fi gi]
    refine (abs_integral_le_integral_abs).trans ((integral_mono (fi.sub gi).abs (ti.add ii) pt).trans ?_)
    simp only [Pi.add_apply]
    rw [integral_add ti ii, integral_const_mul, integral_add fi2 gi2, ii']
    refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add sf sg) ht.le)
      (mul_le_mul_of_nonneg_right prob (inv_nonneg.mpr ht.le))).trans ?_
    unfold err
    apply le_of_eq
    field_simp
    ring
  let c := p ^ 2 / (2 * (D:ℝ) ^ 2)
  let V (t : ℝ) := currentCov P K Q B t (Real.sqrt t)
  have bound : ∀ᶠ k in atTop, |j p - c * (V (time k) / time k)| ≤
      err (time k) + E * time k ^ (1/12:ℝ) := by
    filter_upwards [hu.eventually (eventually_ge_atTop 1), expSmall, small,
      zero.eventually (gt_mem_nhds hδ), zero.eventually (gt_mem_nhds one_pos)]
      with k hv hv' hwid htδ ht1
    let t := time k
    have ht : 0 < t := pos k
    have ul : F t (fun _ => 0) = U t := by ext w; simp [F,U,stepsOf]
    have l0 : LipschitzWith A (fun _ : ℝ => (0:ℝ)) := by intro x y; simp
    have mm := moment t ht ht1.le _ l0 rfl
    rw [ul] at mm
    have mu : ∫ w, U t w ∂μ = 0 := by
      rw [← ul]
      simpa [line, hj0] using (full t 0 ht).2
    have zl : HasLaw (Z t) (gaussianReal 0 (D * (2 * √t).toNNReal)) μ := by
      have z := hB.gaussian _ _ (neg_le_self (Real.sqrt_nonneg t))
      rw [sub_neg_eq_add, ← two_mul] at z
      exact z.comp measurePreserving_snd.hasLaw
    obtain ⟨wp,wn,expansion⟩ := est t ht htδ.le (Ω × S) μ (U t) (Z t) mm.2.1 mu mm.2.2 zl
    have ap := compare t (u k) p ht ht1.le hv hv' hwid rfl wp
    have an := compare t (u k) (-p) ht ht1.le hv hv' hwid (by simp [A]) wn
    rw [even] at an
    change |((∫ w, W t p w ∂μ) + (∫ w, W t (-p) w ∂μ)) / 2 - c * V t| ≤
      E * t ^ (13/12:ℝ) at expansion
    have eq : t ^ (13/12:ℝ) = t * t ^ (1/12:ℝ) := by
      rw [show (13:ℝ)/12 = 1 + 1/12 by norm_num, Real.rpow_add ht, Real.rpow_one]
    rw [eq] at expansion
    apply le_of_mul_le_mul_left _ ht
    have ab (x : ℝ) : t * |x| = |t * x| := by rw [abs_mul,abs_of_pos ht]
    change t * |j p - c * (V t / t)| ≤ t * (err t + E * t ^ (1/12:ℝ))
    rw [ab, mul_sub, show t * (c * (V t / t)) = c * V t by field_simp]
    exact abs_le.mpr (by
      obtain ⟨a,b⟩ := abs_le.mp ap
      obtain ⟨d,f⟩ := abs_le.mp an
      obtain ⟨i,l⟩ := abs_le.mp expansion
      constructor <;> linarith only [a,b,d,f,i,l])
  have lim : Tendsto (fun k => err (time k) + E * time k ^ (1/12:ℝ)) atTop (𝓝 0) := by
    simpa [err] using (((vanish (2/3) (by norm_num)).const_mul (2*M^2)).add
      (zero.const_mul (2*C))).add ((vanish (1/12) (by norm_num)).const_mul E)
  have cv : Tendsto (fun k => V (time k) / time k) atTop (𝓝 ((D:ℝ)^2 * Λ)) :=
    short S Q B hB
  have eq := abs_nonpos_iff.mp
    (le_of_tendsto_of_tendsto ((cv.const_mul c).const_sub (j p)).abs lim bound)
  rw [sub_eq_zero.mp eq]
  unfold c
  field_simp

end TetrominoDeposition.Goe.FlatTransfer
