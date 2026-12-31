/-
Le Chen. The gain with endpoint prices (row 4, unit 4G), proved: L:rc-gain from 4C `balance`,
4D2 `exteriorModelBound`, 4F `twoChancesBound`, L:rc-split (`ringSplitting`) and the restart
of the record at the window start. Book, Chapter 17 (L:rc-gain, its proof).
-/
module

public import TetrominoDeposition.Ring.ArcGain.Inputs
public import TetrominoDeposition.Ring.ArcGain.Gain
public import TetrominoDeposition.Ring.Balance.Closure
public import TetrominoDeposition.Ring.ExteriorModel.Closure
public import TetrominoDeposition.Ring.TwoChances.Closure
public import TetrominoDeposition.Ring.ConfinedLaw.Events

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Exterior TwoChances ExteriorModel ArcGain

attribute [local instance] Lift.wordSpace Lift.wordSingleton

namespace ArcGain

universe u

variable {α : unitInterval}

/-- Every event of the word of one record through time r is measurable. -/
lemma word_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Counts} {K : Ω → Cell.Bits} (hm : MarkedClocks α P N K)
    (L : ℕ) [NeZero L] (r : Time) (A : List (Letter L) → Prop) :
    MeasurableSet {ω | A (word L (N ω) (K ω) r)} := by
  have h : Measurable (fun ω => (N ω, K ω)) := hm.1.1.prodMk hm.2.1
  exact ((window_prefix_meas L r).comp h) (to_countable {w | A w}).measurableSet

/-- `top` of the duplicated word of one record is measurable. -/
lemma top_doubled_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Counts} {K : Ω → Cell.Bits} (hm : MarkedClocks α P N K)
    (L : ℕ) [NeZero L] (r : Time) (f g : Surface (2*L)) :
    Measurable (fun ω => top f g (doubled (word L (N ω) (K ω) r))) :=
  measurable_of_Ioi fun s => word_event hm L r (fun w => s < top f g (doubled w))

/-- The conclusion of 4G for one record satisfying the line inputs, at t = 0
of that record. The window start t of the statement is reduced to this case
by the restart (`restart_marked`, `restart_velocity` and the restarted line inputs). -/
theorem gain_at_zero {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (K : Ω → Cell.Bits) (hm : MarkedClocks α P N K)
    (L : ℕ) [NeZero L] (hL : 6 ≤ L) (r : Time) (f g : Surface (2*L)) (Pr : ℝ)
    (hf : ∀ z, f z ∈ Icc (-Pr) 0) (hg : ∀ z, g z ∈ Icc (-Pr) 0)
    (hpart1 :
      let D := fun ω => launches L r (N ω) (K ω)
      let pw := fun (e : Bool) (q : Ω × Ω) =>
        paired (D q.1) r (N q.2) (bitsOf e) (rowsFor (2*L) e (K q.2))
      (∀ᵐ ω ∂P, fixedOutside (arcs L) r (D ω)) ∧
      ∀ (s : ℝ),
        (∀ e : Bool, NullMeasurableSet {q : Ω × Ω | wins none f g s (pw e q)} (P.prod P)) ∧
        (P.prod P).real {q | wins none f g s (pw false q)} =
          P.real {ω | wins none f g s (doubled (word L (N ω) (K ω) r))})
    (Good : Set Ω) (hGm : MeasurableSet Good) (c : ℝ)
    (hgap : ∀ ω' ∈ Good,
      let D := launches L r (N ω') (K ω')
      ∃ a ℓ κ : ℝ, 0 ≤ ℓ ∧ c ≤ κ * ℓ ∧ ∀ s ∈ Icc a (a + ℓ), κ ≤
          P.real {ω | ¬ wins none f g s (paired D r (N ω) (bitsOf false) (rowsFor (2*L) false (K ω)))} -
          P.real {ω | ¬ wins none f g s (paired D r (N ω) (bitsOf true) (rowsFor (2*L) true (K ω)))}) :
    let D := fun ω => launches L r (N ω) (K ω)
    let pw := fun (e : Bool) (q : Ω × Ω) =>
      paired (D q.1) r (N q.2) (bitsOf e) (rowsFor (2*L) e (K q.2))
    (∀ e : Bool, Integrable (fun q => top f g (pw e q)) (P.prod P)) ∧
    ∫ q, top f g (pw false q) ∂(P.prod P) =
      ∫ ω, top f g (doubled (word L (N ω) (K ω) r)) ∂P ∧
    c * P.real Good ≤ (∫ q, top f g (pw true q) ∂(P.prod P)) -
      ∫ q, top f g (pw false q) ∂(P.prod P) := by
  intro D pw
  obtain ⟨hfix, hev⟩ := hpart1
  have hint : ∀ e : Bool, Integrable (fun q => top f g (pw e q)) (P.prod P) :=
    fun e => top_integrable hm r e f g Pr hf hg fun s => (hev s).1 e
  refine ⟨hint, ?_, ?_⟩
  · -- the duplicated mean is that of the duplicated word of one record
    have hid : IdentDistrib (fun q => top f g (pw false q))
        (fun ω => top f g (doubled (word L (N ω) (K ω) r))) (P.prod P) P := by
      refine identDistrib_of_tails (hint false).aemeasurable
        (top_doubled_meas hm L r f g).aemeasurable fun s => ?_
      have e₁ : {q : Ω × Ω | s < top f g (pw false q)} = {q | wins none f g s (pw false q)} :=
        Set.ext fun q => lt_top_iff f g _ s
      have e₂ : {ω | s < top f g (doubled (word L (N ω) (K ω) r))} =
          {ω | wins none f g s (doubled (word L (N ω) (K ω) r))} :=
        Set.ext fun ω => lt_top_iff f g _ s
      rw [e₁, e₂]
      exact (hev s).2
    exact hid.integral_eq
  · -- the gain, integrated over the exterior
    refine integrate_gap (hint false) (hint true) Good hGm c ?_
    filter_upwards [hfix] with ω' hD hiF hiG
    refine ⟨?_, fun hω' => ?_⟩
    · have := section_gap hm hL r (D ω') hD f g Pr hf hg hiF hiG 0 0 0 le_rfl
        (fun s _ => by
          obtain ⟨m₁, m₂, hle⟩ := split_wins hm hL r (D ω') hD f g s
          rw [← compl_ofPred, ← compl_ofPred, probReal_compl_eq_one_sub m₁,
            probReal_compl_eq_one_sub m₂]
          have := ENNReal.toReal_mono (measure_ne_top _ _) hle
          simp only [measureReal_def] at this ⊢
          linarith)
      simpa using this
    · obtain ⟨a, ℓ, κ, hℓ, hc, hs⟩ := hgap ω' hω'
      exact hc.trans (section_gap hm hL r (D ω') hD f g Pr hf hg hiF hiG a ℓ κ hℓ hs)

/-- The distribution function Φ of 4F is monotone. -/
lemma missBelow_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {L : ℕ} (u : Ω → List (Letter (2*L))) (c : ℝ) :
    Monotone (fun s : ℝ => P.real {ω | missBelow (u ω) (c + s)}) :=
  fun _ _ hs => measureReal_mono
    (fun ω (hω : missBelow _ _) x y q V ht hV => (hω x y q V ht hV).trans (by linarith))

/-- The choice of the level and E:rc-two at the selected level, for one good
exterior: an interval of length A on which the duplicated distribution
function of `top` exceeds the split one by pG/4. -/
lemma good_gap_real (Φ F₀ F₁ : ℝ → ℝ) (hΦmono : Monotone Φ) (hΦnn : ∀ s, 0 ≤ Φ s)
    (c pG Δ σ A Pr : ℝ) (J : ℕ) (hpG : 0 < pG) (hPr0 : 0 ≤ Pr) (hσA : A + 2 * Pr ≤ σ) (hσ0 : 0 ≤ σ)
    (hJσ : (J : ℝ) * σ ≤ Δ / 2)
    (hlog : (3 / 4 : ℝ) ^ J * (-Real.log (pG / 2)) < Real.log 4)
    (hlev1 : pG / 2 ≤ Φ (-Δ)) (hlev2 : Φ (-(Δ / 2)) ≤ 1 / 4)
    (hTwo : ∀ s : ℝ, -Δ ≤ s → s ≤ 0 → Φ s - Φ (s + 2 * Pr) ^ 2 ≤ F₀ (c + s) - F₁ (c + s)) :
    ∃ a : ℝ, ∀ s ∈ Icc a (a + A), pG / 4 ≤ F₀ s - F₁ s := by
  obtain ⟨i, hiJ, hdrop⟩ := level_select Φ hΦmono pG Δ σ J hpG hlev1 hlev2 hJσ hlog
  have hi1 : ((i : ℝ) + 1) ≤ J := by exact_mod_cast hiJ
  have hiσ : 0 ≤ (i : ℝ) * σ := by positivity
  have hiJσ : ((i : ℝ) + 1) * σ ≤ Δ / 2 := (mul_le_mul_of_nonneg_right hi1 hσ0).trans hJσ
  have hA : A ≤ σ - 2 * Pr := by linarith
  have hx0 : pG / 2 ≤ Φ (-Δ + i * σ) := hlev1.trans (hΦmono (by linarith))
  have hx1 : Φ (-Δ + i * σ) ≤ 1 / 4 := (hΦmono (by nlinarith)).trans hlev2
  have hdrop' : Φ (-Δ + i * σ + σ) ≤ Φ (-Δ + i * σ) ^ (3 / 4 : ℝ) := by
    have e : -Δ + i * σ + σ = -Δ + (i + 1) * σ := by ring
    rw [e]; exact hdrop
  have hlg := level_gap Φ hΦmono hΦnn pG A Pr (-Δ + i * σ) σ hpG hx0 hx1 hdrop' hσA
  refine ⟨c + (-Δ + i * σ), fun s hs => ?_⟩
  have hs' : s - c ∈ Icc (-Δ + i * σ) (-Δ + i * σ + A) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hlow : -Δ ≤ s - c := by linarith [hs'.1]
  have hΦ2 : Φ (s - c + 2 * Pr) ≤ Φ (-Δ + i * σ + σ) := hΦmono (by linarith [hs'.2])
  have hhigh : s - c ≤ 0 := by linarith [hs'.2]
  have h2 := hTwo (s - c) hlow hhigh
  have e : c + (s - c) = s := by ring
  rw [e] at h2
  have h3 := hlg (s - c) hs'
  linarith

end ArcGain

/-- 4G · ArcGain, proved. -/
theorem arcGainBound.{u} : ArcGainBound.{u} := by
  intro α hα
  obtain ⟨hex, hpart1, hpart2⟩ := exteriorModelBound.{u} α hα
  obtain ⟨-, h4F⟩ := twoChancesBound.{u} α hα
  refine ⟨hex, ?_⟩
  intro B t₀ a b R hB hab hb hR Ap cp hAp hcp δ t₁ p hδ hp Cj pj hCj hpj Kp hKp
  obtain ⟨M, K₀, C₀, S, hM, hK₀, hC₀, hS0, -, hEM⟩ :=
    hpart2 B t₀ a R Ap cp hB hAp hcp δ t₁ p hδ hp Cj pj hCj hpj
  obtain ⟨U, S', hU, hS', h2C⟩ := h4F B t₀ a R Ap cp hB hAp hcp Cj pj hCj hpj
  obtain ⟨d₀, hd₀, hbal⟩ := balance B t₀ a b R hB hab hb hR (max S S') C₀ δ M K₀ C₀ U Kp
    hδ hM (by linarith) (by linarith) (by linarith) hKp
  obtain ⟨L₀, pf, hL₀, hpf, hbalL⟩ := hbal d₀ le_rfl
  refine ⟨pf ^ 2 / 8, d₀, L₀, by positivity, hd₀, hL₀, ?_⟩
  intro Ω _ P _ N K hm v hpen hshort hjoin L _ hLL₀ T hT hBT A h m r
  obtain ⟨hBTA, ht₀h, hHh, hw, hDw, hρ1, -, -, hm1, -, hhr, hrT, hLw, -, -, -, hmargin, -, -,
    hUr, hUrΔ, -, hJσ, hJlog, hpG⟩ := hbalL L hLL₀ T hT hBT
  have hL6 : 6 ≤ L := hL₀.trans hLL₀
  have ht1 : 1 ≤ t₀ := hB.1
  have hh0 : 0 ≤ h := by linarith
  have hA0 : 0 < A := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < L by omega))
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmh : (0 : ℝ) ≤ m * h := by positivity
  have hrc : ((r : Time) : ℝ) = m * h := Real.coe_toNNReal _ hmh
  set hh : Time := Real.toNNReal h with hh_def
  have hhc : (hh : ℝ) = h := Real.coe_toNNReal _ hh0
  have hmr : (m : Time) * hh = r := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_natCast, hhc, hrc]
  refine ⟨by rw [hrc]; exact hrT, ?_⟩
  intro t Nt Kt D pw f g hf hg
  -- the restart reduces the window start t to 0
  have hmt : MarkedClocks α P Nt Kt := restart_marked hm t
  set v' := Cell.velocity P Nt (Cell.marks ∘ Kt) 0 with hv'
  have hvv : v' = v := congrFun (restart_velocity hm t) 0
  have hpen' : Box.fullPenalty P Nt Kt v' B t₀ Ap cp := by rw [hvv]; exact restart_penalty hm hpen t
  have hshort' : Box.lineShortfall P Nt Kt v' B δ t₁ p := by rw [hvv]; exact restart_shortfall hm hshort t
  have hjoin' : Box.fullJoin P Nt Kt v' B 1 Cj pj := by rw [hvv]; exact restart_join hm hjoin t
  -- 4D2 part (1)
  obtain ⟨hflags, hstand, -, hev⟩ := hpart1 Ω P Nt Kt hmt L hL6 r
  -- 4D2 part (2): the good exteriors
  have hSh : S ≤ (hh : ℝ) := by rw [hhc]; exact (le_max_left _ _).trans hHh
  have hCb : C₀ * B (hh : ℝ) ^ 2 ≤ (L : ℝ) := by rw [hhc]; exact hDw
  obtain ⟨Good, hGm, hGp, hG⟩ := hEM Ω P Nt Kt hmt hpen' hshort' hjoin' hh hSh L hL6 hCb m hm1
  rw [hmr, hhc] at hG
  rw [hhc] at hGp
  set w := B h with hw_def
  set pG := Real.exp (-(C₀ * m * L / w ^ 2)) with hpG_def
  have hpGpos : 0 < pG := Real.exp_pos _
  have hρ : (L : ℝ) / w ^ 2 = (A / w) ^ 2 := hLw
  have hpGeq : pG = Real.exp (-(C₀ * m * (A / w) ^ 2)) := by
    rw [hpG_def, ← hρ]; ring_nf
  have hpfG : pf ≤ pG := by rw [hpGeq]; exact hpG
  have hlog : (3 / 4 : ℝ) ^ (⌊δ * m * w / (2 * ((2 * Kp + 1) * A))⌋₊) * (-Real.log (pG / 2)) <
      Real.log 4 := by
    have e : -Real.log (pG / 2) = Real.log 2 + C₀ * m * (A / w) ^ 2 := by
      rw [Real.log_div hpGpos.ne' (by norm_num), hpGeq, Real.log_exp]; ring
    rw [e]; exact hJlog
  set J := ⌊δ * m * w / (2 * ((2 * Kp + 1) * A))⌋₊ with hJ_def
  set σ := (2 * Kp + 1) * A with hσ_def
  set Δ := δ * m * w with hΔ_def
  have hΔ : 0 < Δ := by positivity
  have hσ0 : 0 ≤ σ := by positivity
  have hS'r : S' ≤ ((r : Time) : ℝ) := by
    rw [hrc]; exact (le_max_right _ _).trans (hHh.trans hhr)
  have hUr' : U * B ((r : Time) : ℝ) ^ 2 ≤ ((L / 16 : ℕ) : ℝ) := by rw [hrc]; exact hUr
  have hUrΔ' : U * B ((r : Time) : ℝ) < Δ / 2 := by rw [hrc]; exact hUrΔ
  -- the gain at each good exterior
  have hgap : ∀ ω' ∈ Good,
      let D' := launches L r (Nt ω') (Kt ω')
      ∃ a ℓ κ : ℝ, 0 ≤ ℓ ∧ A * pG / 4 ≤ κ * ℓ ∧ ∀ s ∈ Icc a (a + ℓ), κ ≤
        P.real {ω | ¬ wins none f g s
          (paired D' r (Nt ω) (bitsOf false) (rowsFor (2*L) false (Kt ω)))} -
        P.real {ω | ¬ wins none f g s
          (paired D' r (Nt ω) (bitsOf true) (rowsFor (2*L) true (Kt ω)))} := by
    intro ω' hω'
    obtain ⟨hfixω, hcells, hpos, hbounds, hallb⟩ := hG ω' hω'
    have hPr : 0 ≤ Kp * A := by positivity
    have hE : 0 ≤ M * m * w := by positivity
    have hF : 0 ≤ K₀ * m * w := by positivity
    obtain ⟨hTwo, hlev1, hlev2⟩ := h2C Ω P Nt Kt hmt hpen' hjoin' L hL6 r hS'r
      (launches L r (Nt ω') (Kt ω')) hfixω hcells (hflags ω') hpos w (Kp * A) (M * m * w)
      (K₀ * m * w) Δ (pG / 2) hw hPr hE hF hΔ hmargin hbounds hallb
    have hlev2' := hlev2 hUr' hUrΔ'
    have hσA : A + 2 * (Kp * A) ≤ σ := by rw [hσ_def]; nlinarith
    obtain ⟨a₀, ha₀⟩ := good_gap_real
      (fun s : ℝ => P.real {ω | missBelow
        (paired (launches L r (Nt ω') (Kt ω')) r (Nt ω) (bitsOf true) (rowsFor (2*L) true (Kt ω)))
        (v' * r + s)})
      (fun s : ℝ => P.real {ω | ¬ wins none f g s
        (paired (launches L r (Nt ω') (Kt ω')) r (Nt ω) (bitsOf false) (rowsFor (2*L) false (Kt ω)))})
      (fun s : ℝ => P.real {ω | ¬ wins none f g s
        (paired (launches L r (Nt ω') (Kt ω')) r (Nt ω) (bitsOf true) (rowsFor (2*L) true (Kt ω)))})
      (missBelow_mono P _ _) (fun _ => measureReal_nonneg) (v' * r) pG Δ σ A (Kp * A) J hpGpos
      hPr hσA hσ0 hJσ hlog hlev1 hlev2' (fun s h1 h2 => hTwo f g hf hg s h1 h2)
    exact ⟨a₀, A, pG / 4, hA0.le, le_of_eq (by ring), ha₀⟩
  obtain ⟨hint, hmean, hgain⟩ := gain_at_zero P Nt Kt hmt L hL6 r f g (Kp * A) hf hg
    ⟨hstand.mono fun ω h => h.1, fun s => hev none f g s⟩ Good hGm (A * pG / 4) hgap
  refine ⟨hint, hmean, ?_⟩
  have hGp' : pG / 2 ≤ P.real Good := hGp
  have hpf0 : 0 ≤ pf := hpf.le
  have hsq : pf ^ 2 ≤ pG ^ 2 := pow_le_pow_left₀ hpf0 hpfG 2
  calc pf ^ 2 / 8 * A ≤ pG ^ 2 / 8 * A := by gcongr
    _ = A * pG / 4 * (pG / 2) := by ring
    _ ≤ A * pG / 4 * P.real Good := by gcongr
    _ ≤ _ := hgain

end TetrominoDeposition.Ring
