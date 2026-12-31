/-
Le Chen. Proof of L:mix-a55, closing: the numbers, the probability that
one start within A_r² is behind another by more than T^ζ A_r, and `CommonSupply`. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.MeetTarget
public import TetrominoDeposition.Mix.Meet.Lag
public import TetrominoDeposition.Mix.Meet.Ordinary
import TetrominoDeposition.Mix.Meet.Dual
import TetrominoDeposition.Shells.LineData
import TetrominoDeposition.Shells.CuttingPlanarity.Closure
import TetrominoDeposition.Shells.Selected.RallyTogether
import TetrominoDeposition.Shells.Selected.RallySelection
import TetrominoDeposition.Shells.Selected.RallyBand
import TetrominoDeposition.Endgame.Table.Scale
import TetrominoDeposition.Endgame.TtOrderThreeClosure
import TetrominoDeposition.Cell.PowerUsesClosure
import TetrominoDeposition.Cell.Edge.Proof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Meet

open Ages (Diagram)
open Cell (AxisZ)
open Shells
open Shells.Diameter
open Shells.Selected
open Interior (FilmData film_data physical_zero)

universe v

lemma Lag.mono {t W z z' a : ℝ} {Y : AxisZ} (hz : z ≤ z') (h : Lag t W z' a Y) :
    Lag t W z a Y := by
  obtain ⟨p, hp, hs, x, hx, hq⟩ := h
  exact ⟨p, hp, hs, x, hx, fun q h1 h2 => by linarith [hq q h1 h2]⟩

/-- Every list has its extreme winners, almost surely, for all lists and offers at once. -/
lemma film_choices {S : Type v} [MeasurableSpace S] (X : Diagram S) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ w ∂X.law.prod X.law, Rally.Choices t (film X w) := by
  have := X.prob
  have hα' : 0 < X.α := X.pos
  have band := Cell.savingBand Cell.Edge.edgeChord.{v} X.α X.pos
  obtain ⟨fm, -, -⟩ := Endgame.moments_weights X.α X.pos band
  exact Rally.all_choices
    (SelectedInputs.physicalHeights lineInput X.α hα' fm S X.law X.N X.B X.clocks)
    (lineInput.{v}.2.2 X.α hα' S X.law X.N X.B X.clocks) cuttingPlanarity t ht

/-- The scores of all starts are attained, and none is behind another by more than z. -/
lemma scores_near {Y : AxisZ} {t W z : ℝ} (hW : 0 ≤ W) (hfin : FiniteSearch Y)
    (he : Rally.Choices t Y) (hl : ¬ Lag t W z 0 Y) :
    ∃ G : ℤ → ℝ, (∀ x, Greatest (slab 0 t Y) x (G x)) ∧
      ∀ x ∈ siteWindow 0 W, |G x - G 0| ≤ z := by
  have hex (x : ℤ) : ∃ g, Greatest (slab 0 t Y) x g := by
    obtain ⟨p, hp⟩ := he 1 zero_lt_one (fun _ => x) (fun _ => 0) true
    obtain ⟨_, hi⟩ := Rally.contender_start (Rally.chosen_contender hp le_rfl)
    refine IsCompact.exists_isGreatest (Set.Finite.isCompact ?_)
      ⟨_, p, Rally.chosen_slab hp, hi.symm, rfl⟩
    refine ((hfin none (before 0) (after (0+t)) x).image fun p => (p.reward : ℝ)).subset ?_
    rintro _ ⟨q, hq, hx, rfl⟩
    exact ⟨q, ⟨hq, hx⟩, rfl⟩
  choose G hG using hex
  have key (x y : ℤ) (hx : |(x:ℝ)| ≤ W) (hy : |(y:ℝ)| ≤ W) : G x ≤ G y + z := by
    obtain ⟨p, hp, hpx, hpr⟩ := (hG x).1
    by_contra hn
    refine hl ⟨p, hp, by rwa [hpx], y, hy, fun q hq hqy => ?_⟩
    have := (hG y).2 ⟨q, hq, hqy, rfl⟩
    linarith [not_le.1 hn]
  refine ⟨G, hG, fun x hx => ?_⟩
  have hx' : |(x:ℝ)| ≤ W := by simpa [siteWindow] using hx
  have h0 : |((0:ℤ):ℝ)| ≤ W := by simpa using hW
  exact abs_le.2 ⟨by linarith [key 0 x h0 hx'], by linarith [key x 0 hx' h0]⟩

/-- One function gives the scale from both first ages on. -/
lemma one_scale {S : Type*} [MeasurableSpace S] {X : Diagram S} {t₁ t₂ : ℝ}
    (h1 : ∃ A, ScaleFrom X t₁ A) (h2 : ∃ A, ScaleFrom X t₂ A) :
    ∃ A, ScaleFrom X t₁ A ∧ ScaleFrom X t₂ A := by
  obtain ⟨A, hA⟩ := h1
  obtain ⟨B, hB⟩ := h2
  rcases le_total t₁ t₂ with h | h
  · exact ⟨A, hA, fun s hs => hA s (h.trans hs)⟩
  · exact ⟨B, fun s hs => hB s (h.trans hs), hB⟩

/-- **No start is far behind another.** -/
theorem lag_low (hs : UniformScale.{v}) (hratio : UniformPowerRatio.{v}) (hc : UniformCosts.{v})
    (ho : UniformOrdinary.{v}) {κ ζ : ℝ} (hκ : κ ∈ Ioo (0:ℝ) (1/2)) (hζ : 0 < ζ) (hζ' : ζ ≤ 1/4) :
    ∃ C T₀ : ℝ, 1 ≤ C ∧ 1 ≤ T₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (_ : FilmData X) (T Ar : ℝ),
        T₀ ≤ T → IsScale X (T ^ (1-κ)) Ar →
          (X.law.prod X.law).real {ω | Lag (T / X.α) (Ar ^ 2) (T ^ ζ * Ar / X.d) 0 (film X ω)} ≤
            C * T ^ (-1:ℝ) := by
  obtain ⟨_, _, s₀, -, -, hs₀, hs⟩ := hs
  obtain ⟨a, b, R, t₁, ha, hab, hb, hR, ht₁, hratio⟩ := hratio
  obtain ⟨t₂, ht₂, hc⟩ := hc
  obtain ⟨p, r₀, hp, hr₀, hc⟩ := hc (1/8) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hc⟩ := hc (max r₀ (max t₁ s₀)) (le_max_left _ _)
  obtain ⟨t₀, B, k, n, g, ht₀, hB, ho⟩ := ho
  have ho := ho 1 le_rfl
  obtain ⟨C₁, hC₁, ho⟩ : ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
      (∃ A, ScaleFrom X t₀ A) ∧ ∀ A : ℝ → ℝ, ScaleFrom X t₀ A →
        ∀ e T u z : ℝ, 0 ≤ e → t₀ ≤ T → 1 ≤ u →
          X.law.real (ordinaryHold X A t₀ 1 C k n e T u z)ᶜ ≤ C * Real.exp (-u) :=
    ⟨_, one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by norm_num)), ho⟩
  set rs := max r₀ (max t₁ s₀) with hrs
  have hrs1 : t₁ ≤ rs := (le_max_left _ _).trans (le_max_right _ _)
  have hrs2 : s₀ ≤ rs := (le_max_right _ _).trans (le_max_right _ _)
  have hrs3 : t₂ ≤ rs := hr₀.trans (le_max_left _ _)
  have hrs0 : 0 < rs := zero_lt_one.trans_le (hs₀.trans hrs2)
  have hκ1 : 0 < 1-κ := by linarith [hκ.2]
  have hκ2 : κ ≤ 1 := by linarith
  have hb2 : 0 < 1-2*b := by linarith
  let η := ζ*(1-2*b)/2
  have hη : 0 < η := by positivity
  have hηb : η + ζ*b = ζ/2 := by simp only [η]; ring
  have hη2 : η ≤ ζ/2 := by
    have : 0 ≤ ζ*b := mul_nonneg hζ.le (ha.trans hab).le
    linarith
  have hC₁0 := zero_le_one.trans hC₁
  have hC₂0 := zero_le_one.trans hC₂
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨T₁, hT₁⟩ := ((((budget hC₁0 zero_le_one hκ2 hκ1 n).and
    (budget hC₁0 zero_le_one hκ2 hη k)).and ((budget hC₂0 zero_le_one hκ2 hκ1 p).and
    (budget hC₂0 zero_le_one hκ2 hη p))).and
    ((((tendsto_rpow_atTop (show 0 < 1-κ-ζ by linarith [hκ.2])).eventually_ge_atTop
      (max t₀ rs)).and ((tendsto_rpow_atTop hη).eventually_ge_atTop (3*R^2))).and
    (((tendsto_rpow_atTop (half_pos hζ)).eventually_ge_atTop (4*R+2)).and
      (eventually_ge_atTop (Real.exp 1))))).exists_forall_of_atTop
  refine ⟨C₁+C₂, max 1 T₁, by linarith, le_max_left _ _, ?_⟩
  intro S _ X D T Ar hT hAr
  obtain ⟨⟨⟨E1, E2⟩, E3, E4⟩, ⟨E5, E6⟩, E7, hTe⟩ := hT₁ T ((le_max_right _ _).trans hT)
  obtain ⟨E5, E5'⟩ := max_le_iff.1 E5
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  have hlog : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).2 hTe
  set r := T^(1-κ) with hrdef
  set u := T^ζ with hudef
  set t := T^(1-κ-ζ) with htdef
  set G := Real.log T + Real.log (2 + T / r) + Real.log (2 + T^(1:ℝ)) with hG
  have hr0 : 0 < r := Real.rpow_pos_of_pos hT0 _
  have hu0 : 0 < u := Real.rpow_pos_of_pos hT0 _
  have ht0 : 0 < t := Real.rpow_pos_of_pos hT0 _
  have hu1 : 1 ≤ u := Real.one_le_rpow hT1 hζ.le
  have hη1 : 1 ≤ T^η := Real.one_le_rpow hT1 hη.le
  have hr1 : 1 ≤ r := Real.one_le_rpow hT1 hκ1.le
  have hrt : r = t * u := by
    rw [hrdef, htdef, hudef, ← Real.rpow_add hT0]
    congr 1
    ring
  have htr : t ≤ r := by rw [hrt]; exact le_mul_of_one_le_right ht0.le hu1
  have hrT : r ≤ T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hT1 (show 1-κ ≤ 1 by linarith [hκ.1])
  have := X.prob
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  obtain ⟨hFo, ho⟩ := ho S X
  obtain ⟨hFc, hc⟩ := hc S X
  obtain ⟨F, hF, hF'⟩ := one_scale hFo hFc
  obtain ⟨-, ⟨lam, hlam⟩, hc⟩ := hc F hF'
  have eAr : F r = Ar := (hs S X _ ((hrs2.trans E5').trans htr)).1.unique
    (hF _ (E5.trans htr)) hAr
  have hAr0 : 0 < Ar := zero_lt_one.trans_le hAr.1
  have hFt := hF t E5
  have hFs := hF' rs hrs3
  have hFt0 : 0 < F t := zero_lt_one.trans_le hFt.1
  have hFs0 : 0 < F rs := zero_lt_one.trans_le hFs.1
  have hFT : 1 ≤ F T := (hF T ((E5.trans htr).trans hrT)).1
  have hArT : Ar^2 ≤ T := by
    have h1 := ((hs S X _ ((hrs2.trans E5').trans htr)).2 Ar hAr).2
    exact ((Real.le_sqrt hAr0.le hr0.le).1 h1).trans hrT
  -- the growth of the width
  have hgrow : R^2 * (3*T^η) ≤ u^(1-2*b) := by
    have : u^(1-2*b) = T^η * T^η := by
      rw [hudef, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0]
      congr 1
      simp only [η]
      ring
    rw [this]
    calc _ = 3*R^2 * T^η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right E6 (by positivity)
  have hratT : Ar / F t ≤ R * u^b := by
    have := (hratio S X t r (F t) Ar (hrs1.trans E5') htr hFt hAr).2.1
    rwa [hrt, mul_div_cancel_left₀ _ ht0.ne'] at this
  have w1 : 3*T^η * Ar^2 ≤ u * F t ^ 2 := slow hFt0 hAr0.le hu0 (by positivity) hratT hgrow
  have w2 : 3*T^η * Ar^2 ≤ r / rs * F rs ^ 2 := by
    refine slow hFs0 hAr0.le (div_pos hr0 hrs0) (by positivity)
      (hratio S X rs r (F rs) Ar hrs1 (E5'.trans htr) hFs hAr).2.1 (hgrow.trans ?_)
    refine Real.rpow_le_rpow hu0.le ?_ hb2.le
    rw [le_div_iff₀ hrs0, hrt, mul_comm]
    exact mul_le_mul_of_nonneg_right E5' hu0.le
  -- the two exceptions
  obtain ⟨H, -, hH, hHp⟩ := hc lam hlam 0 T (Real.log T) 0 le_rfl hT1 hlog
  have hexp (C : ℝ) : C * Real.exp (-Real.log T) = C * T ^ (-1:ℝ) := by
    rw [Real.exp_neg, Real.exp_log hT0, Real.rpow_neg_one]
  have p1 := (ho F hF 0 T (Real.log T) 0 le_rfl ((E5.trans htr).trans hrT) hlog).trans_eq
    (hexp C₁)
  have p2 : X.law.real (costsHold X F t₂ (F rs ^ 2 / rs) lam (1/8) C₂ p 0 T (Real.log T) 0)ᶜ ≤
      C₂ * T ^ (-1:ℝ) := by
    refine le_trans ?_ (hHp.trans_eq (hexp C₂))
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hH] with ω h1 h2 h3
    exact h2 (h1 h3)
  rw [lag_shift D]
  set U := (ordinaryHold X F t₀ 1 C₁ k n 0 T (Real.log T) 0)ᶜ ∪
    (costsHold X F t₂ (F rs ^ 2 / rs) lam (1/8) C₂ p 0 T (Real.log T) 0)ᶜ with hU
  have hsnd : (X.law.prod X.law).real (univ ×ˢ U) = X.law.real U := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul, measureReal_def]
  refine le_trans ?_ (hsnd.trans_le ((measureReal_union_le _ _).trans
    ((add_le_add p1 p2).trans_eq (add_mul _ _ _).symm)))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hsup := D.data.support
  have q0 := D.quiet 0
  have q1 := D.quiet (-((T - r) / X.α))
  rw [D.law, D.read] at hsup q0 q1
  have hg : ∀ᵐ w ∂X.law.prod X.law, Graphical.good (X.N w.2) :=
    (Measure.quasiMeasurePreserving_snd (μ := X.law)).ae
      ((Cell.search_event X.clocks.1).mono fun _ h => h.1)
  filter_upwards [hsup, q0, q1, hg] with w hw c0 c1 hn hbad
  refine ⟨mem_univ _, ?_⟩
  by_contra hout
  obtain ⟨o1, o2⟩ := not_or.mp (show ¬ (w.2 ∈ _ ∨ w.2 ∈ _) from hout)
  have o1 := not_not.mp o1
  have o2 := not_not.mp o2
  have h1 := o1 (T^(1:ℝ)) r (by rwa [Real.rpow_one]) (E5.trans htr) E1 0 T le_rfl (by linarith)
    (by linarith) (Ioc 0 (X.physical T))
    ⟨by rw [physical_zero]; exact Ioo_subset_Ioc_self,
      by rw [physical_zero]; exact Ioc_subset_Icc_self⟩
  have hsub : T - (T - r) = r := by ring
  have hG0 : 0 ≤ Real.log (2 + T / r) :=
    Real.log_nonneg (by have : 0 ≤ T / r := by positivity
                        linarith)
  -- the new first pieces
  have hj : ∀ i x j : ℤ, |(i : ℝ)| ≤ Ar^2 → |(x : ℝ)| ≤ Ar^2 →
      |(i : ℝ) - j| ≤ C₁ * G^k * F r ^ 2 → Connects X (T - r) T x j ((4*R+1)*T^(ζ/2)*Ar) w.2 := by
    intro i x j hi hx hij
    have hdist : |(x:ℝ) - j| ≤ 3*T^η * Ar^2 := by
      rw [eAr] at hij
      have h2 := hij.trans (mul_le_mul_of_nonneg_right E2 (sq_nonneg Ar))
      have h3 : |(x:ℝ) - j| ≤ |(x:ℝ)| + |(i:ℝ)| + |(i:ℝ) - j| := by
        have e1 : (x:ℝ) - j = x + -i + (i - j) := by ring
        rw [e1]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans_eq ?_) le_rfl)
        rw [abs_neg]
      have h4 := mul_le_mul_of_nonneg_right hη1 (sq_nonneg Ar)
      linarith
    have h2 := (o2 (T - r) T x j (sub_nonneg.2 hrT) (by linarith) (by linarith)).2
    simp only [hsub] at h2
    have hV0 : 0 ≤ min |(x:ℝ) - 0| |(j:ℝ) - 0| / F (max T t₂) ^ 2 := by positivity
    have hV : costBudget F t₂ T (Real.log T) 0 r x j ≤ G := by
      unfold costBudget
      rw [max_eq_right hr1]
      refine add_le_add le_rfl (Real.log_le_log (by linarith) (add_le_add le_rfl ?_))
      rw [Real.rpow_one, max_eq_left (((hrs3.trans E5').trans htr).trans hrT)]
      refine (div_le_self (by positivity) (one_le_pow₀ hFT)).trans ((min_le_left _ _).trans ?_)
      rw [sub_zero]
      exact hx.trans hArT
    have hV1 : 0 ≤ costBudget F t₂ T (Real.log T) 0 r x j := by
      unfold costBudget
      rw [max_eq_right hr1]
      have := Real.log_nonneg (show 1 ≤ 2 + min |(x:ℝ) - 0| |(j:ℝ) - 0| / F (max T t₂) ^ 2 by
        linarith)
      linarith
    have hVp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV1 hV p) hC₂0
    have h3 := h2 (by
      refine hdist.trans (w2.trans_eq ?_)
      ring) (hVp.trans E3)
    -- the convex cost
    have hq : |((x:ℝ) - j) / r| ≤ F t ^ 2 / t := by
      rw [abs_div, abs_of_pos hr0, div_le_div_iff₀ hr0 ht0]
      calc _ ≤ u * F t ^ 2 * t := mul_le_mul_of_nonneg_right (hdist.trans w1) ht0.le
        _ = F t ^ 2 * r := by rw [hrt]; ring
    have h4 := dual_low X ht0 hFt hq
    have h5 : r * Dual.phi X.speed (((x:ℝ) - j) / r) ≤ 3*R*T^(ζ/2)*Ar := by
      have e1 : r * (|((x:ℝ) - j) / r| / F t) = |(x:ℝ) - j| / F t := by
        rw [abs_div, abs_of_pos hr0]
        field_simp
      have e2 : T^(ζ/2) = T^η * u^b := by
        rw [hudef, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0, hηb]
      calc _ ≤ r * (|((x:ℝ) - j) / r| / F t) := mul_le_mul_of_nonneg_left h4 hr0.le
        _ = |(x:ℝ) - j| / F t := e1
        _ ≤ 3*T^η * Ar^2 / F t := div_le_div_of_nonneg_right hdist hFt0.le
        _ = 3*T^η * Ar * (Ar / F t) := by ring
        _ ≤ 3*T^η * Ar * (R * u^b) := mul_le_mul_of_nonneg_left hratT (by positivity)
        _ = _ := by rw [e2]; ring
    have h6 : C₂ * F (max r t₂) * costBudget F t₂ T (Real.log T) 0 r x j ^ p ≤ T^(ζ/2)*Ar := by
      rw [max_eq_left ((hrs3.trans E5').trans htr), eAr]
      calc _ = C₂ * costBudget F t₂ T (Real.log T) 0 r x j ^ p * Ar := by ring
        _ ≤ T^η * Ar := mul_le_mul_of_nonneg_right (hVp.trans E4) hAr0.le
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hT1 hη2) hAr0.le
    intro m hm1 hm2
    obtain ⟨q, V, h7, h8⟩ := h3 m hm1 hm2
    refine ⟨q, V, h7, h8.trans ?_⟩
    have h9 : 0 ≤ R*T^(ζ/2)*Ar := by positivity
    linarith
  have hfin := not_lag (D.data.cut _ hw.1) hn c0 (A := F) (W := Ar^2) hr0 le_rfl hrT
    (hArT.trans ((Real.rpow_one T).symm.le.trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hFT))))
    (by rw [eAr, one_mul]; exact hAr0.le) c1 h1.1 h1.2 hj
  refine hfin (hbad.mono ?_)
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [eAr]
  have e3 : u = T^(ζ/2) * T^(ζ/2) := by
    rw [hudef, ← Real.rpow_add hT0, add_halves]
  have h7 := mul_le_mul_of_nonneg_right (E2.trans (Real.rpow_le_rpow_of_exponent_le hT1 hη2))
    hAr0.le
  have h8 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right E7 (Real.rpow_nonneg hT0.le (ζ/2))) hAr0.le
  rw [e3]
  linarith

/-- **L:mix-a55.** -/
theorem common_supply : CommonSupply.{v} := by
  intro hs hratio hc ho hmeet κ hκ
  obtain ⟨a, b, R, t₁, ha, hab, hb, hR, ht₁, hr⟩ := id hratio
  obtain ⟨_, _, s₀, -, -, hs₀, hs'⟩ := id hs
  let ζ := κ*a/4
  have hζ : 0 < ζ := by have := hκ.1; positivity
  have hζ' : ζ ≤ 1/4 := by
    have : κ*a ≤ 1*1 := mul_le_mul (by linarith [hκ.2]) (by linarith) ha.le zero_le_one
    simp only [ζ]
    linarith
  obtain ⟨C₁, T₁, hC₁, -, hlag⟩ := lag_low hs hratio hc ho hκ hζ hζ'
  obtain ⟨θ, c, C₂, T₂, hθ, hc0, hC₂, -, hmeet⟩ := hmeet 1 (κ/2) le_rfl
    ⟨by linarith [hκ.1], by linarith [hκ.1, hκ.2]⟩
  obtain ⟨T₃, hT₃⟩ := (((tendsto_rpow_atTop (show 0 < 1-κ by linarith [hκ.2])).eventually_ge_atTop
    (max t₁ s₀)).and (((tendsto_rpow_atTop hζ).eventually_ge_atTop (3*R)).and
      ((tendsto_rpow_atTop hθ).eventually_ge_atTop 50))).exists_forall_of_atTop
  refine ⟨ζ, min c 1, C₂+C₁, max (max 1 T₁) (max T₂ T₃), hζ, lt_min hc0 one_pos, by linarith,
    (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro S _ X T Ar hT hAr
  obtain ⟨⟨hT1, hT₁⟩, hT₂, hT₃'⟩ := (max_le_iff.1 hT).imp max_le_iff.1 max_le_iff.1
  obtain ⟨E1, E2, E3⟩ := hT₃ T hT₃'
  obtain ⟨E1, E1'⟩ := max_le_iff.1 E1
  obtain ⟨D⟩ := film_data X
  have := X.prob
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  have hα : 0 < X.α := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hr0 : 0 < T^(1-κ) := Real.rpow_pos_of_pos hT0 _
  have hrs : T^(1-κ) ≤ T^(1-κ/2) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [hκ.1])
  obtain ⟨As, hAs, -⟩ := (hs' S X _ (E1'.trans hrs)).1
  have hAr0 : 0 < Ar := zero_lt_one.trans_le hAr.1
  have hArT : Ar^2 ≤ T^(1:ℝ) := by
    have h1 := ((hs' S X _ E1').2 Ar hAr).2
    exact ((Real.le_sqrt hAr0.le hr0.le).1 h1).trans
      (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [hκ.1]))
  have hgrow : 3*T^ζ*Ar ≤ As := by
    have h1 := (hr S X _ _ Ar As E1 hrs hAr hAs).1
    have h2 : (T^(1-κ/2) / T^(1-κ))^a = T^ζ * T^ζ := by
      rw [← Real.rpow_sub hT0, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0]
      congr 1
      simp only [ζ]
      ring
    rw [h2, div_le_div_iff₀ (zero_lt_one.trans_le hR) hAr0] at h1
    have h3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right E2 (Real.rpow_nonneg hT0.le ζ)) hAr0.le
    refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hR)
    linarith
  obtain ⟨m, hm, site, hsite⟩ := Rally.band_list (sq_nonneg Ar)
  have hsite' (i : Fin m) : |(site i : ℝ)| ≤ T^(1:ℝ) := by
    have := hsite.1 i
    simp only [siteWindow, mem_ofPred_eq, sub_zero] at this
    exact this.trans hArT
  have p1 := hmeet S X T As hT₂ hAs m hm site hsite' (fun _ => 0)
  have p2 := hlag S X D T Ar hT₁ hAr
  have hsup := D.data.support
  rw [D.law, D.read] at hsup
  have hfin : (X.law.prod X.law).real {ω | ¬ Together (T / X.α) (Ar^2) (T^ζ / X.d) (film X ω)} ≤
      C₂ * T^(-c) + C₁ * T^(-1:ℝ) := by
    refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add p1 p2))
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hsup, film_choices X (div_pos hT0 hα)] with w hw hch hbad
    by_contra hout
    obtain ⟨o1, o2⟩ := not_or.mp (show ¬ (w ∈ {ω | _} ∨ w ∈ {ω | _}) from hout)
    obtain ⟨hcut, hplan⟩ := cuttingPlanarity _ hw.1
    obtain ⟨G, hG, hz⟩ := scores_near (sq_nonneg Ar) hw.2 hch o2
    refine hbad (Rally.together hcut hplan hch (div_pos hT0 hα) ?_
      (div_nonneg (Real.rpow_nonneg hT0.le _) hd.le) ?_ hG hz hm hsite (not_not.mp o1))
    · rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hα.le
      rw [Real.rpow_sub hT0, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hT0 _)]
      have := mul_le_mul_of_nonneg_left E3 hT0.le
      linarith
    · rw [← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hd.le
      have := mul_le_mul_of_nonneg_left hAr.1 (Real.rpow_nonneg hT0.le ζ)
      linarith
  refine hfin.trans ?_
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1
      (neg_le_neg (min_le_left c 1))) (by linarith))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1
      (neg_le_neg (min_le_right c 1))) (by linarith))

end TetrominoDeposition.Mix.Meet
