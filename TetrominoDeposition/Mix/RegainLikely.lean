/-
Le Chen. L:mix-n-55, Steps 2 and 4. Without a connection that gains, a return is made of cheap
pieces. And a connection with a gain, repeated together with its reflection, gives a return
with any gain, at a fixed multiple of the time. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RegainCheap
public import TetrominoDeposition.Mix.RegainBox
public import TetrominoDeposition.Shells.GainFinal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Regain

open Graphical (Time Route regular ring)
open Ages (Diagram)
open Shells Shells.GainLaw Shells.GainBins Shells.GainReturn
open Shells.Diameter (panel)
open Repeated

universe v

/-- A site is joined to itself with a probability near 1, at a cost of order A. -/
lemma flat_return (hjoin : UniformJoins.{v}) {ε : ℝ} (hε : 0 < ε) : ∃ G t₁ : ℝ, 0 < G ∧ 1 ≤ t₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
      ∀ (e : ℝ) (y : ℤ), 0 ≤ e →
        1 - ε ≤ X.law.real {ω | Connects X e (e + t) y y (G * A) ω} := by
  obtain ⟨k, -, hjoin⟩ := hjoin
  obtain ⟨J, hJ, hjoin⟩ := hjoin 1 le_rfl
  have hJ0 : 0 < J := by linarith
  let u := 1 + J / ε
  have hu : 1 ≤ u := le_add_of_nonneg_right (by positivity)
  have hsmall : J * Real.exp (-u) ≤ ε := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u), ← div_le_iff₀' hε]
    have := Real.add_one_le_exp u
    simp only [u] at this ⊢
    linarith
  have hu0 : 0 < u := by linarith
  refine ⟨J * u ^ k, max 1 (J * u ^ k), by positivity, le_max_left _ _, ?_⟩
  intro S _ X t A ht hA e y he
  have ht0 : 0 < t := by linarith [le_max_left 1 (J * u ^ k)]
  have h1 := (hjoin S X t A u e y hu ((le_max_right _ _).trans ht) hA he).trans hsmall
  have hsub : joinsNear X e t A 1 (J * A * u ^ k) y ⊆
      {ω | Connects X e (e + t) y y (J * u ^ k * A) ω} := fun ω hω => by
    have := hω e (e + t) y y le_rfl (by linarith) (by linarith) (by linarith)
      (by rw [sub_self, abs_zero]; positivity) (by rw [sub_self, abs_zero]; positivity)
    rwa [mul_right_comm] at this
  have h2 := (odds_copy X he ht0.le (J * u ^ k * A) y y).1
  have h3 : X.law.real {ω | Connects X e (e + t) y y (J * u ^ k * A) ω}ᶜ ≤ ε :=
    (measureReal_mono (compl_subset_compl.2 hsub)).trans h1
  rw [probReal_compl_eq_one_sub₀ h2] at h3
  linarith

/-- **Step 2.** Without a connection that gains, a return over half of the window is made of N
pieces, at least half of them cheap. -/
theorem likely (hscale : UniformScale.{v}) (hratio : UniformPowerRatio.{v})
    (hmot : UniformMotion.{v}) (hjoin : UniformJoins.{v}) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (N : ℕ) (ζ κ T₁ : ℝ), 1 ≤ N ∧ 0 < ζ ∧ 0 < κ ∧ 1 ≤ T₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T B s A : ℝ), T₁ ≤ T → IsScale X T B →
        T = 2 * (N * s) → IsScale X s A →
        (∀ l, 0 < l → l ≤ T / X.α → ∀ b i j,
          odds (filmMeasure X) b l (launchSpeed X) (-(κ * B / X.d)) {i} {j} < ζ) →
        (X.law.prod X.law).real {w | ¬ Good (flat (A / X.d)) (launchSpeed X)
          (-(X.physical (T / 4 + N * s) : ℝ)) (s / X.α) (η * A / X.d) 0 N (copies X w)} ≤ 1/4 := by
  obtain ⟨G, t₂, hG, ht₂, hflat⟩ := flat_return hjoin (show (0:ℝ) < 1/16 by norm_num)
  obtain ⟨D₀, t₃, hD₀, ht₃, hstay⟩ := stays_likely hmot one_pos hG
    (show (0:ℝ) < 1/16 by norm_num)
  have hs' := hscale
  obtain ⟨_, _, t₅, -, -, ht₅, hscale⟩ := hscale
  have hr' := hratio
  obtain ⟨a, b, R, t₄, ha, hab, hb, hR, ht₄, hratio⟩ := hratio
  have hb0 : 0 ≤ b := (ha.trans hab).le
  obtain ⟨N, hN, hNL⟩ := ForceProof.pieces_enough (b := b) (L := G * R)
    (show b < 1 by linarith) (show 0 < η / 10 by positivity)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hR0 : 0 < R := by linarith
  let κ := η / (20 * (R * (2 * (N:ℝ)) ^ b))
  have hκ : 0 < κ := by positivity
  obtain ⟨ζ, T₁, hζ, hT₁, hbox⟩ := no_gain hs' hr' hjoin hD₀ hκ (show (0:ℝ) < 1/8 by norm_num)
  let t₀ := max (max t₂ t₃) (max t₄ t₅)
  refine ⟨N, ζ, κ, max T₁ (2 * N * t₀), hN, hζ, hκ, hT₁.trans (le_max_left _ _), ?_⟩
  intro S _ X T B s A hT hB hTs hA hno
  have hbad := hbox S X T B ((le_max_left _ _).trans hT) hB hno 0 0 le_rfl
  have hs2 : t₀ ≤ s := by
    have h1 := (le_max_right _ _).trans hT
    rw [hTs, mul_assoc] at h1
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h1 two_pos) (by linarith)
  have s₂ : t₂ ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs2
  have s₃ : t₃ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs2
  have s₄ : t₄ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs2
  have s₅ : t₅ ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs2
  have hsp : 0 < s := by linarith
  have hsN : s ≤ N * s := le_mul_of_one_le_left hsp.le hN1
  have hNp : 0 < N * s := by linarith
  have hNT : N * s ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hα := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.2 hα
  obtain ⟨A', hA', -⟩ := (hscale S X (N * s) (s₅.trans hsN)).1
  have hA0 : 0 < A := by linarith [hA.1]
  have hA0' : 0 < A' := by linarith [hA'.1]
  let ρ := η / 10 * (A / X.d)
  have hρ : 0 < ρ := by positivity
  -- the cost of the return
  have hBN : G * A' / X.d ≤ N * ρ := by
    have h1 := (hratio S X s (N * s) A A' s₄ hsN hA hA').2.1
    rw [mul_div_cancel_right₀ _ hsp.ne', div_le_iff₀ hA0] at h1
    have h2 : G * A' ≤ η / 10 * N * A := by
      calc _ ≤ G * (R * (N:ℝ) ^ b * A) := by gcongr
        _ = G * R * (N:ℝ) ^ b * A := by ring
        _ ≤ η / 10 * N * A := by gcongr
    calc _ ≤ η / 10 * N * A / X.d := div_le_div_of_nonneg_right h2 hd.le
      _ = _ := by simp only [ρ]; ring
  have hBT : 2 * (κ * B / X.d) ≤ ρ := by
    have h1 := (hratio S X s T A B s₄ (by linarith) hA hB).2.1
    rw [show T / s = 2 * N by rw [hTs]; field_simp, div_le_iff₀ hA0] at h1
    calc _ ≤ 2 * (κ * (R * (2 * (N:ℝ)) ^ b * A) / X.d) := by gcongr
      _ = ρ := by simp only [κ, ρ]; field_simp; norm_num
  have hWT : A' ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hA0'.le (scale_mono hNp.le hNT hA' hB) 2
  have hE : 0 ≤ T / 4 := by linarith
  let C := {ω | Connects X (T / 4) (T / 4 + N * s) 0 0 (G * A') ω}
  have hC : X.law.real Cᶜ ≤ 1/16 := by
    have h1 := hflat S X (N * s) A' (s₂.trans hsN) hA' (T / 4) 0 hE
    rw [probReal_compl_eq_one_sub₀ (odds_copy X hE hNp.le _ 0 0).1]
    linarith
  let J := sitesNear ((0:ℤ):ℝ) (D₀ * A' ^ 2)
  let F := {ω | Cell.fieldOf (X.N ω) (X.B ω) ∈
    staysTest X (T / 4) (N * s) (G * A') (sitesNear ((0:ℤ):ℝ) (1 * A' ^ 2)) J}
  have mF : MeasurableSet F := field_meas_all X (allSeen_meas _ _ _)
  have hF : X.law.real Fᶜ ≤ 1/16 := by
    have h1 := hstay S X (N * s) A' (s₃.trans hsN) hA' (T / 4) ((0:ℤ):ℝ) hE J subset_rfl
    rw [probReal_compl_eq_one_sub mF]
    linarith [show 1 - 1/16 ≤ X.law.real F from h1]
  have hCF : (X.law.prod X.law).real {w : S × S | w.2 ∈ Cᶜ ∪ Fᶜ} ≤ 1/8 := by
    rw [copy_real X]
    exact (measureReal_union_le _ _).trans ((add_le_add hC hF).trans_eq (by norm_num))
  refine le_trans (le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (measureReal_union_le _ _)) (show _ ≤ (1:ℝ)/4 from (add_le_add hbad hCF).trans_eq (by norm_num))
  filter_upwards [copies_axis X, Measure.quasiMeasurePreserving_snd (μ := X.law) |>.ae
    (regular_all X)] with w hw hn hgood
  by_contra hcon
  have hcon' : w ∉ ({w | ¬ Costly X 0 T B D₀ (2 * (κ * B / X.d)) 0 (copies X w)} ∪
    {w | w.2 ∈ Cᶜ ∪ Fᶜ}) := hcon
  rw [mem_union, not_or] at hcon'
  have low := not_not.mp hcon'.1
  have hC' : w.2 ∈ C := by_contra fun h => hcon'.2 (.inl h)
  have hF' : w.2 ∈ F := by_contra fun h => hcon'.2 (.inr h)
  obtain ⟨p, hp, h1, h2, h3⟩ := connects_panel hn (Cell.stored X.N X.B w.1) hE hNp.le hC'
  have hconf := stays_panel (u := Cell.stored X.N X.B w.1) hn hE hNp.le hF' hp
    (by rw [h1]; change |((0:ℤ):ℝ) - ((0:ℤ):ℝ)| ≤ _; rw [sub_self, abs_zero]; positivity) h3
  have h3' : p.cost (launchSpeed X) ≤ N * ρ := ((le_div_iff₀' hd).2 h3).trans hBN
  have hX := (cuttingPlanarity _ hw).1
  apply hgood
  have hsα : N * (s / X.α) = N * s / X.α := by ring
  have key : Good (flat (A / X.d)) (launchSpeed X) (-(X.physical (T / 4 + N * s) : ℝ)) (s / X.α)
      (10 * ρ) 0 N (copies X w) := by
    refine pieces hX (div_pos hsp hα) hρ (by rw [hsα]; exact hp) h1 (fun x z hx hz hxz => ?_) h3' ?_
    · obtain ⟨e1, e2, e3⟩ := Variables.cut_endpoints hX hp.1 hx hz hxz
      have inbox : ∀ c, p.On none c → |((p.site c : ℤ) : ℝ) - ((0:ℤ):ℝ)| ≤ D₀ * B ^ 2 :=
        fun c hc => le_trans (show _ ≤ D₀ * A' ^ 2 from hconf c hc)
          (mul_le_mul_of_nonneg_left hWT hD₀.le)
      have a₁ : (X.physical (T / 4 + N * s) : ℝ) = 3 * T / 4 / X.α := by
        rw [physical_coe (by linarith)]; congr 1; linarith
      have a₂ : (X.physical (0 + T) : ℝ) = T / X.α := by
        rw [physical_coe (by linarith), zero_add]
      have t1 : -(X.physical (0 + T) : ℝ) + T / X.α / 4 ≤ time x := by
        have := Shells.Repeat.time_mono hx.2.1
        rw [hp.2.1] at this
        change -(X.physical (T / 4 + N * s) : ℝ) ≤ time x at this
        rw [a₁] at this
        rw [a₂]
        refine le_trans (le_of_eq ?_) this
        ring
      have t2 : time z ≤ -(X.physical (0 + T) : ℝ) + 3 * (T / X.α) / 4 := by
        have := Shells.Repeat.time_mono hz.2.2
        rw [hp.2.2] at this
        change time z ≤ -(X.physical (T / 4 + N * s) : ℝ) + N * s / X.α at this
        rw [a₁] at this
        rw [a₂]
        refine this.trans (le_of_eq ?_)
        rw [show N * s = T / 2 by linarith]
        ring
      have := low _ e1.1 (by rw [e1.2.1]; exact t1) (by rw [e1.2.2]; exact t2)
        (by rw [e2]; exact inbox _ hx) (by rw [e3]; exact inbox _ hz)
      linarith
    · refine h3'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc ρ ≤ 1 * (A / X.d) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := one_mul _
  rwa [show 10 * ρ = η * A / X.d by simp only [ρ]; ring] at key

lemma film_steady {S : Type v} [MeasurableSpace S] (X : Diagram S) :
    Steady (filmMeasure X) (launchSpeed X) := steady axisShift X.clocks _

/-- **Step 4.** A connection with a gain of order B gives a return with any gain, at a fixed
multiple of the time. -/
theorem returns (hscale : UniformScale.{v}) (hratio : UniformPowerRatio.{v})
    (hjoin : UniformJoins.{v}) {H κ ζ : ℝ} (hH : 0 < H) (hκ : 0 < κ) (hζ : 0 < ζ) :
    ∃ m p T₁ : ℝ, 1 ≤ m ∧ 0 < p ∧ 1 ≤ T₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T B A : ℝ), T₁ ≤ T → IsScale X T B →
        IsScale X (m * T) A → ∀ l, 0 < l → l ≤ T / X.α → ∀ b i j,
          ζ ≤ odds (filmMeasure X) b l (launchSpeed X) (-(κ * B / X.d)) {i} {j} →
            ∀ (e : ℝ) (y : ℤ), 0 ≤ e →
              p ≤ X.law.real {ω | Connects X e (e + m * T) y y (-(H * A)) ω} := by
  obtain ⟨G, t₂, hG, ht₂, hflat⟩ := flat_return hjoin (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨_, _, t₅, -, -, ht₅, hscale⟩ := hscale
  obtain ⟨a, b', R, t₄, ha, hab, hb, hR, ht₄, hratio⟩ := hratio
  have hb0 : 0 ≤ b' := (ha.trans hab).le
  have hR0 : 0 < R := by linarith
  let ρ := R * (3:ℝ) ^ b'
  obtain ⟨n, hn, hnL⟩ := ForceProof.pieces_enough (b := b') (L := (H + G) * ρ)
    (show b' < 1 by linarith) (show 0 < 2 * κ by positivity)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨2 * n + 1, (ζ ^ 2) ^ n * (1/2), max t₂ (max t₄ t₅), by linarith, by positivity,
    ht₂.trans (le_max_left _ _), ?_⟩
  intro S _ X T B A hT hB hA l hl hlT b i j hg e y he
  have T₂ : t₂ ≤ T := (le_max_left _ _).trans hT
  have T₄ : t₄ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have T₅ : t₅ ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hTp : 0 < T := by linarith
  have hα := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.2 hα
  have hR' := regular (copies_meas X) (copies_axis X)
  let l' := X.α * l
  have hl' : 0 < l' := mul_pos hα hl
  have hlT' : l' ≤ T := (le_div_iff₀' hα).1 hlT
  let w := (2 * n + 1) * T - n * (l' + l')
  have hnl : (n:ℝ) * (l' + l') ≤ n * (T + T) := by gcongr
  have hw : T ≤ w := by simp only [w]; linarith
  have hwm : w ≤ (2 * n + 1) * T := by
    have : 0 ≤ (n:ℝ) * (l' + l') := by positivity
    simp only [w]; linarith
  have hwp : 0 < w := by linarith
  have hB0 : 0 < B := by linarith [hB.1]
  obtain ⟨A', hA', -⟩ := (hscale S X w (T₅.trans hw)).1
  -- the rest of the time
  have rest : ∀ a, 1/2 ≤
      odds (filmMeasure X) a (w / X.α) (launchSpeed X) (G * A' / X.d) {y} {y} := by
    intro a
    have h1 := hflat S X w A' (T₂.trans hw) hA' 0 y le_rfl
    rw [← (odds_copy X le_rfl hwp.le (G * A') y y).2, zero_add] at h1
    have h2 := film_steady X (-(X.physical (0 + w) : ℝ)) a (w / X.α) (G * A' / X.d) 1 0 y y
    simp only [GainMove.siteAt, Units.val_one, one_mul, add_zero, zero_add] at h2
    exact le_trans (by linarith) (le_trans h1 h2)
  have key := GainRepeat.repeated hR' (film_clock X) (fun Y hY => (cuttingPlanarity Y hY).1)
    (film_steady X) hl (div_pos hwp hα) hζ.le hg rest n (-(X.physical (e + (2 * n + 1) * T) : ℝ))
  have hm0 : 0 ≤ (2 * (n:ℝ) + 1) * T := by positivity
  have e₁ : (n:ℝ) * (l + l) + w / X.α = (2 * n + 1) * T / X.α := by
    simp only [w, l']; field_simp; ring
  rw [e₁] at key
  rw [← (odds_copy X he hm0 (-(H * A)) y y).2]
  refine key.trans (odds_le hR' fun Y _ hx i hi j hj => ?_)
  obtain ⟨p, hp, h1, h2, h3⟩ := hx i hi j hj
  refine ⟨p, hp, h1, h2, h3.trans ?_⟩
  have hB1 : A' ≤ A := scale_mono hwp.le hwm hA' hA
  have hB2 : A ≤ ρ * (n:ℝ) ^ b' * B := by
    have h4 := (hratio S X T ((2 * n + 1) * T) B A T₄
      (le_mul_of_one_le_left hTp.le (by linarith)) hB hA).2.1
    rw [mul_div_cancel_right₀ _ hTp.ne', div_le_iff₀ hB0] at h4
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ hB0.le)
    have h5 : (2 * (n:ℝ) + 1) ^ b' ≤ (3 * (n:ℝ)) ^ b' :=
      Real.rpow_le_rpow (by positivity) (by linarith) hb0
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h5
    calc _ ≤ R * ((3:ℝ) ^ b' * (n:ℝ) ^ b') := mul_le_mul_of_nonneg_left h5 hR0.le
      _ = _ := by simp only [ρ]; ring
  have h6 : (H + G) * A ≤ 2 * κ * n * B := by
    calc _ ≤ (H + G) * (ρ * (n:ℝ) ^ b' * B) := by gcongr
      _ = (H + G) * ρ * (n:ℝ) ^ b' * B := by ring
      _ ≤ _ := by gcongr
  have h7 := mul_le_mul_of_nonneg_left hB1 hG.le
  have e₂ : (n:ℝ) * (-(κ * B / X.d) + -(κ * B / X.d)) + G * A' / X.d =
      (G * A' - 2 * κ * n * B) / X.d := by ring
  rw [e₂]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

end TetrominoDeposition.Mix.Regain
