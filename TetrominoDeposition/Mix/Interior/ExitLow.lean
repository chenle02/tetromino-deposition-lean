/-
Le Chen. Proof: no exits from the cylinder on the pieces of the window
(-T, 0), except on a small event. The constants of L:mix-cost come first, then the number n of
pieces, then the first age. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Interior.Cut
public import TetrominoDeposition.Mix.Interior.Setting
import TetrominoDeposition.Mix.Interior.Bands
import TetrominoDeposition.Shells.Interior.CylGrid
import TetrominoDeposition.Shells.Interior.ExitGain
import TetrominoDeposition.Shells.Interior.ExitOne
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Interior

open Ages (Diagram)
open Shells
open Shells.Dual (phi)
open Shells.Interior (ExitPiece exit_epsilon exit_tail)

universe v

section OneSample

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {ω : S}

lemma connects_mono {r f K K' : ℝ} {x y : ℤ} (h : Connects X r f x y K ω) (hK : K ≤ K') :
    Connects X r f x y K' ω := by
  intro w h1 h2
  obtain ⟨q, V, h3, h4⟩ := h w h1 h2
  exact ⟨q, V, h3, h4.trans hK⟩

/-- E:mix-53 in the form that the exits use. -/
lemma hold_priceable {A : ℝ → ℝ} {t₀ qs lam ε C t u z N D d W l : ℝ} {p : ℕ}
    (hω : ω ∈ costsHold X A t₀ qs lam ε C p 0 t u z)
    (hcut : ∀ h x : ℝ, 0 < h → h * cutDual X qs lam (x / h) = costShape X lam h x)
    (hnear : ∀ h x : ℝ, 0 < h → |x| ≤ qs * h → h * phi X.speed (x / h) = costShape X lam h x)
    (herr : ∀ (h : ℝ) (x y : ℤ), 0 < h → h ≤ t → min |(x:ℝ) - z| |(y:ℝ) - z| ≤ D * W →
      C * A (max h t₀) * costBudget A t₀ t u z h x y ^ p ≤ N)
    (hcone : 2 * D * W ≤ qs * l)
    (hlong : ∀ x y : ℤ, min |(x:ℝ) - z| |(y:ℝ) - z| ≤ D * W →
      C * costBudget A t₀ t u z l x y ^ p ≤ l)
    (hl : 0 < l) (hd : 0 < d) (hW : 0 ≤ W) :
    Priceable X (costShape X lam) D d ε N W l t z ω := by
  refine ⟨fun r f x y hr hrf hf hxy => ?_, fun r x y hr hrl hx hy => ?_⟩
  · have h := (hω r f x y hr hrf (by linarith)).1
    have e := herr (f-r) x y (by linarith) (by linarith) hxy
    rw [hcut _ _ (by linarith)] at h
    intro w hw q V hq
    exact (sub_le_sub_left e _).trans (h w hw q V hq)
  · have h := (hω r (r+l) x y hr (by linarith) (by linarith)).2
    rw [add_sub_cancel_left] at h
    have hDW : (D-d) * W ≤ D * W := mul_le_mul_of_nonneg_right (by linarith) hW
    have hxy : min |(x:ℝ) - z| |(y:ℝ) - z| ≤ D * W := (min_le_left _ _).trans (hx.trans hDW)
    have h1 : |(x:ℝ) - y| ≤ qs * l := by
      rw [abs_sub_comm] at hy
      have h2 := abs_sub_le (x:ℝ) z y
      linarith
    have e := herr l x y hl (by linarith) hxy
    have h3 := h h1 (hlong x y hxy)
    rw [hnear _ _ hl h1] at h3
    exact connects_mono h3 (by linarith)

end OneSample

/-- The scale of a small part of the duration is small. -/
lemma small_part (hr : UniformPowerRatio.{v}) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (n₀ : ℕ) (s₀ : ℝ), 1 ≤ n₀ ∧ 1 ≤ s₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ (S : Type v) [MeasurableSpace S]
      (X : Diagram S) (t A A' : ℝ), s₀ ≤ t / n → IsScale X t A → IsScale X (t / n) A' →
        A' ≤ κ * A := by
  obtain ⟨a, _, R, s₀, ha, -, -, hR, hs₀, hr⟩ := hr
  have h1 := ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (R / κ))
  obtain ⟨n₀, h1⟩ := h1.exists_forall_of_atTop
  refine ⟨max 1 n₀, s₀, le_max_left _ _, hs₀, fun n hn S _ X t A A' ht hA hA' => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hn0 : (0:ℝ) < n := by linarith
  have h2 : R / κ ≤ (n:ℝ) ^ a := h1 n ((le_max_right _ _).trans hn)
  have hl : 0 < t / n := by linarith
  have ht0 : 0 < t := by
    have := mul_pos hl hn0
    rwa [div_mul_cancel₀ _ hn0.ne'] at this
  have h3 := (hr S X (t / n) t A' A ht (div_le_self ht0.le hn1) hA' hA).1
  rw [div_div_cancel₀ ht0.ne'] at h3
  have hA0 : 0 < A' := by linarith [hA'.1]
  have hR0 : 0 < R := by linarith
  rw [div_le_div_iff₀ hR0 hA0] at h3
  rw [div_le_iff₀ hκ] at h2
  have h4 : R * A' ≤ R * (κ * A) := by
    calc R * A' ≤ (n:ℝ) ^ a * κ * A' := mul_le_mul_of_nonneg_right h2 hA0.le
      _ = κ * ((n:ℝ) ^ a * A') := by ring
      _ ≤ κ * (A * R) := mul_le_mul_of_nonneg_left h3 hκ.le
      _ = _ := by ring
  exact le_of_mul_le_mul_left h4 hR0

/-- The numbers of the exit estimate, and the event of the record. -/
theorem exit_numbers (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v})
    (hl : UniformSupportLines.{v}) (hc : UniformCosts.{v}) {D d δ : ℝ} (hd : 0 < d) (hD : d < D)
    (hδ : 0 < δ) : ∃ (ε E : ℝ) (n₀ : ℕ), 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∃ t₁ : ℝ, 1 ≤ t₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
        ∃ Φ : ℝ → ℝ → ℝ, ExitFit Φ D d ε (E * A) (A ^ 2) (t / n) ∧ ∀ z : ℝ, ∃ P : Set S,
          X.law.real Pᶜ ≤ δ ∧ ∀ ω ∈ P, Priceable X Φ D d ε (E * A) (A ^ 2) (t / n) t z ω := by
  have hD0 : 0 < D := hd.trans hD
  obtain ⟨ε, ⟨he, he'⟩, hfrac⟩ := exit_epsilon hd hD
  obtain ⟨t₀, ht₀, hc⟩ := hc
  obtain ⟨p, r₀, hp, hr₀, hc⟩ := hc ε he he'
  obtain ⟨C', ts, _, hC', hts, hshape⟩ := shape_supply hr hl
  obtain ⟨C, hC, hc⟩ := hc (max r₀ ts) (le_max_left _ _)
  obtain ⟨u, hu, htail⟩ := exit_tail hC hδ
  obtain ⟨E, tE, hE, htE, herr⟩ := budget_error hr t₀ C u D p ht₀ hC hu hD0 hp
  obtain ⟨κ, hκ, hκ1, hκ2, hκ3⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ κ ≤ d ∧ E * C' * κ ≤ ε * d := by
    have hEC : 0 < E * C' := by positivity
    refine ⟨min 1 (min d (ε * d / (E * C'))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    rw [← le_div_iff₀' hEC]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n₀, s₁, hn₀, hs₁, hsmall⟩ := small_part hr hκ
  obtain ⟨_, -, hpart⟩ := part_scale hs hr
  refine ⟨ε, E, n₀, hn₀, fun n hn => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn₀.trans hn
  have hn0 : (0:ℝ) < n := by linarith
  obtain ⟨t₂, ht₂, hpart⟩ := hpart n hn1
  obtain ⟨t₃, ht₃, hshape⟩ := hshape (max r₀ ts) (le_max_right _ _) (2 * D * n) (by positivity)
  let L := C * (u + Real.log (2 + n) + Real.log (2 + D)) ^ p
  refine ⟨max (max t₂ tE) (max (n * s₁) (max (n * t₃) (n * L))),
    ht₂.trans ((le_max_left _ _).trans (le_max_left _ _)), fun S _ X t A ht hA => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (max_le_iff.1 ht).imp max_le_iff.1 max_le_iff.1
  obtain ⟨h4, h5⟩ := max_le_iff.1 h4
  have ht1 : 1 ≤ t := ht₂.trans h1
  have ht0 : 0 < t := by linarith
  have hlp : 0 < t / n := div_pos ht0 hn0
  have hlt : t / n ≤ t := div_le_self ht0.le hn1
  have h3' : s₁ ≤ t / n := (le_div_iff₀' hn0).2 h3
  have h4' : t₃ ≤ t / n := (le_div_iff₀' hn0).2 h4
  have h5' : L ≤ t / n := (le_div_iff₀' hn0).2 h5
  obtain ⟨A', hA', k1, -, -⟩ := hpart S X t A h1 hA
  have hA0 : 0 < A := by linarith [hA.1]
  have hA0' : 0 < A' := by linarith [hA'.1]
  have k2 : A' ≤ κ * A := hsmall n hn S X t A A' h3' hA hA'
  obtain ⟨⟨F, hF⟩, hc⟩ := hc S X
  obtain ⟨-, ⟨lam, hlam⟩, hc⟩ := hc F hF
  have hρ : t₀ ≤ max r₀ ts := hr₀.trans (le_max_left _ _)
  obtain ⟨good, hcut, hnear, hlin⟩ := hshape S X (F (max r₀ ts)) lam (hF _ hρ) hlam
  obtain ⟨hcone, hlin, -⟩ := hlin (t / n) A' h4' hA'
  have ht₀t : t₀ ≤ t := htE.trans h2
  have eA : F t = A := by
    obtain ⟨_, _, s₀, -, -, -, hs⟩ := hs
    exact le_antisymm (scale_grows ht0.le le_rfl (hF t ht₀t) hA)
      (scale_grows ht0.le le_rfl hA (hF t ht₀t))
  have hAA : A' ≤ A := k2.trans (mul_le_of_le_one_left hA0.le hκ1)
  have g1 : A' ^ 2 ≤ d * A ^ 2 := by
    calc A' ^ 2 = A' * A' := sq _
      _ ≤ (κ * A) * A := mul_le_mul k2 hAA hA0'.le (by positivity)
      _ = κ * A ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hκ2 (sq_nonneg _)
  have g2 : E * C' * A' ≤ ε * d * A := by
    calc E * C' * A' ≤ E * C' * (κ * A) := mul_le_mul_of_nonneg_left k2 (by positivity)
      _ = E * C' * κ * A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hκ3 hA0.le
  refine ⟨costShape X lam, ⟨good, hD, hd, by positivity, by positivity, he, he', hfrac,
    fun s x hs0 hsl hx => leg_gain good he (by linarith) hA0 hA0' g1 g2 hlin hs0 hsl hx⟩,
    fun z => ?_⟩
  obtain ⟨G, -, hG, hP⟩ := hc lam hlam 0 t u z le_rfl ht1 hu
  refine ⟨costsHold X F t₀ (F (max r₀ ts) ^ 2 / max r₀ ts) lam ε C p 0 t u z, ?_, fun ω hω => ?_⟩
  · have := X.prob
    refine le_trans ?_ (hP.trans htail)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hG] with ω h hω hmem using hω (h hmem)
  refine hold_priceable hω hcut hnear ?_ ?_ ?_ hlp hd (sq_nonneg A)
  · intro h x y hh hht hxy
    have := herr S X F hF t h z x y h2 hh hht (by rwa [eA])
    rwa [eA] at this
  · have h6 : 2 * D * n * (A' ^ 2 / (t / n)) * (t / n) ≤
        F (max r₀ ts) ^ 2 / max r₀ ts * (t / n) := mul_le_mul_of_nonneg_right hcone.le hlp.le
    refine le_trans ?_ h6
    rw [mul_assoc (2 * D * n), div_mul_cancel₀ _ hlp.ne', mul_assoc (2 * D)]
    exact mul_le_mul_of_nonneg_left k1 (by positivity)
  · intro x y hxy
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (budget_nonneg hu ht0) ?_ p)
      (by linarith)) h5'
    exact budget_piece ht₀t ht0 hn0 (by rw [eA]; exact hA0) (by rwa [eA])

/-- **No exits** from the cylinder on the n pieces of the window (-T, 0). -/
theorem exit_low (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v})
    (hl : UniformSupportLines.{v}) (hc : UniformCosts.{v}) {D d δ : ℝ} (hd : 0 < d) (hD : d < D)
    (hδ : 0 < δ) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∃ t₁ : ℝ, 1 ≤ t₁ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (_ : FilmData X) (t A : ℝ), t₁ ≤ t →
        IsScale X t A → ∀ z : ℝ, (X.law.prod X.law).real {w | ¬ ∀ i : Fin n,
          ExitPiece (Shells.Interior.edge (-(t / X.α)) (t / X.α / n) i) (t / X.α / n) z
            (D * A ^ 2) ((D-d) * A ^ 2) (film X w)} ≤ δ := by
  obtain ⟨ε, E, n₀, hn₀, h⟩ := exit_numbers hs hr hl hc hd hD hδ
  refine ⟨n₀, hn₀, fun n hn => ?_⟩
  obtain ⟨t₁, ht₁, h⟩ := h n hn
  refine ⟨t₁, ht₁, fun S _ X F t A ht hA z => ?_⟩
  obtain ⟨Φ, hfit, h⟩ := h S X t A ht hA
  obtain ⟨P, hP, h⟩ := h z
  have := X.prob
  have hα : (0:ℝ) < X.α := X.pos
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn₀.trans hn
  have hlp : 0 < t / n := div_pos (by linarith) hn0
  have hsnd : (X.law.prod X.law).real (univ ×ˢ Pᶜ) = X.law.real Pᶜ := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul, measureReal_def]
  refine le_trans ?_ (hsnd.trans_le hP)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hsup := F.data.support
  have hq : ∀ s, ∀ᵐ ω ∂F.data.law, ∀ z, ¬ Launch (F.data.read ω) s z := F.quiet
  rw [F.law, F.read] at hsup
  simp only [F.law, F.read] at hq
  have hg : ∀ᵐ w ∂X.law.prod X.law, Graphical.good (X.N w.2) :=
    (Measure.quasiMeasurePreserving_snd (μ := X.law)).ae
      ((Cell.search_event X.clocks.1).mono fun _ h => h.1)
  let r : Fin n → ℝ := fun i => t - (i+1) * (t / n)
  have hq2 : ∀ᵐ w ∂X.law.prod X.law, ∀ i : Fin n, (∀ z, ¬ Launch (film X w) (-(r i / X.α)) z) ∧
      ∀ z, ¬ Launch (film X w) (-((r i + t / n) / X.α)) z :=
    ae_all_iff.mpr fun i => (hq _).and (hq _)
  filter_upwards [hsup, hg, hq2] with w hw hn' hquiet hbad
  refine ⟨mem_univ _, fun hmem => hbad fun i => ?_⟩
  have hi : ((i:ℕ):ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have hr0 : 0 ≤ r i := by
    have h1 := mul_le_mul_of_nonneg_right hi hlp.le
    rw [mul_div_cancel₀ _ hn0.ne'] at h1
    exact sub_nonneg.2 h1
  have hrl : r i + t / n ≤ t := by
    have h1 : 0 ≤ ((i:ℕ):ℝ) * (t / n) := by positivity
    change t - (((i:ℕ):ℝ)+1) * (t / n) + t / n ≤ t
    linarith
  have key := exit_sample hfit hlp (F.data.cut _ hw.1) hn' (h _ hmem) hr0 hrl (hquiet i).1
    (hquiet i).2
  have e1 : t / n / X.α = t / X.α / n := div_right_comm _ _ _
  have e2 : -((r i + t / n) / (X.α:ℝ)) =
      Shells.Interior.edge (-(t / X.α)) (t / X.α / n) i := by
    change -((t - (((i:ℕ):ℝ)+1) * (t / n) + t / n) / (X.α:ℝ)) =
      -(t / X.α) + ((i:ℕ):ℝ) * (t / X.α / n)
    rw [← e1]
    ring
  rwa [e1, e2] at key

end TetrominoDeposition.Mix.Interior
