/-
Le Chen. The size of the allowed envelope constants, uniformly in the fraction.
First a power tail for centred scores from unit F1, then the halving argument of
P:power-chord. The halving is iterated, so no least constant is needed.
-/
module

public import TetrominoDeposition.Mix.SpeedMean
public import TetrominoDeposition.Cell.ChordSavingFilm
public import TetrominoDeposition.Cell.JoinDeficitFilm

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

universe v

variable {S : Type v} [MeasurableSpace S] {X : Diagram S} {h : TailParameters}
  {a q K Y : ℝ}

/-- The centred score has one law at all output sites. -/
lemma tail_site (X : Diagram S) (s w c x : ℝ) (y : ℤ) :
    X.law.real {ω | x < |X.score 0 s w y ω - c|} =
      X.law.real {ω | x < |X.score 0 s w 0 ω - c|} := by
  have hm : MeasurableSet {z : ℝ | x < |z - c|} := measurableSet_lt measurable_const (by fun_prop)
  exact congrArg ENNReal.toReal ((X.score_law Speed.lineInput 0 s w y).measure_mem_eq hm)

/-- A power tail with one constant for all fractions. -/
theorem power_tail.{w} (b : ℝ) (hb : 1 ≤ b) (δ q : ℝ) (hδ : 0 < δ) (hq : 0 < q) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (S : Type w) [MeasurableSpace S] (X : Diagram S) (s u : ℝ) (y : ℤ),
      1 ≤ s → |u| ≤ b → ∀ x : ℝ, 0 < x →
        X.law.real {ω | x < |X.score 0 s u y ω - s * X.speed u|} ≤
          (D * s ^ ((1:ℝ)/2 + δ) / x) ^ q := by
  have hb0 := zero_le_one.trans hb
  obtain ⟨_,_,hF⟩ := uniformScore.{w} b hb0
  obtain ⟨B,hB,hdef⟩ := deficit_bounds.{w} b hb
  have hG : 1 ≤ stickyGain b := gain_pos hb0
  let G := 1+stickyGain b^2
  have hG' : 1 ≤ G := by unfold G; nlinarith
  have hL := logFactor_pos hδ
  refine ⟨max (8*G^2*(q+1)) (2*B*logFactor δ),
    le_trans (by nlinarith [one_le_pow₀ hG' (n := 2)]) (le_max_left _ _),?_⟩
  intro S _ X s u y hs hu x hx
  rw [tail_site]
  have hs0 := zero_le_one.trans hs
  have hR : 1 ≤ s^((1:ℝ)/2+δ) := Real.one_le_rpow hs (by positivity)
  have hR0 := zero_le_one.trans hR
  obtain ⟨h0,h1⟩ := hdef S X s u hu
  have hb2 : √(s*Real.log (2+s)) ≤ biasScale ⟨s,hs0⟩ :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (show s ≤ 1+s by linarith)
      (Real.log_nonneg (by linarith)))
  have hb3 : √(s*Real.log (2+s)) ≤ logFactor δ * s^((1:ℝ)/2+δ) :=
    hb2.trans (bias_long (t := ⟨s,hs0⟩) hδ hs)
  refine tail_shifted (m := X.mean s u) hq hG' hs hR ?_ (le_max_left _ _) (h0 hs0) ?_ ?_ hx
  · rw [← Real.rpow_natCast,← Real.rpow_mul hs0]
    simpa using Real.rpow_le_rpow_of_exponent_le hs
      (by push_cast; linarith : (1:ℝ) ≤ ((1:ℝ)/2+δ)*((2:ℕ):ℝ))
  · calc
      2*(s*X.speed u-X.mean s u) ≤ 2*(B*(logFactor δ * s^((1:ℝ)/2+δ))) := by
        have := (h1 hs).trans (mul_le_mul_of_nonneg_left hb3 hB.le)
        unfold deficit at this
        linarith
      _ = 2*B*logFactor δ * s^((1:ℝ)/2+δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hR0
  · exact fun r hr => two_regime hG hs0 hr
      fun θ hθ => ((hF S X).2.1 u hu).2.1 s θ hs0 hθ 0

/-- A larger constant is also allowed. -/
lemma usable_mono (hh : h.Valid) (hq : 0 < q) {k l : ℝ} (hk : k ∈ Usable X h a q) (hl : k ≤ l) :
    l ∈ Usable X h a q :=
  ⟨hk.1.trans hl,fun s hs w hw y x hx => (hk.2 s hs w hw y x hx).trans
    (ChordSaving.widen hh hw hs hx hq (zero_le_one.trans hk.1) hl)⟩

/-- Some constant is allowed, by the power tail and the regularization ζ. -/
lemma usable_exists (hh : h.Valid) (hq : 0 < q) {D : ℝ} (hD : 1 ≤ D)
    (ht : ∀ s w : ℝ, ∀ y : ℤ, 1 ≤ s → |w| < a → ∀ x : ℝ, 0 < x →
      X.law.real {ω | x < |X.score 0 s w y ω - s * X.speed w|} ≤
        (D * s ^ ((1:ℝ)/2 + h.δ) / x) ^ q) : (Usable X h a q).Nonempty := by
  have hz := hh.hζ
  refine ⟨D/h.ζ,(one_le_div hz).mpr (hh.hζ'.trans hD),fun s hs w hw y x hx => ?_⟩
  refine (ht s w y hs hw x hx).trans ?_
  have hs0 := zero_lt_one.trans_le hs
  refine Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right ?_ hx.le) hq.le
  have h1 : 1 ≤ (edgeDist a w)^(-h.τ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (edge_pos hw) (min_le_left _ _)
      (neg_nonpos.mpr hh.hτ.le)
  have h2 : 1 ≤ (max 1 (width X.speed a s w x))^h.ε :=
    Real.one_le_rpow (le_max_left _ _) hh.hε.le
  have h3 : h.ζ*s^((1:ℝ)/2+h.δ) ≤ durationFactor h s := by
    unfold durationFactor
    exact le_add_of_nonneg_left (Real.rpow_nonneg hs0.le _)
  have h4 : 0 ≤ durationFactor h s := le_trans (by positivity) h3
  rw [ChordSaving.envelope_eq]
  calc
    D*s^((1:ℝ)/2+h.δ) = D/h.ζ*(h.ζ*s^((1:ℝ)/2+h.δ)) := by field_simp
    _ ≤ D/h.ζ*durationFactor h s := by gcongr
    _ ≤ D/h.ζ*(durationFactor h s * (edgeDist a w)^(-h.τ) *
        (max 1 (width X.speed a s w x))^h.ε) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (le_mul_of_one_le_right h4 h1).trans
        (le_mul_of_one_le_right (mul_nonneg h4 (zero_le_one.trans h1)) h2)

/-- An allowed constant can be halved until the bound K for the early durations. -/
lemma usable_bounded (hh : h.Valid) (hq : 0 < q) (hK : 1 ≤ K)
    (early : ∀ s : ℝ, 1 ≤ s → s ≤ Y → ∀ w : ℝ, |w| < a → ∀ y : ℤ, ∀ x : ℝ, 0 < x →
      X.law.real {ω | x < |X.score 0 s w y ω - s * X.speed w|} ≤ (K/x)^q)
    (late : ∀ k ∈ Usable X h a q, ∀ s : ℝ, 1 ≤ s → Y ≤ s → ∀ w : ℝ, |w| < a → ∀ y : ℤ,
      ∀ x : ℝ, 0 < x → X.law.real {ω | x < |X.score 0 s w y ω - s * X.speed w|} ≤
        (envelope { h with K := k } X.speed a w s x/2/x)^q)
    (hn : (Usable X h a q).Nonempty) : K ∈ Usable X h a q := by
  have half (k : ℝ) (hk : k ∈ Usable X h a q) : max K (k/2) ∈ Usable X h a q := by
    have h₁ := hk.1
    refine ⟨hK.trans (le_max_left _ _),fun t ht w hw z x hx => ?_⟩
    rcases le_total t Y with hy|hy
    · refine (early t ht hy w hw z x hx).trans (le_trans ?_
        (ChordSaving.widen hh hw ht hx hq (zero_le_one.trans hK) (le_max_left _ _)))
      rw [ChordSaving.envelope_eq]
      exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (ChordSaving.factor_one hh hw ht)) hx.le) hq.le
    · refine (late k hk t ht hy w hw z x hx).trans (le_trans (le_of_eq ?_)
        (ChordSaving.widen hh hw ht hx hq (by positivity) (le_max_right _ _)))
      rw [ChordSaving.envelope_eq,ChordSaving.envelope_eq]
      ring_nf
  obtain ⟨k,hk⟩ := hn
  have hk0 := zero_le_one.trans hk.1
  have run : ∀ n : ℕ, max K (k/2^n) ∈ Usable X h a q := by
    intro n
    induction n with
    | zero => simpa using usable_mono hh hq hk (le_max_right K k)
    | succ n ih =>
        refine usable_mono hh hq (half _ ih) (max_le (le_max_left _ _) ?_)
        rw [div_le_iff₀ two_pos,max_mul_of_nonneg _ _ two_pos.le]
        refine max_le_max (by linarith) (le_of_eq ?_)
        rw [pow_succ]
        field_simp
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (k/K) (one_lt_two : (1:ℝ) < 2)
  have hle : k/2^n ≤ K := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ (zero_lt_one.trans_le hK)).mp hn
    linarith
  simpa [max_eq_left hle] using run n

end TetrominoDeposition.Mix
