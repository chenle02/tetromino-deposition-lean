/-
Le Chen. Proof of L:power-range-tests: one strip of terminal
sites at one duration, with the budget of the dyadic induction. Durations are sticky, the
tests are those of the clocks. Book, Chapter 14, L:power-range-tests, Steps 1 and 2.
-/
module

public import TetrominoDeposition.Mix.MedianClock
public import TetrominoDeposition.Mix.SpeedSize
public import TetrominoDeposition.Cell.LongStrip
public import TetrominoDeposition.Cell.ShortStrip

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

section Numbers

variable {H : TailParameters} {q R A T r η ρ p e B C : ℝ}

/-- A constant C in the bound for many sites is paid by the factor C² in the tolerance. -/
lemma ratio_absorb (ho : RangeOrder H q R A) (hC : 1 ≤ C) (hp : 0 < p) (hr : 0 < r)
    (hη : 0 < η) (hρ : 0 < ρ) :
    C * stripRatio H A r η ρ (C^2*p) ≤ stripRatio H A r η ρ p := by
  have hC0 := zero_lt_one.trans_le hC
  have hA := zero_lt_one.trans_le ho.big
  have h1 : (C^2)^(H.ε-1) ≤ C⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC0.le, ← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le hC ?_
    push_cast
    linarith only [ho.valid.room,ho.valid.hδ]
  have h2 : C*(C^2)^(H.ε-1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 hC0.le
    rwa [mul_inv_cancel₀ hC0.ne'] at this
  unfold stripRatio
  rw [Real.mul_rpow (by positivity) hp.le]
  have h3 : 0 ≤ 40000000/A*r⁻¹*η^H.ε*ρ^((1:ℝ)/4-H.δ)*p^(H.ε-1) := by positivity
  linarith only [mul_le_mul_of_nonneg_left h2 h3]

lemma long_power (ho : RangeOrder H q R A) (hC : 1 ≤ C) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hη : 0 < η) (hη' : η ≤ 1) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (he : 0 < e) (hT : 1 ≤ T)
    (he' : C^2*p*e ≤ T) (hB : 1 ≤ B)
    (hu : 10000000*(B/(C^2*p*e)) ≤ stripRatio H A r η ρ (C^2*p)) :
    ((C*(B/(C^2*p*e)))^q+T^(-5*q))*p^2 ≤ 2*(R^(-(12032:ℝ))*r^(-q)*η*ρ^2) := by
  have hp0 := zero_lt_one.trans_le hp
  have hC0 := zero_lt_one.trans_le hC
  have hT0 := zero_lt_one.trans_le hT
  have hB0 := zero_lt_one.trans_le hB
  have hq : 0 ≤ q := by linarith only [ho.moment]
  have hx : 0 ≤ B/(C^2*p*e) := by positivity
  have h1 : C*(B/(C^2*p*e)) ≤ stripRatio H A r η ρ p := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
      (ratio_absorb ho hC hp0 (zero_lt_one.trans_le hr) hη hρ)
    linarith
  have h2 : T⁻¹ ≤ C*(B/(C^2*p*e)) := by
    rw [← one_div]
    exact (div_le_div₀ hB0.le hB (by positivity) he').trans (le_mul_of_one_le_left hx hC)
  have h3 := Real.rpow_le_rpow (by positivity) h2 hq
  rw [Real.inv_rpow hT0.le,← Real.rpow_neg hT0.le] at h3
  have h4 := (Real.rpow_le_rpow_of_exponent_le hT (by linarith : -5*q ≤ -q)).trans h3
  have h5 := (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) h1 hq)
    (sq_nonneg p)).trans (strip_power_bound ho hη hη' hρ hρ' hp hr)
  linarith only [h5,mul_le_mul_of_nonneg_right h4 (sq_nonneg p)]

end Numbers

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma clock_slab (t : Time) (l : ℝ) :
    X.slab (X.α * t) l = spanWindow t (X.physical l) := by
  rw [Diagram.slab, physical_back, move_initial]

/-- One output, on the clocks and in sticky units. -/
lemma clock_above (t : Time) {l : ℝ} (hl : 0 ≤ l) (w E : ℝ) (z : ℤ) (ω : S) :
    (X.physical l : ℝ) * gear X (w/X.d) + E/X.d <
        lineScore (X.N ω) (marks (X.B ω)) z (spanWindow t (X.physical l)) .output (w/X.d) ↔
      l * X.speed w + E < X.score (X.α * t) l w z ω := by
  rw [Diagram.score, clock_slab, gear_mul X hl, ← add_div, div_lt_iff₀ (unit_pos X)]
  constructor <;> intro h <;> linarith

lemma strip_event (t : Time) {l : ℝ} (hl : 0 ≤ l) (w J E Y : ℝ) :
    stripHigh X.N X.B (gear X) t (X.physical l) (w/X.d) J (E/X.d) Y =
      {ω | ∃ z : ℤ, (z:ℝ) ∈ Icc Y (Y+J) ∧ l * X.speed w + 56*E < X.score (X.α * t) l w z ω} := by
  ext ω
  refine exists_congr fun z => and_congr_right fun _ => ?_
  rw [← clock_above X t hl, mul_div_assoc]

/-- The two inputs of the tests at the time T: many sites for long durations, one site for all. -/
structure StickyLaw (H : TailParameters) (a T q C D : ℝ) : Prop where
  one : 1 ≤ C
  pos : 0 < D
  small : D ≤ tp T 1
  many : ∀ t l w e : ℝ, 0 ≤ t → |w| < a → tp T (-3) ≤ edgeDist a w → tp T 960 ≤ l → l ≤ 2*T →
    tp T 480 ≤ e → e ≤ tp T 510 → ∀ x : ℝ,
      X.law.real {ω | ∃ z : ℤ, (z:ℝ) ∈ Icc x (x + width X.speed a l w e) ∧
        l * X.speed w + C*e < X.score t l w z ω} ≤
          (C*(envelope H X.speed a w l e/e))^q + T^(-5*q)
  site : ∀ l w e : ℝ, 1 ≤ l → |w| < a → 0 < e →
    X.law.real {ω | e < |X.score 0 l w 0 ω - l * X.speed w|} ≤
      (D*longScale (1/1000) l/e)^(10000*q+2)

variable {X} {H : TailParameters} {a u T R A r q L D₀ h C D l w : ℝ}

lemma site_above (t e : ℝ) (z : ℤ) :
    X.law.real {ω | l * X.speed w + e < X.score t l w z ω} ≤
      X.law.real {ω | e < |X.score 0 l w 0 ω - l * X.speed w|} := by
  have hm : MeasurableSet {x : ℝ | e < |x - l * X.speed w|} :=
    measurableSet_lt measurable_const (by fun_prop)
  refine (measureReal_mono ?_).trans_eq
    (congrArg ENNReal.toReal ((X.score_law Speed.lineInput t l w z).measure_mem_eq hm))
  intro ω hω
  have : l * X.speed w + e < X.score t l w z ω := hω
  exact lt_of_lt_of_le (by linarith) (le_abs_self (X.score t l w z ω - l * X.speed w))

/-- All sites of a strip of width R⁸ D at one sticky duration l between 1 and L. -/
theorem clock_strips (hf : RangeFrame H X.speed a u T R A r q L D₀ h)
    (hS : StickyLaw X H a T q C D) (hw : rangeSlope X.speed a u L h R w)
    (h1 : 1 ≤ l) (h2 : l ≤ L) :
    stripBound X.law X.N X.B (gear X) (X.physical l) (w/X.d) (R^8*D₀)
      (C^3*pieceTolerance L (A*h) l/X.d) (stripBudget R r q*(l/L)^2) := by
  intro t Y p hp
  have ho := hf.ord
  have hd := unit_pos X
  have hC0 := zero_lt_one.trans_le hS.one
  have hl0 := zero_lt_one.trans_le h1
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hA := zero_lt_one.trans_le ho.big
  have hR := zero_lt_one.trans_le ho.period
  have hD := zero_lt_one.trans_le hf.bigD
  have hq : 8 ≤ q := by linarith only [ho.moment]
  set e := pieceTolerance L (A*h) l with he
  have he0 : 0 < e := tolerance_pos (mul_pos hA hh) hl0 (hl0.trans_le h2)
  have hCp : 1 ≤ C^2*p := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS.one) hp
  have hp0 := zero_lt_one.trans_le hp
  have hpp : p^2 ≤ (C^2*p)^2 :=
    pow_le_pow_left₀ hp0.le (le_mul_of_one_le_left hp0.le (one_le_pow₀ hS.one)) 2
  have ec : p*(C^3*e/X.d) = C*(C^2*p*e)/X.d := by ring
  rw [ec]
  have hb0 := budget_pos hR (zero_lt_one.trans_le hf.level) q
  by_cases hcase : l ≤ tp T 960 ∨ tp T 510 ≤ C^2*p*e
  · have hu := site_factor hf.time h1 h2 (hf.length.trans hf.ceiling) hf.height ho.big hCp
      hS.small he hcase
    have hU : 0 < D*longScale (1/1000) l/(C^2*p*e) := by
      have := hS.pos
      unfold longScale
      positivity
    have hsite (z : ℤ) : X.law.real (terminalHigh X.N X.B (gear X) t (X.physical l) (w/X.d)
        (C*(C^2*p*e)/X.d) z)*p^2 ≤ T^(-15*q) := by
      have h3 : X.law.real (terminalHigh X.N X.B (gear X) t (X.physical l) (w/X.d)
          (C*(C^2*p*e)/X.d) z) ≤ (D*longScale (1/1000) l/(C^2*p*e))^(10000*q+2) := by
        refine le_trans (measureReal_mono ?_)
          ((site_above (X.α*t) _ z).trans (hS.site l w _ h1 hw.1 (by positivity)))
        intro ω hω
        have := (clock_above X t hl0.le w _ z ω).mp hω
        have h4 : C^2*p*e ≤ C*(C^2*p*e) := le_mul_of_one_le_left (by positivity) hS.one
        change _ < _
        linarith
      refine (mul_le_mul h3 hpp (sq_nonneg p) (by positivity)).trans ?_
      exact site_cost hf.time hq hU hu.1 (by positivity) hu.2
    refine (single_strip (by positivity) (Real.rpow_nonneg (zero_le_one.trans hf.time) _)
      (by positivity) Y hsite).trans ?_
    refine (mul_le_mul_of_nonneg_right hf.strip
      (Real.rpow_nonneg (zero_le_one.trans hf.time) _)).trans ?_
    refine very_small_budget hf.time hf.level hf.levelHi hq hR hf.period h1 h2 ?_
    rw [← Real.rpow_two]
    exact (hf.length.trans hf.ceiling).trans
      (Real.rpow_le_rpow_of_exponent_le hf.time (by norm_num : (1002:ℝ)/1000 ≤ 2))
  obtain ⟨h3,h4⟩ := not_or.mp hcase
  have h3 := le_of_not_ge h3
  have h4 := le_of_not_ge h4
  have hv := hf.convex
  have hs := hf.even
  have h5 : tp T 480 ≤ e :=
    long_tolerance hf.time h3 h2 (hf.length.trans hf.ceiling) hf.height ho.big
  have h6 : e ≤ A*h := tolerance_le (mul_pos hA hh) hl0 h2
  obtain ⟨η,hη,hη',hw₁,hw₂⟩ := width_fraction ho hv hs hw hh hf.widthLo hl0 h2
    (hf.minSite.trans h5) h6
  have h7 := le_mul_of_one_le_left he0.le hCp
  have hD1 := (one_le_div ((abs_nonneg w).trans_lt hw.1)).mpr (hf.minSite.trans h5)
  have h8 := strip_envelope ho hf.slope hw hη hl0 h2
    (hD1.trans (width_lower hv hs hw.1 hl0 he0)) hf.widthLo hw₂
  have h9 := strip_ratio hv hs ho hw.1 h1 h2 hη hCp hh hf.level he hf.equation h8
  have h10 := (envelope_controlled ho.valid hv hs hw.1 h1).lower _ (he0.trans_le h7)
  have h11 : C^2*p*e ≤ T := h4.trans ((Real.rpow_le_rpow_of_exponent_le hf.time
    (by norm_num : (510:ℝ)/1000 ≤ 1)).trans_eq (Real.rpow_one T))
  have hL0 := hl0.trans_le h2
  have h12 := long_power ho hS.one hp hf.level hη hη' (div_pos hl0 hL0)
    ((div_le_one hL0).mpr h2) he0 hf.time h11 h10 h9
  have h13 := hw₁.trans (width_mono hv hs hw.1 hl0 he0 le_rfl h7)
  have hw0 := zero_lt_one.trans_le hf.widthLo
  have hr0 := zero_lt_one.trans_le hf.level
  refine le_trans (tile_strip (by positivity) ((mul_pos hη hw0).trans_le h13)
    (by positivity : 0 ≤ 2*(R^(-(12032:ℝ))*r^(-q)*η*(l/L)^2)) Y ?_)
    (strip_total hη hη' ho.ratio hr0 hw0 hf.width h13 q _)
  intro Y'
  refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg p)).trans h12
  rw [strip_event X t hl0.le]
  refine (measureReal_mono ?_).trans (hS.many (X.α*t) l w _ (mul_nonneg X.pos.le t.coe_nonneg)
    hw.1 (hf.edge hw) h3 (h2.trans hf.length) (h5.trans h7) h4 Y')
  rintro ω ⟨z,hz,hz'⟩
  refine ⟨z,hz,lt_of_le_of_lt ?_ hz'⟩
  have : 0 < C*(C^2*p*e) := by positivity
  linarith

end TetrominoDeposition.Mix
