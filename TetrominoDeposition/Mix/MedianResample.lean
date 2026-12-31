/-
Le Chen. `UniformResample` from `UniformRanges` and `UniformJoin`: any coupling on one piece,
and the translation of a piece. The library's couplings are used on the clocks of the model
space. Book, L:power-resample and L:power-translate.
-/
module

public import TetrominoDeposition.Mix.MedianClock
public import TetrominoDeposition.Mix.MedianBill

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

/-- The tests at one level on the clocks of the model space. -/
structure ClockTests (X : Diagram Film) (h : TailParameters) (a u T R A r q C J : ℝ) : Prop where
  grids : gridsHold X.law (X.physical T) (gear X) (a / X.d) (u / X.d) R C A
    (R^(-(12000:ℝ))*r^(-q)) (fun t => heightScale h X.speed a u (X.α * t) r / X.d)
    (fun t => widthScale h X.speed a u (X.α * t) r)
  bands : bandsHold X.law (X.physical T) (gear X) (u / X.d) R (widthScale h X.speed a u T r) C A
    (R^(-(12000:ℝ))*r^(-q)) (fun t => heightScale h X.speed a u (X.α * t) r / X.d)
  frame : ∀ s ∈ Icc (T/R) (2*T), RangeFrame h X.speed a u T R A r q s
    (widthScale h X.speed a u T r) (heightScale h X.speed a u s r)
  fresh : ∀ s ∈ Icc (T/R) (2*T), ∀ E, 0 ≤ E → E ≤ R^4*heightScale h X.speed a u s r →
    uniformLinks X.law (X.physical s) (gear X) (a / X.d) (u / X.d) (E / X.d)
      (J*A*heightScale h X.speed a u s r / X.d) (R^(-(12000:ℝ))*r^(-q))

/-- The joins of one piece at the tolerance J A Z, on the clocks. -/
lemma fresh_tests {X : Diagram Film} (hN : X.N = frames) (hB : X.B = flags) {J K ζ : ℝ} {H : ℝ}
    (hJ : 1 ≤ J) (hJA : J ≤ base H) (hH : 2040000 ≤ H) {a u r T : ℝ}
    (hz : 0 < ζ) (hz' : ζ ≤ 1) (hK : K ∈ Usable X (powers H K ζ) a (momentOrder H))
    (hu : Relevant (powers H K ζ) X.speed a u T r) (ha0 : 0 < a)
    (ht : RangeCutoff X.speed a (periodRatio H) T)
    (hj : ∀ h : TailParameters, h.Valid → h.τ+h.ε ≤ 1 → 1/8 ≤ piecePower h →
      h.K ∈ Usable X h a (momentOrder H) →
      ∀ t s w e E : ℝ, 0 ≤ t →
        |w| < a → T^(-3/1000 : ℝ) ≤ edgeDist a w →
        T^(89/100 : ℝ) ≤ s → s ≤ 3*T →
        T^(44/100 : ℝ) ≤ e → e ≤ T^(51/100 : ℝ) →
        0 ≤ E → E ≤ T^(51/100 : ℝ) → E ≤ T^(5/1000 : ℝ)*e →
        ∀ x y : ℤ, tiltLoss X.speed a s ((x:ℝ)-y) w ≤ E →
          X.law.real (unjoined X t s x y (bestValue X.speed a s ((x:ℝ)-y) - J*e)) ≤
              J*(J*(envelope h X.speed a w s e/e)*(1+E/e)^(h.τ+h.ε))^(momentOrder H) +
                T^(-10*momentOrder H)) :
    ∀ s ∈ Icc (T/periodRatio H) (2*T), ∀ E, 0 ≤ E →
      E ≤ (periodRatio H)^4*heightScale (powers H K ζ) X.speed a u s r →
      uniformLinks X.law (X.physical s) (gear X) (a / X.d) (u / X.d) (E / X.d)
        (J^2*base H*heightScale (powers H K ζ) X.speed a u s r / X.d)
        ((periodRatio H)^(-(12000:ℝ))*r^(-momentOrder H)) := by
  have hH' : 204000 ≤ H := by linarith
  obtain ⟨hv,-,hsym,-⟩ := sticky_speed X
  have he := fun y => (hsym y).1
  have hT0 : 0 ≤ T := zero_le_one.trans ht.time
  have hA2 := base_square (by linarith : 1 ≤ H)
  intro s hs E hE hE'
  have hf := window_frame (L:=s) hv he hH hK.1 hz hz' ht hu hs
  have ho := hf.ord
  have hs0 : 0 ≤ s := (div_nonneg hT0 (zero_le_one.trans ho.period)).trans hs.1
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hA0 := zero_lt_one.trans_le ho.big
  have hJ0 := zero_lt_one.trans_le hJ
  have hn := (numericalScales H K ζ hH' hK.1 hz hz' X.speed hv he a u T hu.1 ht.time ht.tiny
    r hu.2.2.1).2 hu
  obtain ⟨g₁,g₂,g₃,g₄,-,g₆,g₇⟩ := link_conditions hf hs.1 (hn.2.2.2 s hs).2.1 hE'
  let Z := heightScale (powers H K ζ) X.speed a u s r
  have hup : J * base H * Z ≤ T^((51:ℝ)/100) := by
    have h4 := (clock_powers hf.time ho.period hf.tiny hs.1).2
    have h5 : J * base H ≤ periodRatio H ^ 4 :=
      ((mul_le_mul_of_nonneg_right hJA hA0.le).trans hA2).trans
        (le_self_pow₀ ho.period (by decide))
    refine (mul_le_mul (h5.trans h4) (hn.2.2.2 s hs).2.1 hh.le (tp_pos hf.time 5).le).trans ?_
    change tp T 5 * tp T 502 ≤ _
    rw [tp_mul hf.time, tp]
    exact Real.rpow_le_rpow_of_exponent_le hf.time (by norm_num)
  have hlow : base H * Z ≤ J * base H * Z := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_pos hA0 hh).le hJ
  refine joins_uniform hN hB ha0.le hs0 fun x y hl => ?_
  have hP := hj (powers H K ζ) ho.valid ho.tau ho.piece hK 0 s u
    (J * base H * Z) E le_rfl hu.1 (g₁) g₂ g₃ (g₄.trans hlow) hup
    hE g₆ (g₇.trans (mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg hT0 _))) x y hl
  refine le_trans (measureReal_mono ?_) (hP.trans (join_bill hf hJ hJA hA2 hE hE'))
  intro ω hω
  refine mt ?_ hω
  rintro ⟨p,hp,hle⟩
  refine ⟨p,hp,le_trans ?_ hle⟩
  have : 0 ≤ J^2 * base H * Z := by positivity
  have e : J * (J * base H * Z) = J^2 * base H * Z := by ring
  rw [e]
  linarith

theorem clock_tests (hr : UniformRanges.{0}) (hj : UniformJoin.{0}) (b : ℝ) (hb : 1 ≤ b) :
    ∃ C J : ℝ, 1 ≤ C ∧ 1 ≤ J ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ X : Diagram Film, X.N = frames → X.B = flags → ∀ a : ℝ, Margin X b a →
        ∀ T : ℝ, T₀ ≤ T → ∀ K ζ : ℝ, 0 < ζ → ζ ≤ 1 →
          K ∈ Usable X (powers H K ζ) a (momentOrder H) →
          ∀ u r : ℝ, Relevant (powers H K ζ) X.speed a u T r →
            2 ≤ base H ∧ ClockTests X (powers H K ζ) a u T (periodRatio H) (base H) r
              (momentOrder H) C J := by
  obtain ⟨C,hC,H₁,hr⟩ := hr b hb
  obtain ⟨J,hJ,hj⟩ := hj b hb
  obtain ⟨H₂,big⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop.eventually (base_eventually J)).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2040000:ℝ)))
  refine ⟨C,J^2,hC,one_le_pow₀ hJ,max H₁ H₂,fun H hH => ?_⟩
  obtain ⟨T₁,hT₁,hr⟩ := hr H ((le_max_left _ _).trans hH)
  obtain ⟨hJA,hH⟩ := big H ((le_max_right _ _).trans hH)
  have hH' : 204000 ≤ (H:ℝ) := by linarith
  have hq : 8 ≤ momentOrder H := (moment_large (K:=1) (ζ:=1) hH').1
  obtain ⟨T₂,-,hj⟩ := hj (momentOrder H) hq
  obtain ⟨T₃,cut⟩ := eventually_atTop.mp
    (uniform_cutoff (1 + 8 * (Real.exp 1 + 1)) b (periodRatio H))
  refine ⟨max T₁ (max T₂ T₃),hT₁.trans (le_max_left _ _),?_⟩
  intro X hN hB a ha T hT K ζ hz hz' hK u r hu
  have h₁ := (le_max_left _ _).trans hT
  have h₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have h₃ := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT0 : 0 ≤ T := zero_le_one.trans (hT₁.trans h₁)
  obtain ⟨hv,-,hsym,h0⟩ := sticky_speed X
  have he := fun y => (hsym y).1
  obtain ⟨ha0,hrate⟩ := margin_rate (zero_lt_one.trans_le hb) ha
  have ht := cut T h₃ X.speed a h0 ha.2.1 hrate
  have hR := hr Film X a ha T h₁ K ζ hz hz' hK u r hu
  refine ⟨by linarith only [(base_multiple hH).2.1],?_,?_,
    fun s hs => window_frame (L:=s) hv he hH hK.1 hz hz' ht hu hs,?_⟩
  · exact film_grids (Z := fun t => heightScale (powers H K ζ) X.speed a u t r)
      (W := fun t => widthScale (powers H K ζ) X.speed a u t r) hN hB ha0.le hT0
      fun s hs => (hR s hs).2
  · exact film_bands (Z := fun t => heightScale (powers H K ζ) X.speed a u t r)
      (W := fun t => widthScale (powers H K ζ) X.speed a u t r) hN hB hT0
      fun s hs x => (hR s hs).1 0 x le_rfl
  · refine fresh_tests hN hB hJ hJA hH hz hz' hK hu ha0 ht ?_
    intro h h1 h2 h3 h4 t s w e E g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 x y g11
    exact (hj Film X a ha T h₂ h h1 h2 h3 h4 t s w e E g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
      x y g11).2

end TetrominoDeposition.Mix
