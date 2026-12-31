/-
Le Chen. The two couplings of L:power-resample and L:power-translate from the tests on the
clocks, and `UniformResample` from `UniformRanges` and `UniformJoin`.
-/
module

public import TetrominoDeposition.Mix.MedianResample

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

universe v

variable {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {X : Diagram Film} (hN : X.N = frames) (hB : X.B = flags)
  {h : TailParameters} {a u T R A r q C J : ℝ}
include hN hB

lemma piece_change (hc : ClockTests X h a u T R A r q C J) (hT : 0 ≤ T) (hA : 2 ≤ A)
    (hJ : 1 ≤ J) {s : ℝ} (hs : T/R ≤ s) {i j : ℕ} (hi : i < j) (hj : (j:ℝ) * s = T)
    {U V : S → Counts × Marks} {f g : S → Film}
    (hf : MeasurePreserving f P X.law) (hg : MeasurePreserving g P X.law)
    (hf' : ∀ᵐ ω ∂P, tape (f ω) = U ω) (hg' : ∀ᵐ ω ∂P, tape (g ω) = V ω)
    (he : ∀ᵐ ω ∂P, SameBeyond (X.physical T) ((i:Time) * X.physical s) (X.physical s)
      (U ω) (V ω)) :
    P.real {ω | (2*C+110*J)*A*heightScale h X.speed a u s r <
      |zeroScore X T u (U ω) - zeroScore X T u (V ω)|} ≤ R^(-(11000:ℝ))*r^(-q) := by
  have hd := unit_pos X
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hs0 : 0 ≤ s := by
    by_contra! hn
    nlinarith
  have hsT : s ≤ 2*T := by nlinarith
  have hw : s ∈ Icc (T/R) (2*T) := ⟨hs,hsT⟩
  have hfr := hc.frame s hw
  have ho := hfr.ord
  have hh := (tp_pos hfr.time _).trans_le hfr.height
  have hr := zero_lt_one.trans_le hfr.level
  have hR := zero_lt_one.trans_le ho.period
  have hjp : (j:Time) * X.physical s = X.physical T := by rw [physical_mul X j hs0, hj]
  have ht := add_tsub_cancel_of_le (grid_duration hi hjp).2
  have hm := film_clocks hN hB
  have hsc : (X.physical s:ℝ) ∈ Icc ((X.physical T:ℝ)/R) (2*(X.physical T:ℝ)) := by
    rw [physical_cast X hs0, physical_cast X hT, div_right_comm, ← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right hs X.pos.le,div_le_div_of_nonneg_right hsT X.pos.le⟩
  have hp := cost_choice hm hc.grids hsc hi rfl hjp ht
  simp only [back_physical X hs0, ← mul_div_assoc] at hp
  have hl := hc.fresh s hw _ (by positivity) le_rfl
  have hb := refresh_bound hm ht hl (by positivity) hp
  have hu := lift_coupling hm ht hb hf hg hf' hg' he
  rw [← within_score]
  refine (hu.relax (absorb_period ho.ratio (by positivity)
    (by norm_num) (by norm_num))).mp ?_
  refine Eventually.of_forall fun ω hω => ?_
  have e : zeroScore X T u (U ω) - zeroScore X T u (V ω) =
      X.d * (recordScore (X.physical T) (u / X.d) (U ω) -
        recordScore (X.physical T) (u / X.d) (V ω)) := by
    simp only [zeroScore, Units.record]
    ring
  rw [e, abs_mul, abs_of_pos hd]
  refine (mul_le_mul_of_nonneg_left hω hd.le).trans ?_
  have h1 : 0 < J * A * heightScale h X.speed a u s r := by positivity
  have h2 : X.d * (2 * (C * A * heightScale h X.speed a u s r / X.d +
      54 * (J * A * heightScale h X.speed a u s r / X.d))) =
      2 * (C * A * heightScale h X.speed a u s r +
        54 * (J * A * heightScale h X.speed a u s r)) := by
    field_simp
  rw [h2]
  linarith

lemma piece_moved (hc : ClockTests X h a u T R A r q C J) (hT : 0 ≤ T) (ha : 0 ≤ a) (hR0 : 0 ≤ R)
    (hA : 2 ≤ A) (hC : 1 ≤ C) (hJ : 1 ≤ J) (hδ : h.δ ≤ 1/10000)
    {D : S → Counts × Marks} {f : S → Film}
    (hf : MeasurePreserving f P X.law) (hf' : ∀ᵐ ω ∂P, tape (f ω) = D ω)
    {t s l e : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t + s ≤ T) (hl : T/R ≤ l)
    (hl' : l * A^2000 ≤ T) (he : e = l * A^800) {k : ℤ}
    (hk : |(k:ℝ)| ≤ A^300 * (⌈widthScale h X.speed a u l r⌉₊:ℝ)) :
    let F := zeroScore X T u ∘ D
    let G := zeroScore X T u ∘ slideRecord (X.physical t) (X.physical s) k ∘ D
    let Q := P.prod (P.prod P)
    IdentDistrib G F P P ∧
      ∃ F' : S × S × S → ℝ, IdentDistrib F' F Q P ∧
        Q.real {ω | F' ω + (2*C+110*J)*A*heightScale h X.speed a u e r <
          max (F ω.1) (G ω.1)} ≤ R^(-(10500:ℝ))*r^(-q) := by
  intro F G Q
  have hd := unit_pos X
  have hl0 : 0 ≤ l := (div_nonneg hT hR0).trans hl
  have he0 : 0 ≤ e := by rw [he]; positivity
  obtain ⟨g₁,g₂,g₃⟩ := move_times (X:=T) (u:=⟨l,hl0⟩) (d:=⟨e,he0⟩) hA hl hl' he
  have hb := hc.frame l g₁
  have hg := hc.frame e g₂
  have ho := hg.ord
  have hh := (tp_pos hg.time _).trans_le hg.height
  have hr := zero_lt_one.trans_le hg.level
  have hR := zero_lt_one.trans_le ho.period
  have hw := gap_room hg.convex hg.even ho.valid hg.slope hg.level hA hb.duration he hδ hb.widthLo
  obtain ⟨m,h₀,h₄,h₅⟩ := gap_integer hg.convex hg.even hg.slope hg.duration hh hw hk
  have cl (x : ℝ) (hx : tiltLoss X.speed a e x u ≤ heightScale h X.speed a u e r) :
      tiltLoss (gear X) (a / X.d) (X.physical e) x (u / X.d) ≤
        heightScale h X.speed a u e r / X.d := by
    rw [gear_loss X ha he0]
    exact div_le_div_of_nonneg_right hx hd.le
  have h₆ := hc.fresh e g₂ _ hh.le (le_mul_of_one_le_left hh.le (one_le_pow₀ ho.period))
  have hm := film_clocks hN hB
  have hee : ((X.physical e + X.physical e : Time):ℝ) = (e+e) / X.α := by
    rw [NNReal.coe_add, physical_cast X he0, ← add_div]
  have h₇ := cost_trim (d := X.physical e) hm hc.grids
    (by simp only [back_physical X hT]; exact hc.bands) ho.ratio
    (by simp only [back_physical X hT]; exact hg.bigD)
    (by
      rw [hee, physical_cast X hT, div_right_comm]
      exact ⟨div_le_div_of_nonneg_right g₃.1 X.pos.le,div_le_div_of_nonneg_right g₃.2 X.pos.le⟩)
  rw [hee, mul_div_cancel₀ _ (show (X.α:ℝ) ≠ 0 from X.pos.ne')] at h₇
  have hts' : X.physical t + X.physical s ≤ X.physical T := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add, physical_cast X ht, physical_cast X hs,
      physical_cast X hT, ← add_div]
    exact div_le_div_of_nonneg_right hts X.pos.le
  have h₈ := compare_extension hm (add_tsub_cancel_of_le hts') h₆ (by positivity)
    (cl _ h₀) (cl _ h₄) (cl _ h₅) h₇
  have h₉ := double_scale hg.convex hg.even ho.valid hg.slope hg.level hg.duration
  have hcost : X.d * (2*(heightScale h X.speed a u e r / X.d +
        54*(J*A*heightScale h X.speed a u e r / X.d)) +
      C*A*(heightScale h X.speed a u (e+e) r / X.d)) ≤
      (2*C+110*J)*A*heightScale h X.speed a u e r := by
    have e1 : X.d * (2*(heightScale h X.speed a u e r / X.d +
          54*(J*A*heightScale h X.speed a u e r / X.d)) +
        C*A*(heightScale h X.speed a u (e+e) r / X.d)) =
        2*(heightScale h X.speed a u e r + 54*(J*A*heightScale h X.speed a u e r)) +
          C*A*heightScale h X.speed a u (e+e) r := by field_simp
    rw [e1]
    have h1 := mul_le_mul_of_nonneg_left h₉ (by positivity : 0 ≤ C*A)
    have h2 : heightScale h X.speed a u e r ≤ J*A*heightScale h X.speed a u e r :=
      le_mul_of_one_le_left hh.le (by nlinarith)
    linarith
  obtain ⟨p₁,F',p₂,p₃⟩ := lift_translation (m:=m) hm hf hf'
    (h₈.relax (absorb_period (L:=-10500) ho.ratio (by positivity) (by norm_num) (by norm_num)))
  have haff : Measurable fun x : ℝ => X.d * x - X.α * X.drift * X.physical T := by fun_prop
  refine ⟨p₁.comp haff,_,p₂.comp haff,(measureReal_mono ?_).trans p₃⟩
  intro ω hω
  let c := 2*(heightScale h X.speed a u e r / X.d +
    54*(J*A*heightScale h X.speed a u e r / X.d)) + C*A*(heightScale h X.speed a u (e+e) r / X.d)
  let κ := X.α * X.drift * X.physical T
  let x₁ := recordScore (X.physical T) (u / X.d) (D ω.1)
  let x₂ := recordScore (X.physical T) (u / X.d)
    (slideRecord (X.physical t) (X.physical s) k (D ω.1))
  change X.d * F' ω - κ + (2*C+110*J)*A*heightScale h X.speed a u e r <
    max (X.d * x₁ - κ) (X.d * x₂ - κ) at hω
  change F' ω + c < max x₁ x₂
  change X.d * c ≤ _ at hcost
  rw [lt_max_iff] at hω ⊢
  refine hω.imp (fun hx => ?_) (fun hx => ?_) <;>
    exact lt_of_mul_lt_mul_left (by rw [mul_add]; linarith only [hx,hcost]) hd.le

omit hN hB in
theorem resample_of_ranges (hr : UniformRanges.{0}) (hj : UniformJoin.{0}) :
    UniformResample.{v} := by
  intro b hb
  obtain ⟨C,J,hC,hJ,H₀,ht⟩ := clock_tests hr hj b hb
  obtain ⟨H₁,big⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2040000:ℝ))
  refine ⟨2*C+110*J,by linarith,max H₀ H₁,fun H hH => ?_⟩
  obtain ⟨T₀,hT₀,ht⟩ := ht H ((le_max_left _ _).trans hH)
  have hH := big H ((le_max_right _ _).trans hH)
  refine ⟨T₀,hT₀,?_⟩
  intro S _ X a ha T hT K ζ hz hz' A R q h hK u r hu Z W π F
  have hT0 : 0 ≤ T := zero_le_one.trans (hT₀.trans hT)
  obtain ⟨ρ,hp,hm,f,hf,hf'⟩ := build_model X.clocks
  let Y : Diagram Film := ⟨X.α,X.pos,ρ,hp,frames,flags,hm⟩
  have hYv : Y.speed = X.speed := by
    funext w
    change velocity ρ frames (marks ∘ flags) (w / X.d) / X.d - X.drift = _
    rw [← velocity_model X.clocks hm]
    rfl
  have hYs (s w : ℝ) (y : ℤ) : IdentDistrib (X.score 0 s w y) (Y.score 0 s w y) X.law Y.law := by
    rw [score_zero, score_zero]
    exact (gain_equiv X.clocks hm (X.physical s) (w / X.d) y).comp
      (u := fun x : ℝ => X.d * x - X.drift * s) (by fun_prop)
  obtain ⟨h2,hc⟩ := ht Y rfl rfl a ((margin_copy hYv).mp ha) T hT K ζ hz hz'
    (usable_copy hYv hYs hK) u r (by rw [hYv]; exact hu)
  have hR0 : 0 ≤ periodRatio H := by unfold periodRatio base; positivity
  have ha0 := (margin_rate (zero_lt_one.trans_le hb) ha).1.le
  constructor
  · intro s hs i j hi hj N' B' hc' D' he
    obtain ⟨g,hg,hg'⟩ := onto_model hc' hm
    have := piece_change (X := Y) rfl rfl hc hT0 h2 hJ hs hi hj hf hg hf' hg' he
    rw [hYv] at this
    exact this
  · intro t s l e ht hs hts hl hl' he k hk
    have := piece_moved (X := Y) rfl rfl hc hT0 ha0 hR0 h2 hC hJ (delta_small (by linarith))
      hf hf' ht hs hts hl hl' he (k := k) (by rw [hYv]; exact hk)
    rw [hYv] at this
    exact this

end TetrominoDeposition.Mix
