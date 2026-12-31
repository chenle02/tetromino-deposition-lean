/-
Le Chen. T:goe-flat by the short route: the lattice strip passes to every limit,
for the outputs in a cell and for the inputs in a cell.
-/
module

public import TetrominoDeposition.Goe.GeoEstimateTarget
public import TetrominoDeposition.Goe.GeoSites
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal Topology

namespace TetrominoDeposition.Goe
namespace Geo

/-! ### Units -/

lemma ell_lt_one : ell < 1 := by
  have h : sigma ^ 3 = 24 := cube (by norm_num)
  have h₀ := sigma_pos
  have h₁ : sigma < 3 := by
    by_contra hn
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (not_lt.1 hn) 3]
  unfold ell
  nlinarith

/-- At a dyadic duration the number of levels is exact at all large scales. -/
lemma levels_exact {h : ℝ} (dy : IsDyadic h) :
    ∀ᶠ m in atTop, (levels h m : ℝ) = h * scale m := by
  obtain ⟨M, j, rfl⟩ := dy
  filter_upwards [eventually_ge_atTop j] with m hm
  have e : (M : ℝ) / 2 ^ j * scale m = ((M * (3 * 2 ^ (m - j)) : ℕ) : ℝ) := by
    have : (2 : ℝ) ^ m = 2 ^ (m - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hm]
    unfold scale
    push_cast
    rw [this]
    field_simp
  rw [levels, e, Nat.floor_natCast]

/-- The strip at one pair of real sites. -/
def Within (c C h u v x y : ℝ) : Prop :=
  -(C * ((y - x) ^ 2 / h)) - C * h ^ (1 / 3 : ℝ) * u ≤ v ∧
    v ≤ -(c * ((y - x) ^ 2 / h)) + C * h ^ (1 / 3 : ℝ) * u

/-- The strip of the lattice in the units of the limit. -/
lemma strip_units {w : Weights} {c C h u : ℝ} (h₀ : 0 < h) {m : ℕ} {i j : ℤ}
    (hL : (levels h m : ℝ) = h * scale m) (H : InStrip c C u w i 0 (levels h m) j) :
    -(C * ell ^ 2 / sigma * ((site (scale m) (levels h m) j - site (scale m) 0 i) ^ 2 / h)) -
        C / sigma * h ^ (1 / 3 : ℝ) * u ≤ scaled (scale m) w (levels h m) i j ∧
      scaled (scale m) w (levels h m) i j ≤
        -(c * ell ^ 2 / sigma * ((site (scale m) (levels h m) j - site (scale m) 0 i) ^ 2 / h)) +
          C / sigma * h ^ (1 / 3 : ℝ) * u := by
  have n₀ : (0 : ℝ) < scale m := by exact_mod_cast scale_pos m
  have l₀ := ell_pos
  have σ₀ := sigma_pos
  set s : ℝ := h ^ (1 / 3 : ℝ) with hs
  set a : ℝ := (scale m : ℝ) ^ (1 / 3 : ℝ) with ha
  have s₀ : 0 < s := by positivity
  have a₀ : 0 < a := by positivity
  have s₃ : s ^ 3 = h := cube h₀.le
  have L₁ : (levels h m : ℝ) ^ (1 / 3 : ℝ) = s * a := by rw [hL, Real.mul_rpow h₀.le n₀.le]
  have L₂ : (levels h m : ℝ) ^ (2 / 3 : ℝ) = s ^ 2 * a ^ 2 := by
    rw [← square (by positivity), L₁, mul_pow]
  have n₂ : (scale m : ℝ) ^ (2 / 3 : ℝ) = a ^ 2 := (square n₀.le).symm
  set d : ℝ := site (scale m) (levels h m) j - site (scale m) 0 i with hd
  have e : offset i (levels h m) j = d * ell / s ^ 2 := by
    rw [hd, offset, site, site, L₂, n₂]
    push_cast
    field_simp
    ring
  have q (c : ℝ) : c * offset i (levels h m) j ^ 2 * (s * a) =
      c * ell ^ 2 / sigma * (d ^ 2 / h) * (sigma * a) := by
    rw [e, ← s₃]; field_simp
  have t : C * u * (s * a) = C / sigma * s * u * (sigma * a) := by field_simp
  have v : centred w i 0 (levels h m) j =
      scaled (scale m) w (levels h m) i j * (sigma * a) := by
    rw [scaled, div_mul_cancel₀ _ (by positivity)]
  obtain ⟨k₁, k₂⟩ := H
  rw [L₁, v] at k₁ k₂
  have p : 0 < sigma * a := by positivity
  constructor
  · refine le_of_mul_le_mul_right ?_ p
    linarith [q C]
  · refine le_of_mul_le_mul_right ?_ p
    linarith [q c]

/-! ### From finitely many points to an open set -/

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure T}
  [IsProbabilityMeasure μ] {w : T → Weights} {φ : ℕ → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k : ℝ → Ω → ℝ → ℝ → ℝ}

/-- The label at level zero next to x. -/
def startAt (x : ℝ) (m : ℕ) : ℤ := ⌊x * unit m⌋

/-- The label at the last level next to y. -/
def endAt (h y : ℝ) (m : ℕ) : ℤ := ⌊y * unit m + levels h m / 3⌋

lemma floor_near (t : ℝ) : |(⌊t⌋ : ℝ) - t| ≤ 1 := by
  rw [abs_sub_comm, Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg t)]
  exact (Int.fract_lt_one t).le

lemma startAt_tendsto (hφ : StrictMono φ) (x : ℝ) :
    Tendsto (fun m => site (scale (φ m)) 0 (startAt x (φ m))) atTop (𝓝 x) :=
  site_tendsto hφ (l := fun _ => 0) (C := 1) fun m => by
    simpa [startAt] using floor_near (x * unit (φ m))

lemma endAt_tendsto (hφ : StrictMono φ) (h y : ℝ) :
    Tendsto (fun m => site (scale (φ m)) (levels h (φ m)) (endAt h y (φ m))) atTop (𝓝 y) :=
  site_tendsto hφ (l := fun m => (levels h (φ m) : ℤ)) (C := 1) fun m => by
    simpa [endAt] using floor_near (y * unit (φ m) + levels h (φ m) / 3)

/-- Near fixed points the end is reachable from the start at all large scales. -/
lemma reach_eventually (hφ : StrictMono φ) {h : ℝ} (h₀ : 0 < h) (h₁ : h ≤ 1) (x y : ℝ) :
    ∀ᶠ m in atTop, Reach (startAt x (φ m)) (levels h (φ m)) (endAt h y (φ m)) := by
  set κ : ℝ := (h / 2) ^ (1 / 3 : ℝ) with hκ
  have κ₀ : 0 < κ := by positivity
  have l₀ := ell_pos
  set D : ℝ := |y - x| * ell + 2 with hD
  have D₀ : 0 < D := by positivity
  filter_upwards [hφ.tendsto_atTop.eventually (level_bounds h₀ h₁),
    (root_tendsto.comp hφ.tendsto_atTop).eventually_ge_atTop (max 1 (3 * D / κ ^ 3))] with m hm ha
  obtain ⟨-, la, -⟩ := hm
  set a : ℝ := (scale (φ m) : ℝ) ^ (1 / 3 : ℝ) with haD
  change max 1 (3 * D / κ ^ 3) ≤ a at ha
  have a₁ : 1 ≤ a := (le_max_left _ _).trans ha
  have a₂ : 3 * D ≤ κ ^ 3 * a := by
    have := (le_max_right _ _).trans ha
    rwa [div_le_iff₀' (by positivity)] at this
  have um : unit (φ m) = ell * a ^ 2 := by rw [unit, haD, square (by positivity)]
  have big : 3 * (D * a ^ 2) ≤ levels h (φ m) := by
    rw [← cube (Nat.cast_nonneg (levels h (φ m)) : (0 : ℝ) ≤ _)]
    calc 3 * (D * a ^ 2) = 3 * D * a ^ 2 := by ring
      _ ≤ κ ^ 3 * a * a ^ 2 := by gcongr
      _ = (κ * a) ^ 3 := by ring
      _ ≤ _ := by gcongr
  have e₁ := abs_le.1 (floor_near (x * unit (φ m)))
  have e₂ := abs_le.1 (floor_near (y * unit (φ m) + levels h (φ m) / 3))
  have e₃ : |(y - x) * unit (φ m)| + 2 ≤ D * a ^ 2 := by
    rw [abs_mul, abs_of_pos (unit_pos _), um, hD]
    nlinarith
  have e₄ := abs_le.1 (le_refl |(y - x) * unit (φ m)|)
  constructor
  · have : (startAt x (φ m) : ℝ) ≤ endAt h y (φ m) := by unfold startAt endAt; linarith
    exact_mod_cast this
  · have : (endAt h y (φ m) : ℝ) ≤ startAt x (φ m) + levels h (φ m) := by
      unfold startAt endAt; linarith
    exact_mod_cast this

/-- The constants of the limit. -/
def lowC (c : ℝ) : ℝ := c * ell ^ 2 / sigma
def upC (C : ℝ) : ℝ := C * ell ^ 2 / sigma + C / sigma + 1

lemma GeoLimit.finite_strip (H : GeoLimit μ w φ P k) (hw : FairWeights μ w) {h : ℝ}
    (dy : IsDyadic h) (h₀ : 0 < h) (h₁ : h ≤ 1) {c C u : ℝ} (C₀ : 0 < C) (hu : 1 ≤ u)
    {B : ℝ≥0∞} (S : Finset (ℝ × ℝ))
    (hB : ∀ᶠ m in atTop, μ {τ | ¬ ∀ p ∈ S, Reach (startAt p.1 (φ m)) (levels h (φ m))
      (endAt h p.2 (φ m)) → InStrip c C u (w τ) (startAt p.1 (φ m)) 0 (levels h (φ m))
        (endAt h p.2 (φ m))} ≤ B) :
    P {ω | ∃ p ∈ S, ¬ Within (lowC c) (upC C) h u (k h ω p.1 p.2) p.1 p.2} ≤ B := by
  have σ₀ := sigma_pos
  have l₀ := ell_pos
  have lim := H.sites hw dy h₀ h₁ (x := fun a : S => a.1.1) (y := fun a : S => a.1.2)
    (fun a => startAt_tendsto H.mono a.1.1) (fun a => endAt_tendsto H.mono h a.1.2)
  let G : Set (S → ℝ) := {v | ∀ a : S, Within (lowC c) (upC C) h u (v a) a.1.1 a.1.2}
  have cG : IsClosed G := by
    have : G = ⋂ a : S, {v | Within (lowC c) (upC C) h u (v a) a.1.1 a.1.2} := by
      ext; simp [G]
    rw [this]
    exact isClosed_iInter fun a => (isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_le (continuous_apply a) continuous_const)
  have key := ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim.tendsto cG.isOpen_compl
  have mk : Measurable fun ω (a : S) => k h ω a.1.1 a.1.2 := Measurable.of_eval fun a =>
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp (H.measurable h h₀))
  have e : P {ω | ∃ p ∈ S, ¬ Within (lowC c) (upC C) h u (k h ω p.1 p.2) p.1 p.2} =
      (P.map fun ω (a : S) => k h ω a.1.1 a.1.2) Gᶜ := by
    rw [Measure.map_apply mk cG.isOpen_compl.measurableSet]
    congr 1
    ext ω
    simp [G]
  rw [e]
  refine key.trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
  have slack : 0 < h ^ (1 / 3 : ℝ) * u := by positivity
  have near : ∀ᶠ m in atTop, ∀ a : S,
      Reach (startAt a.1.1 (φ m)) (levels h (φ m)) (endAt h a.1.2 (φ m)) ∧
      |C * ell ^ 2 / sigma * ((site (scale (φ m)) (levels h (φ m)) (endAt h a.1.2 (φ m)) -
        site (scale (φ m)) 0 (startAt a.1.1 (φ m))) ^ 2 / h) -
          C * ell ^ 2 / sigma * ((a.1.2 - a.1.1) ^ 2 / h)| < h ^ (1 / 3 : ℝ) * u ∧
      |c * ell ^ 2 / sigma * ((site (scale (φ m)) (levels h (φ m)) (endAt h a.1.2 (φ m)) -
        site (scale (φ m)) 0 (startAt a.1.1 (φ m))) ^ 2 / h) -
          c * ell ^ 2 / sigma * ((a.1.2 - a.1.1) ^ 2 / h)| < h ^ (1 / 3 : ℝ) * u := by
    refine eventually_all.2 fun a => ?_
    have d := (((endAt_tendsto H.mono h a.1.2).sub
      (startAt_tendsto H.mono a.1.1)).pow 2).div_const h
    have ev (c : ℝ) := ((d.const_mul c).sub_const (c * ((a.1.2 - a.1.1) ^ 2 / h))).abs
    refine (reach_eventually H.mono h₀ h₁ a.1.1 a.1.2).and (.and ?_ ?_)
    · have := ev (C * ell ^ 2 / sigma)
      rw [sub_self, abs_zero] at this
      exact this.eventually_lt_const slack
    · have := ev (c * ell ^ 2 / sigma)
      rw [sub_self, abs_zero] at this
      exact this.eventually_lt_const slack
  filter_upwards [hB, near, H.mono.tendsto_atTop.eventually (levels_exact dy)] with m m₁ m₂ m₃
  refine le_trans ?_ m₁
  change (μ.map _) Gᶜ ≤ _
  rw [Measure.map_apply_of_aemeasurable (lim.forall_aemeasurable m) cG.isOpen_compl.measurableSet]
  refine measure_mono fun τ hτ hn => hτ fun a => ?_
  obtain ⟨r, d₁, d₂⟩ := m₂ a
  obtain ⟨k₁, k₂⟩ := strip_units h₀ m₃ (hn a.1 a.2 r)
  have d₁ := abs_lt.1 d₁
  have d₂ := abs_lt.1 d₂
  have q₀ : 0 ≤ (a.1.2 - a.1.1) ^ 2 / h := by positivity
  have x₁ : 0 ≤ C / sigma * ((a.1.2 - a.1.1) ^ 2 / h) := by positivity
  have x₂ : 0 ≤ C * ell ^ 2 / sigma * (h ^ (1 / 3 : ℝ) * u) := by positivity
  unfold Within lowC upC
  constructor <;> nlinarith

/-- From finitely many points to all points of an open set, by continuity. -/
lemma GeoLimit.open_strip (H : GeoLimit μ w φ P k) (hw : FairWeights μ w) {h : ℝ}
    (dy : IsDyadic h) (h₀ : 0 < h) (h₁ : h ≤ 1) {c C u : ℝ} (C₀ : 0 < C) (hu : 1 ≤ u)
    {B : ℝ≥0∞} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hB : ∀ S : Finset (ℝ × ℝ), ↑S ⊆ O →
      ∀ᶠ m in atTop, μ {τ | ¬ ∀ p ∈ S, Reach (startAt p.1 (φ m)) (levels h (φ m))
        (endAt h p.2 (φ m)) → InStrip c C u (w τ) (startAt p.1 (φ m)) 0 (levels h (φ m))
          (endAt h p.2 (φ m))} ≤ B) :
    P {ω | ∃ p ∈ O, ¬ Within (lowC c) (upC C) h u (k h ω p.1 p.2) p.1 p.2} ≤ B := by
  classical
  let f := TopologicalSpace.denseSeq (ℝ × ℝ)
  let S (N : ℕ) : Finset (ℝ × ℝ) := ((Finset.range N).image f).filter (· ∈ O)
  let A (N : ℕ) : Set Ω := {ω | ∃ p ∈ S N, ¬ Within (lowC c) (upC C) h u (k h ω p.1 p.2) p.1 p.2}
  have mono : Monotone A := fun N M h ω ⟨p, hp, hn⟩ => by
    refine ⟨p, ?_, hn⟩
    simp only [S, Finset.mem_filter] at hp ⊢
    exact ⟨Finset.image_subset_image (Finset.range_mono h) hp.1, hp.2⟩
  have sub : {ω | ∃ p ∈ O, ¬ Within (lowC c) (upC C) h u (k h ω p.1 p.2) p.1 p.2} ⊆ ⋃ N, A N := by
    rintro ω ⟨p, hp, hn⟩
    have ck : Continuous fun p : ℝ × ℝ => k h ω p.1 p.2 := H.continuous h h₀ ω
    have cl : IsClosed {p : ℝ × ℝ | Within (lowC c) (upC C) h u (k h ω p.1 p.2) p.1 p.2} :=
      (isClosed_le (by fun_prop) ck).inter (isClosed_le ck (by fun_prop))
    obtain ⟨q, ⟨q₁, q₂⟩, N, rfl⟩ :=
      (TopologicalSpace.denseRange_denseSeq (ℝ × ℝ)).inter_open_nonempty
      _ (hO.inter cl.isOpen_compl) ⟨p, hp, hn⟩
    refine mem_iUnion.2 ⟨N + 1, _, ?_, q₂⟩
    simp only [S, Finset.mem_filter]
    exact ⟨Finset.mem_image_of_mem _ (Finset.self_mem_range_succ N), q₁⟩
  refine (measure_mono sub).trans ?_
  rw [mono.measure_iUnion]
  refine iSup_le fun N => H.finite_strip hw dy h₀ h₁ C₀ hu (S N) (hB _ fun p hp => ?_)
  exact (Finset.mem_filter.1 hp).2

/-- A real cell of width h^(2/3), slightly enlarged, is covered by one lattice cell. -/
lemma cell_eventually (hφ : StrictMono φ) {h : ℝ} (dy : IsDyadic h) (h₀ : 0 < h) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ m in atTop, ∀ a t y : ℝ, a - s < y → y < a + h ^ (2 / 3 : ℝ) + s →
      (⌊y * unit (φ m) + t⌋ : ℝ) ∈ Icc (⌊(a - s) * unit (φ m) + t⌋ : ℝ)
        (⌊(a - s) * unit (φ m) + t⌋ + (levels h (φ m) : ℝ) ^ (2 / 3 : ℝ)) := by
  have l₀ := ell_pos
  have l₁ := ell_lt_one
  set r : ℝ := h ^ (2 / 3 : ℝ) with hr
  have r₀ : 0 < r := by positivity
  have g : 0 < 1 / ell - 1 := by rw [sub_pos, lt_div_iff₀ l₀]; linarith
  refine ⟨r * (1 / ell - 1) / 4, by positivity, ?_⟩
  set s : ℝ := r * (1 / ell - 1) / 4 with hs
  have s₀ : 0 < s := by positivity
  filter_upwards [hφ.tendsto_atTop.eventually (levels_exact dy),
    (unit_tendsto.comp hφ.tendsto_atTop).eventually_ge_atTop (1 / (2 * s))] with m hL hm a t y y₁ y₂
  have U₀ := unit_pos (φ m)
  have n₀ : (0 : ℝ) ≤ scale (φ m) := by positivity
  change 1 / (2 * s) ≤ unit (φ m) at hm
  rw [div_le_iff₀' (by positivity)] at hm
  have e : (levels h (φ m) : ℝ) ^ (2 / 3 : ℝ) = (r + 4 * s) * unit (φ m) := by
    rw [hL, Real.mul_rpow h₀.le n₀, ← hr, hs, unit]
    field_simp
    ring
  rw [e]
  constructor
  · have : ⌊(a - s) * unit (φ m) + t⌋ ≤ ⌊y * unit (φ m) + t⌋ :=
      Int.floor_le_floor (by linarith [mul_le_mul_of_nonneg_right y₁.le U₀.le])
    exact_mod_cast this
  · have f₁ := Int.floor_le (y * unit (φ m) + t)
    have f₂ := Int.lt_floor_add_one ((a - s) * unit (φ m) + t)
    nlinarith [mul_le_mul_of_nonneg_right y₂.le U₀.le]

/-- The two strips at the dyadic durations up to one. -/
lemma GeoLimit.dyadic_strip {c C : ℝ} (C₀ : 0 < C)
    (hS : ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
      (w : T → Weights), FairWeights μ w → ∀ (l e : ℤ) (L : ℕ) (u : ℝ), 1 ≤ L → 1 ≤ u →
        μ {τ | ¬ ∀ i j : ℤ, Reach i L j → (j : ℝ) ∈ Icc (e : ℝ) (e + (L : ℝ) ^ (2 / 3 : ℝ)) →
          InStrip c C u (w τ) i l L j} ≤ ENNReal.ofReal (C * Real.exp (-u)) ∧
        μ {τ | ¬ ∀ i j : ℤ, Reach i L j → (i : ℝ) ∈ Icc (e : ℝ) (e + (L : ℝ) ^ (2 / 3 : ℝ)) →
          InStrip c C u (w τ) i l L j} ≤ ENNReal.ofReal (C * Real.exp (-u)))
    (H : GeoLimit μ w φ P k) (hw : FairWeights μ w) {h : ℝ} (dy : IsDyadic h) (h₀ : 0 < h)
    (h₁ : h ≤ 1) (a : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    P {ω | ¬ ∀ y ∈ Icc a (a + h ^ (2 / 3 : ℝ)), ∀ x,
        Within (lowC c) (upC C) h u (k h ω x y) x y} ≤ ENNReal.ofReal (C * Real.exp (-u)) ∧
      P {ω | ¬ ∀ x ∈ Icc a (a + h ^ (2 / 3 : ℝ)), ∀ y,
        Within (lowC c) (upC C) h u (k h ω x y) x y} ≤ ENNReal.ofReal (C * Real.exp (-u)) := by
  obtain ⟨s, s₀, cell⟩ := cell_eventually H.mono dy h₀
  have one := H.mono.tendsto_atTop.eventually (level_bounds h₀ h₁)
  constructor
  · refine (measure_mono fun ω hω => ?_).trans (H.open_strip hw dy h₀ h₁ (c := c) C₀ hu
      (O := {p | p.2 ∈ Ioo (a - s) (a + h ^ (2 / 3 : ℝ) + s)})
      (isOpen_Ioo.preimage continuous_snd) fun S hSO => ?_)
    · simp only [mem_ofPred_eq, not_forall] at hω
      obtain ⟨y, hy, x, hn⟩ := hω
      exact ⟨(x, y), ⟨by linarith [hy.1], by linarith [hy.2]⟩, hn⟩
    · filter_upwards [cell, one] with m hm h₂
      refine le_trans (measure_mono ?_)
        (hS T μ w hw 0 (endAt h (a - s) (φ m)) (levels h (φ m)) u h₂.1 hu).1
      intro τ hτ hn
      refine hτ fun p hp r => ?_
      exact hn _ _ r (hm a _ p.2 (hSO hp).1 (hSO hp).2)
  · refine (measure_mono fun ω hω => ?_).trans (H.open_strip hw dy h₀ h₁ (c := c) C₀ hu
      (O := {p | p.1 ∈ Ioo (a - s) (a + h ^ (2 / 3 : ℝ) + s)})
      (isOpen_Ioo.preimage continuous_fst) fun S hSO => ?_)
    · simp only [mem_ofPred_eq, not_forall] at hω
      obtain ⟨x, hx, y, hn⟩ := hω
      exact ⟨(x, y), ⟨by linarith [hx.1], by linarith [hx.2]⟩, hn⟩
    · filter_upwards [cell, one] with m hm h₂
      refine le_trans (measure_mono ?_)
        (hS T μ w hw 0 (startAt (a - s) (φ m)) (levels h (φ m)) u h₂.1 hu).2
      intro τ hτ hn
      refine hτ fun p hp r => ?_
      have := hm a 0 p.1 (hSO hp).1 (hSO hp).2
      simp only [add_zero] at this
      exact hn _ _ r this

/-! ### All durations -/

lemma Within.mono {c C C' h u v x y : ℝ} (h₀ : 0 < h) (hu : 0 ≤ u) (hC : C ≤ C')
    (H : Within c C h u v x y) : Within c C' h u v x y := by
  have a₁ := mul_le_mul_of_nonneg_right hC (show 0 ≤ (y - x) ^ 2 / h by positivity)
  have a₂ := mul_le_mul_of_nonneg_right hC (show 0 ≤ h ^ (1 / 3 : ℝ) * u by positivity)
  obtain ⟨b₁, b₂⟩ := H
  constructor <;> linarith

lemma Within.rescale {c C h u v x y : ℝ} (h₀ : 0 < h)
    (H : Within c C 1 u v (x / h ^ (2 / 3 : ℝ)) (y / h ^ (2 / 3 : ℝ))) :
    Within c C h u (h ^ (1 / 3 : ℝ) * v) x y := by
  set s : ℝ := h ^ (1 / 3 : ℝ) with hs
  have s₀ : 0 < s := by positivity
  have s₂ : h ^ (2 / 3 : ℝ) = s ^ 2 := (square h₀.le).symm
  have s₃ : h = s ^ 3 := (cube h₀.le).symm
  have e : s * ((y / s ^ 2 - x / s ^ 2) ^ 2 / 1) = (y - x) ^ 2 / h := by rw [s₃]; field_simp
  obtain ⟨b₁, b₂⟩ := H
  rw [s₂, Real.one_rpow] at b₁ b₂
  have b₁ := mul_le_mul_of_nonneg_left b₁ s₀.le
  have b₂ := mul_le_mul_of_nonneg_left b₂ s₀.le
  unfold Within
  rw [← hs, ← e]
  constructor <;> linarith

lemma GeoLimit.all_strip {c C : ℝ} (C₀ : 0 < C)
    (hS : ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
      (w : T → Weights), FairWeights μ w → ∀ (l e : ℤ) (L : ℕ) (u : ℝ), 1 ≤ L → 1 ≤ u →
        μ {τ | ¬ ∀ i j : ℤ, Reach i L j → (j : ℝ) ∈ Icc (e : ℝ) (e + (L : ℝ) ^ (2 / 3 : ℝ)) →
          InStrip c C u (w τ) i l L j} ≤ ENNReal.ofReal (C * Real.exp (-u)) ∧
        μ {τ | ¬ ∀ i j : ℤ, Reach i L j → (i : ℝ) ∈ Icc (e : ℝ) (e + (L : ℝ) ^ (2 / 3 : ℝ)) →
          InStrip c C u (w τ) i l L j} ≤ ENNReal.ofReal (C * Real.exp (-u)))
    (H : GeoLimit μ w φ P k) (hw : FairWeights μ w) {h : ℝ} (h₀ : 0 < h) (a : ℝ) {u : ℝ}
    (hu : 1 ≤ u) :
    P {ω | ¬ ∀ y ∈ Icc a (a + h ^ (2 / 3 : ℝ)), ∀ x,
        Within (lowC c) (upC C) h u (k h ω x y) x y} ≤ ENNReal.ofReal (C * Real.exp (-u)) ∧
      P {ω | ¬ ∀ x ∈ Icc a (a + h ^ (2 / 3 : ℝ)), ∀ y,
        Within (lowC c) (upC C) h u (k h ω x y) x y} ≤ ENNReal.ofReal (C * Real.exp (-u)) := by
  by_cases hd : IsDyadic h ∧ h ≤ 1
  · exact H.dyadic_strip C₀ hS hw hd.1 h₀ hd.2 a hu
  set r : ℝ := h ^ (2 / 3 : ℝ) with hr
  have r₀ : 0 < r := by positivity
  have k₁ := H.dyadic_strip C₀ hS hw (h := 1) ⟨1, 0, by norm_num⟩ one_pos le_rfl (a / r) hu
  have move {y : ℝ} (hy : y ∈ Icc a (a + r)) :
      y / r ∈ Icc (a / r) (a / r + (1 : ℝ) ^ (2 / 3 : ℝ)) := by
    rw [Real.one_rpow, ← div_self r₀.ne', ← add_div]
    exact ⟨div_le_div_of_nonneg_right hy.1 r₀.le, div_le_div_of_nonneg_right hy.2 r₀.le⟩
  refine ⟨le_trans (measure_mono ?_) k₁.1, le_trans (measure_mono ?_) k₁.2⟩
  · intro ω hω hn
    refine hω fun y hy x => ?_
    rw [H.filled h h₀ hd]
    exact (hn _ (move hy) _).rescale h₀
  · intro ω hω hn
    refine hω fun x hx y => ?_
    rw [H.filled h h₀ hd]
    exact (hn _ (move hx) _).rescale h₀

/-- **T6b, strips.** The lattice strip passes to every limit, in both directions. -/
theorem limitStrip (hS : LatticeStrip) : LimitStrip := by
  obtain ⟨c, C, c₀, C₀, hS⟩ := hS
  intro T Ω _ _ μ _ w φ P _ k hw H
  have σ₀ := sigma_pos
  have l₀ := ell_pos
  have low₀ : 0 < lowC c := by unfold lowC; positivity
  have up₀ : 0 < upC C := by unfold upC; positivity
  have prob (u : ℝ) : ENNReal.ofReal (C * Real.exp (-u)) ≤
      ENNReal.ofReal ((upC C + C) * Real.exp (-u)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  refine ⟨⟨lowC c, upC C + C, 1, low₀, by positivity, fun h a u h₀ hu => ?_⟩,
    ⟨lowC c, upC C + C, 1, low₀, by positivity, fun h a u h₀ hu => ?_⟩⟩
  · refine le_trans (measure_mono ?_) ((H.all_strip C₀ hS hw h₀ a hu).1.trans (prob u))
    intro ω hω hn
    refine hω fun y hy x => ?_
    rw [pow_one]
    exact (hn y hy x).mono h₀ (by linarith) (by linarith)
  · refine le_trans (measure_mono ?_) ((H.all_strip C₀ hS hw h₀ a hu).2.trans (prob u))
    intro ω hω hn
    refine hω fun y hy x => ?_
    have := (hn y hy x).mono (C' := upC C + C) h₀ (by linarith) (by linarith)
    rw [pow_one, show (y - x) ^ 2 = (x - y) ^ 2 by ring]
    exact this

end Geo
end TetrominoDeposition.Goe
