/-
Le Chen. T:sh-order, SQ3 unit W2. The inverse scale of the square has the properties of the
scale of one cell and those of a slab. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorSquaresTarget
public import TetrominoDeposition.Sh.SlabLocalTarget
public import TetrominoDeposition.Cell.SquareBlocksTime

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Set

namespace TetrominoDeposition.Sh.Adjacent

open Graphical Endgame

variable {g b : ℝ → ℝ}

lemma scale_props (h : AnchorInverse g b) : Cell.PhysicalScaleProps g b := by
  obtain ⟨root, cont, mono, lim, anti⟩ := h
  refine ⟨fun t ht => (root t ht).1, cont, mono.monotoneOn, lim, fun t ht => (root t ht).2.1,
    fun s t hs hst => ?_⟩
  have ht := hs.trans_le hst
  have a := (div_le_div_iff₀ ht hs).1 (anti hs ht hst)
  have ps := (root s hs).1
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, div_le_div_iff₀ (by positivity) hs]
  linarith

lemma root_bound (h : AnchorInverse g b) {t : ℝ} (ht : 1 ≤ t) : b t ≤ b 1 * √t := by
  obtain ⟨pos, -, -, -, -, ratio⟩ := scale_props h
  have a := (div_le_iff₀ (pos 1 one_pos)).1 (ratio 1 t one_pos ht)
  rwa [div_one, mul_comm] at a

lemma slab_scale (h : AnchorInverse g b) : ∃ T : ℝ, 1 ≤ T ∧ ∀ t₀ : ℝ, T ≤ t₀ →
    SlabScale b 2 t₀ := by
  obtain ⟨pos, -, mono, lim, -, ratio⟩ := scale_props h
  obtain ⟨T, hT⟩ := eventually_atTop.1 (lim.eventually_ge_atTop 1)
  refine ⟨max (max T 1) (b 1 ^ 2), (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro t₀ h0 t ht
  have t1 : (1 : ℝ) ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans (h0.trans ht)
  have tT : T ≤ (t : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans (h0.trans ht)
  have tb : b 1 ^ 2 ≤ (t : ℝ) := (le_max_right _ _).trans (h0.trans ht)
  have p := pos t (by linarith)
  refine ⟨hT t tT, ?_, hT _ (by linarith), ?_⟩
  · have a := root_bound h t1
    have c : b 1 ≤ √(t : ℝ) := Real.le_sqrt_of_sq_le tb
    calc b t ≤ b 1 * √(t : ℝ) := a
      _ ≤ √(t : ℝ) * √(t : ℝ) := by gcongr
      _ = t := Real.mul_self_sqrt (by linarith)
  · have a := (div_le_iff₀ p).1 (ratio t (2 * t) (by linarith) (by linarith))
    refine a.trans (mul_le_mul_of_nonneg_right ?_ p.le)
    rw [mul_div_assoc, div_self (by linarith), mul_one]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

/-- The tails of V2 at the horizon 2t are those of a slab. -/
lemma slab_tails {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {v C c t₀ t₁ : ℝ} (h0 : t₀ ≤ t₁)
    (h : AnchorInverseTails P N v b C c t₀) : SlabTails 1 v b C c t₁ P N := by
  intro t ht s hs y z hz
  have e : ((2 * (t : Time) : Time) : ℝ) = 2 * t := by simp
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  obtain ⟨up, low⟩ := h (2 * (t : Time)) (by rw [e]; linarith) s hs z hz
  simp only [e] at up low
  refine ⟨(measureReal_mono ?_).trans (up {y} ?_).2, (low y).2⟩
  · rintro ω ⟨r, hr, x, q, hq, hz⟩
    exact ⟨r, hr, y, rfl, x, q, hq, hz⟩
  · rintro i rfl j rfl
    rw [sub_self, abs_zero]
    positivity

/-- The ratios of V3 give a lower power. -/
lemma lower_power {a c t₀ : ℝ} (ha : 0 < a) (hc : 0 < c) (h0 : 1 ≤ t₀) (hb : Duration.Root g b)
    (h : ∀ s t : ℝ, t₀ ≤ s → s ≤ t → c * (t / s) ^ a ≤ b t / b s ∧
      b t / b s ≤ (t / s) ^ (1 / 2 : ℝ)) :
    ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ ∀ t, t₀ ≤ t → c * t ^ a ≤ b t := by
  have p : 0 < t₀ := by linarith
  have q := (hb t₀ p).1
  refine ⟨a, c * b t₀ / t₀ ^ a, t₀, ha, by positivity, fun t ht => ?_⟩
  have e := (le_div_iff₀ q).1 (h t₀ t le_rfl ht).1
  rw [Real.div_rpow (by linarith) p.le] at e
  calc c * b t₀ / t₀ ^ a * t ^ a = c * (t ^ a / t₀ ^ a) * b t₀ := by ring
    _ ≤ b t := e

end TetrominoDeposition.Sh.Adjacent
