/-
Le Chen. L:exit-band in physical time, for every fraction. For a positive
fraction the bridge carries it from the sticky clock. At fraction zero the height is the
count. Book, Chapter 12.
-/
module

public import TetrominoDeposition.Mix.BandClose
public import TetrominoDeposition.Mix.Bridge
public import TetrominoDeposition.Cell.FlatScore
public import TetrominoDeposition.Ring.PoissonMoments

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Function
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℤ → ℝ≥0 → ℕ} {B : Ω → ℤ × ℕ → Bool} {H : Ω → ℤ → ℝ≥0 → ℕ} {α : unitInterval}

/-- A deterministic affine change of a variable. -/
lemma affine_variance {X Y : Ω → ℝ} {k m : ℝ} (hk : 0 < k) (h : ∀ᵐ ω ∂P, Y ω = k * X ω - m)
    (hY : MemLp Y 2 P) : MemLp X 2 P ∧ variance Y P = k ^ 2 * variance X P := by
  have eX : X =ᵐ[P] fun ω => k⁻¹ * (Y ω + m) := by
    filter_upwards [h] with ω hω
    rw [hω]; field_simp; ring
  have LX : MemLp X 2 P := (memLp_congr_ae eX).2 ((hY.add (memLp_const m)).const_mul k⁻¹)
  refine ⟨LX, ?_⟩
  rw [variance_congr (Y := fun ω => k * X ω - m) h,
    variance_sub_const (LX.aestronglyMeasurable.const_mul k), variance_const_mul]

/-- The flat heights are the evolution of the zero profile, up to the linear correction. -/
lemma flat_evolve (h : MarkedClocks α P N B) (hH : FlatSolution P N B H) (hα : 0 < (α : ℝ))
    (t : ℝ≥0) :
    let X : Ages.Diagram Ω := ⟨α, hα, P, inferInstance, N, B, h⟩
    ∀ᵐ ω ∂P, X.evolve ((α : ℝ) * t) (fun _ => 0) ω 0 =
      X.d * (H ω 0 t : ℝ) - X.drift * ((α : ℝ) * t) := by
  intro X
  obtain ⟨U, hU⟩ := Cell.reader_exists
  filter_upwards [Cell.trajectory_eq hU h hH, (Graphical.depth_and_good h.1).2] with ω he hn
  have ht : X.physical ((α : ℝ) * t) = t := by
    change (((α : ℝ) * t) / (α : ℝ)).toNNReal = t
    rw [mul_div_cancel_left₀ _ hα.ne', Real.toNNReal_coe]
  have e := Cell.zero_real_flat hn hU (B ω) t 0
  rw [he, e]
  simp only [Ages.Diagram.evolve, ht, zero_div]
  rfl

omit [IsProbabilityMeasure P] in
/-- At fraction zero no cell sticks. -/
lemma no_stick (h : MarkedClocks α P N B) (h0 : (α : ℝ) = 0) : ∀ᵐ ω ∂P, ∀ j, B ω j = false := by
  rw [ae_all_iff]
  intro j
  have hl := h.2.2.2.2 j
  have h0' : α = 0 := Subtype.ext h0
  have : P ((fun ω => B ω j) ⁻¹' {true}) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hl.aemeasurable (measurableSet_singleton _), hl.map_eq,
      h0']
    simp [bernoulliMeasure]
  have h1 : ∀ᵐ ω ∂P, ω ∉ (fun ω => B ω j) ⁻¹' {true} := measure_eq_zero_iff_ae_notMem.1 this
  filter_upwards [h1] with ω hω
  simpa using hω

omit [IsProbabilityMeasure P] in
/-- Without sticky cells the count itself is the flat trajectory. -/
lemma count_flat (h : MarkedClocks α P N B) (hH : FlatSolution P N B H) (h0 : (α : ℝ) = 0) :
    ∀ᵐ ω ∂P, N ω = H ω := by
  filter_upwards [hH.2, no_stick h h0, h.1.2.1] with ω hω hb hc
  refine hω.2.2 _ fun i => ⟨(hc i).1, (hc i).2.2, fun s t _ he => he, fun t ht hr => ?_⟩
  simp only [CellUpdate, hb]
  simpa using (hω.1 i t ht hr).1

/-- **L:exit-band**, in physical time and at every fraction. -/
theorem exitBand.{w} : ExitBand.{w} := by
  intro α Ω _ P _ N B h H hH t X
  have mX : AEStronglyMeasurable X P :=
    ((measurable_of_countable fun k : ℕ => (k : ℝ)).comp (hH.1 0 t).1).aestronglyMeasurable
  rcases eq_or_lt_of_le α.2.1 with h0 | hα
  · have h0' : (α : ℝ) = 0 := h0.symm
    have hl := h.1.2.2.2.2 0 0 t (zero_le (a := t))
    have hz : ∀ᵐ ω ∂P, N ω 0 t - N ω 0 0 = N ω 0 t := by
      filter_upwards [h.1.2.1] with ω hω
      rw [(hω 0).1, Nat.sub_zero]
    have hl' : HasLaw (fun ω => N ω 0 t) (poissonMeasure t) P := by
      rw [tsub_zero] at hl
      exact hl.congr (hz.mono fun ω e => e.symm)
    have hm : Measurable fun ω => N ω 0 t := h.1.1.eval.eval
    have eX : X =ᵐ[P] fun ω => (N ω 0 t : ℝ) := by
      filter_upwards [count_flat h hH h0'] with ω hω
      change ((H ω 0 t : ℕ) : ℝ) = _
      rw [hω]
    refine ⟨(memLp_congr_ae eX).2 (Ring.poisson_memLp hm hl'), fun _ => ?_, fun q => ?_⟩
    · rw [variance_congr eX, Ring.poisson_variance hm hl']
    · exact absurd h0' q.ne'
  · let Y : Ages.Diagram Ω := ⟨α, hα, P, inferInstance, N, B, h⟩
    obtain ⟨noise, path⟩ := Bridge.stickyBridge Ω Y
    have hd : Y.d ^ 2 = α := Real.sq_sqrt hα.le
    have hd1 : Y.d ≤ 1 := Real.sqrt_le_one.2 α.2.2
    have hd0 : 0 < Y.d := Real.sqrt_pos.2 hα
    let s : Time := ⟨(α : ℝ) * t, by positivity⟩
    have band := stickyBand Y.d hd0.le hd1 Ω P (eClocks Y) (sNoise Y)
      (by rw [hd]; exact noise) (fun ω y s => Y.evolve s (fun _ => 0) ω y)
      (path.mono fun ω hω => hω.1 _) 0 s
    obtain ⟨L, lo, up⟩ := band
    obtain ⟨LX, e⟩ := affine_variance (X := X) hd0 (flat_evolve h hH hα t) L
    change variance (fun ω => Y.evolve s (fun _ => 0) ω 0) P = _ at e
    refine ⟨LX, fun q => absurd q hα.ne', fun _ => ?_⟩
    rw [e, hd] at lo up
    change 1 - Real.exp (-((α : ℝ) * t)) ≤ _ at lo
    change _ ≤ (Real.exp (2 * ((α : ℝ) * t)) - 1) / 2 at up
    constructor
    · rw [div_le_iff₀ hα]; linarith
    · rw [le_div_iff₀ (by positivity)]; linarith

end TetrominoDeposition.Mix
