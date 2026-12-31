/-
Le Chen. The evolution at fraction zero from an arbitrary profile, read through the reader of
unit E2: it is the largest reward over the backward paths, right-continuous in the age, and
jointly measurable in the age, the profile and the clocks. Book, Chapter 14, section
"Stationary gradients and the speed".
-/
module

public import TetrominoDeposition.Mix.ZeroStationaryTarget
public import TetrominoDeposition.Mix.ZeroScore
public import TetrominoDeposition.Speed.SlopeProfile

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.ZeroRays

open Graphical (Counts Time Profile good depth_and_good)

/-- Good clocks and càdlàg noise. On these the model has one trajectory from each profile. -/
def Regular (n : Counts) (w : Noise) : Prop := good n ∧ ∀ i, IsCadlag (w i)

lemma regular_clocks {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {W : S → Noise} (h : BrownianClocks P N W) :
    ∀ᵐ ω ∂P, Regular (N ω) (W ω) := by
  filter_upwards [(depth_and_good h.1).2, (Frac.brownian_mix h).cadlag] with ω h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The reader of unit E2 at reward zero. -/
def reader : Counts × Noise × Profile ℝ → ℤ → Time → ℝ := (noiseConstruction 0).choose

lemma reader_measurable (i : ℤ) (t : Time) : Measurable fun z => reader z i t :=
  (noiseConstruction 0).choose_spec.1 i t

variable {n : Counts} {w : Noise}

lemma reader_path (h : Regular n w) (f : Profile ℝ) : NoisePath 0 n w f (reader (n,w,f)) :=
  ((noiseConstruction 0).choose_spec.2 n h.1 w h.2 f).1

lemma reader_greatest (h : Regular n w) (f : Profile ℝ) {a t : Time} (hat : a ≤ t) (y : ℤ) :
    (noiseRoutes 0 n w a t y).Finite ∧
      IsGreatest ((fun p => reader (n,w,f) p.2.1 a + p.2.2) '' noiseRoutes 0 n w a t y)
        (reader (n,w,f) y t) :=
  ((noiseConstruction 0).choose_spec.2 n h.1 w h.2 f).2.2 a t hat y

/-- The evolution is the largest value of the profile plus the noise over the paths. -/
lemma evolve_greatest (h : Regular n w) (f : Profile ℝ) (t : ℝ) (y : ℤ) :
    IsGreatest ((fun p : List ℤ × ℤ × ℝ => f p.2.1 + p.2.2) '' noiseRoutes 0 n w 0 t.toNNReal y)
      (evolve n w t f y) := by
  have g := (reader_greatest h f (zero_le : (0 : Time) ≤ t.toNNReal) y).2
  have e : (fun p : List ℤ × ℤ × ℝ => reader (n,w,f) p.2.1 0 + p.2.2) =
      fun p => f p.2.1 + p.2.2 := by
    funext p
    rw [(reader_path h f p.2.1).1]
  rw [e] at g
  rw [evolve, g.csSup_eq]
  exact g

lemma evolve_reader (h : Regular n w) (f : Profile ℝ) (t : ℝ) (y : ℤ) :
    evolve n w t f y = reader (n,w,f) y t.toNNReal := by
  have g := (reader_greatest h f (zero_le : (0 : Time) ≤ t.toNNReal) y).2
  have e : (fun p : List ℤ × ℤ × ℝ => reader (n,w,f) p.2.1 0 + p.2.2) =
      fun p => f p.2.1 + p.2.2 := by
    funext p
    rw [(reader_path h f p.2.1).1]
  rw [e] at g
  exact g.csSup_eq

/-- The evolution is right-continuous in the age. -/
lemma evolve_right (h : Regular n w) (f : Profile ℝ) (t : ℝ) (y : ℤ) :
    Tendsto (fun s : ℝ => evolve n w s f y) (𝓝[≥] t) (𝓝 (evolve n w t f y)) := by
  simp only [evolve_reader h]
  have c : ContinuousWithinAt (reader (n,w,f) y) (Ici t.toNNReal) t.toNNReal :=
    continuousWithinAt_Ioi_iff_Ici.mp ((reader_path h f y).2.1.1 t.toNNReal)
  refine Tendsto.comp c (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · exact (continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact Real.toNNReal_le_toNNReal hs

/-- Joint measurability in the age, the profile and the clocks. -/
theorem evolve_joint {Z : Type*} [MeasurableSpace Z] {κ : Measure Z} {n : Z → Counts}
    {w : Z → Noise} {f : Z → Profile ℝ} {t : Z → ℝ} (hn : Measurable n) (hw : Measurable w)
    (hf : Measurable f) (ht : Measurable t) (hr : ∀ᵐ z ∂κ, Regular (n z) (w z)) (y : ℤ) :
    AEMeasurable (fun z => evolve (n z) (w z) (t z) (f z) y) κ := by
  have step (k : ℕ) : Measurable fun z =>
      reader (n z, w z, f z) y (Speed.dyadic k (t z)).toNNReal := by
    have a : Measurable fun p : ℤ × Z =>
        reader (n p.2, w p.2, f p.2) y ((p.1 : ℝ) / 2 ^ k).toNNReal :=
      measurable_from_prod_countable_right fun j =>
        show Measurable fun z => reader (n z, w z, f z) y ((j : ℝ) / 2 ^ k).toNNReal from
          (reader_measurable y _).comp (hn.prodMk (hw.prodMk hf))
    exact a.comp (((Int.measurable_ceil (R := ℝ)).comp (ht.mul_const ((2 : ℝ) ^ k))).prodMk
      measurable_id)
  refine aemeasurable_of_tendsto_metrizable_ae' (fun k => (step k).aemeasurable) ?_
  filter_upwards [hr] with z hz
  refine ((evolve_right hz (f z) (t z) y).comp (Speed.dyadic_tendsto (t z))).congr fun k => ?_
  exact evolve_reader hz _ _ _

/-- The same for the profile with the slope removed and pinned at zero. -/
theorem repin_joint {Z : Type*} [MeasurableSpace Z] {κ : Measure Z} {n : Z → Counts}
    {w : Z → Noise} {f : Z → Profile ℝ} {t : Z → ℝ} (hn : Measurable n) (hw : Measurable w)
    (hf : Measurable f) (ht : Measurable t) (hr : ∀ᵐ z ∂κ, Regular (n z) (w z)) (v : ℝ) :
    AEMeasurable (fun z => Ages.repin (evolveAt (n z) (w z) v (t z) (f z))) κ := by
  have m (y : ℤ) : AEMeasurable (fun z => evolveAt (n z) (w z) v (t z) (f z) y) κ :=
    (evolve_joint hn hw (Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp hf).add_const _) ht hr y).sub_const _
  exact AEMeasurable.of_eval fun y => (m y).sub (m 0)

/-- From the line the evolution is the score of `Mix/Frac`. -/
lemma line_value (h : Regular n w) (v t : ℝ) (y : ℤ) :
    evolveAt n w v t 0 y = Frac.value 0 n w v y t.toNNReal := by
  have g := evolve_greatest h (fun i => (0 : Profile ℝ) i + v * i) t y
  have g' : IsGreatest ((fun p : List ℤ × ℤ × ℝ => p.2.2 + v * ((p.2.1 : ℝ) - y)) ''
      noiseRoutes 0 n w 0 t.toNNReal y) (evolveAt n w v t 0 y) := by
    obtain ⟨⟨p, hp, e⟩, ub⟩ := g
    refine ⟨⟨p, hp, ?_⟩, ?_⟩
    · simp only [evolveAt]
      rw [← e]
      simp only [Pi.zero_apply]
      ring
    · rintro _ ⟨q, hq, rfl⟩
      have := ub ⟨q, hq, rfl⟩
      simp only [evolveAt]
      simp only [Pi.zero_apply] at this ⊢
      linarith
  exact g'.csSup_eq.symm

end TetrominoDeposition.Mix.ZeroRays
