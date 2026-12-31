/-
Le Chen. L:mix-double: the paths restricted to an eighth of r around 0
and around r and -r use disjoint sets of sites. This gives the two independences, and
translation gives the zero mean. The reading lemmas are those of the one-fraction proof, in
physical units. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Double.Cancel
public import TetrominoDeposition.Mix.Restrict.Closure
public import TetrominoDeposition.Endgame.TripleSeparatedCentered

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix.Double

open Graphical Cell
open Ages (Diagram)
open Endgame (LocalData height limited spanSum WindowRecord)
open Endgame.Triple.Separation

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {ξ : Gaussian.Law} {D : ℝ≥0}

/-- The clocks as one-fraction data without centering. -/
def raw : LocalData S := ⟨X.N, X.B, 0, fun _ => 0⟩

/-- The gain restricted to the paths within k of y, in sticky units. -/
def cutGain (s : ℝ) (y : ℤ) (k : ℕ) (z : Profile ℝ × S) : ℝ :=
  X.current s y z - restrictLoss X .path s y k z

/-- The profile in physical units. -/
def lower (z : Profile ℝ × S) : S × Profile ℝ := (z.2, fun i => z.1 i / X.d)

variable {X}

lemma cutGain_raw (s : ℝ) (y : ℤ) (k : ℕ) (z : Profile ℝ × S) :
    cutGain X s y k z = X.d * confined (raw X) (X.physical s) y k (lower X z) -
      (X.drift * s + s * X.speed 0) := by
  have h : X.d * (z.1 y / X.d) = z.1 y := mul_div_cancel₀ _ X.d_pos.ne'
  change X.d * height (X.N z.2) (X.B z.2) (X.physical s) y (fun i => z.1 i / X.d) - X.drift * s -
      z.1 y - s * X.speed 0 -
      (X.d * height (X.N z.2) (X.B z.2) (X.physical s) y (fun i => z.1 i / X.d) -
        X.d * limited .path y k (X.N z.2) (X.B z.2) (X.physical s) (fun i => z.1 i / X.d)) =
    X.d * (height (X.N z.2) (X.B z.2) (X.physical s) y (fun i => z.1 i / X.d) -
      (X.physical s : ℝ) * 0 - z.1 y / X.d -
      (height (X.N z.2) (X.B z.2) (X.physical s) y (fun i => z.1 i / X.d) -
        limited .path y k (X.N z.2) (X.B z.2) (X.physical s) (fun i => z.1 i / X.d))) -
      (X.drift * s + s * X.speed 0)
  linear_combination h

/-- Independence under an image law gives independence of the pulled back functions. -/
lemma pull_indep {Ω Ω' β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure Ω} {h : Ω → Ω'} {f : Ω' → β} {g : Ω' → γ}
    (hh : Measurable h) (hf : Measurable f) (hg : Measurable g) (hi : IndepFun f g (μ.map h)) :
    IndepFun (f ∘ h) (g ∘ h) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
  intro s t hs ht
  have e := hi s t hs ht
  rw [Measure.map_apply hh ((hf hs).inter (hg ht)), Measure.map_apply hh (hf hs),
    Measure.map_apply hh (hg ht)] at e
  exact e

section Law

variable [IsProbabilityMeasure ξ]

/-- The walk in physical units is a walk. -/
lemma lower_walk (hw : Gaussian.Walk ξ D) :
    ∃ E : ℝ≥0, Gaussian.Walk (ξ.map fun P i => P i / X.d) E := by
  have hm : Measurable fun (P : Profile ℝ) i => P i / X.d :=
    Measurable.of_eval fun i => (measurable_pi_apply i).div_const _
  have hb (i : ℤ) : Measurable fun P : Profile ℝ => P (i + 1) - P i :=
    (measurable_pi_apply (i + 1)).sub (measurable_pi_apply i)
  obtain ⟨h₀, h₁, h₂⟩ := hw
  refine ⟨NNReal.mk (X.d⁻¹ ^ 2) (sq_nonneg _) * D, ?_, ?_, fun i => ?_⟩
  · rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
    exact h₀.mono fun P hP => by
      change P 0 / X.d = 0
      rw [hP, zero_div]
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map hb]
    have hd := h₁.comp (fun _ u => u / X.d) fun _ => measurable_id.div_const _
    have hd' := (iIndepFun_iff_map_fun_eq_infinitePi_map
      fun i => (hb i).div_const X.d).1 hd
    have e : (fun (i : ℤ) (P : Profile ℝ) => (P (i + 1) - P i) / X.d) =
        fun i P => (fun P : Profile ℝ => P (i + 1) - P i) (fun j => P j / X.d) := by
      funext i P
      exact sub_div _ _ _
    rw [Measure.map_map (Measurable.of_eval hb) hm]
    have e₂ (i : ℤ) : (ξ.map fun P i => P i / X.d).map (fun P => P (i + 1) - P i) =
        ξ.map fun P : Profile ℝ => (P (i + 1) - P i) / X.d := by
      rw [Measure.map_map (hb i) hm]
      congr 1
      funext P
      exact (sub_div _ _ _).symm
    simp only [e₂]
    refine Eq.trans ?_ hd'
    congr 1
    funext P i
    exact (sub_div _ _ _).symm
  · refine ⟨(hb i).aemeasurable, ?_⟩
    have h := (gaussianReal_const_mul (h₂ i) X.d⁻¹).map_eq
    rw [mul_zero] at h
    rw [Measure.map_map (hb i) hm, ← h]
    congr 1
    funext P
    change P (i + 1) / X.d - P i / X.d = X.d⁻¹ * (P (i + 1) - P i)
    ring

lemma lower_pres : MeasurePreserving (lower X) (ξ.prod X.law)
    (X.law.prod (ξ.map fun P i => P i / X.d)) := by
  have hm : Measurable fun (P : Profile ℝ) i => P i / X.d :=
    Measurable.of_eval fun i => (measurable_pi_apply i).div_const _
  have h := (MeasurePreserving.id X.law).prod (⟨hm, rfl⟩ : MeasurePreserving _ ξ _)
  exact h.comp Measure.measurePreserving_swap

variable (X) in
/-- The restricted center gain of the second interval. -/
def coreG (s : ℝ) (r : ℕ) (z : Profile ℝ × S) : ℝ :=
  cutGain X (2 * s) 0 (r / 8) z - cutGain X s 0 (r / 8) z

variable (X) in
/-- The difference of the restricted gains at the two endpoints. -/
def coreJ (s : ℝ) (r : ℕ) (z : Profile ℝ × S) : ℝ :=
  cutGain X s r (r / 8) z - cutGain X s (-(r : ℤ)) (r / 8) z

def innerStep (r : ℕ) (P : Profile ℝ) : ℝ := P (r / 2 : ℕ) - P (-((r / 2 : ℕ) : ℤ))

def outerStep (r : ℕ) (P : Profile ℝ) : ℝ := P r - P (-(r : ℤ)) - innerStep r P

omit [IsProbabilityMeasure ξ] in
lemma cutGain_meas (s : ℝ) (y : ℤ) (k : ℕ) :
    AEMeasurable (cutGain X s y k) (ξ.prod X.law) :=
  (Restrict.current_meas X s y).aemeasurable.sub
    (Restrict.loss_ae X ξ .path s y (Nat.cast_nonneg k))

lemma cutGain_const (s : ℝ) (y y' : ℤ) (k : ℕ) (hw : Gaussian.Walk ξ D)
    (hi : Integrable (cutGain X s y k) (ξ.prod X.law)) :
    Integrable (cutGain X s y' k) (ξ.prod X.law) ∧
      (∫ z, cutGain X s y k z ∂ξ.prod X.law) = ∫ z, cutGain X s y' k z ∂ξ.prod X.law := by
  obtain ⟨E, hE⟩ := lower_walk (X := X) hw
  have hp := lower_pres (X := X) (ξ := ξ)
  have : IsProbabilityMeasure (ξ.map fun P i => P i / X.d) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval
      fun i => (measurable_pi_apply i).div_const _).aemeasurable).2 inferInstance
  have hl := confined_law (data := raw X) X.clocks hE (X.physical s) k y y'
  have hm : Measurable fun u : ℝ => X.d * u - (X.drift * s + s * X.speed 0) := by fun_prop
  have h := (hl.comp hm)
  have back {w : ℤ} : (fun z => cutGain X s w k z) =
      (fun u : ℝ => X.d * u - (X.drift * s + s * X.speed 0)) ∘
        confined (raw X) (X.physical s) w k ∘ lower X := by
    funext z
    exact cutGain_raw s w k z
  have one (w : ℤ) (hq : AEMeasurable ((fun u : ℝ => X.d * u - (X.drift * s + s * X.speed 0)) ∘
      confined (raw X) (X.physical s) w k) (X.law.prod (ξ.map fun P i => P i / X.d))) :
      IdentDistrib (cutGain X s w k) ((fun u : ℝ => X.d * u - (X.drift * s + s * X.speed 0)) ∘
      confined (raw X) (X.physical s) w k) (ξ.prod X.law)
        (X.law.prod (ξ.map fun P i => P i / X.d)) := by
    refine ⟨cutGain_meas s w k, hq, ?_⟩
    rw [← hp.map_eq] at hq ⊢
    rw [AEMeasurable.map_map_of_aemeasurable hq hp.measurable.aemeasurable]
    congr 1
    exact back
  have hd := ((one y h.aemeasurable_fst).trans h).trans (one y' h.aemeasurable_snd).symm
  exact ⟨hd.integrable_iff.1 hi, hd.integral_eq⟩

/-- The hypotheses of `Separate` for one diagram, one walk and one radius. -/
theorem separate {s : ℝ} {r : ℕ} (hw : Gaussian.Walk ξ D) (hr : 2 ≤ r)
    (hi : Integrable (cutGain X s r (r / 8)) (ξ.prod X.law)) :
    Separate (ξ.prod X.law) (coreG X s r) (coreJ X s r) (fun z => innerStep r z.1)
      (fun z => outerStep r z.1) := by
  obtain ⟨E, hE⟩ := lower_walk (X := X) hw
  have hp := lower_pres (X := X) (ξ := ξ)
  have : IsProbabilityMeasure (ξ.map fun P i => P i / X.d) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval
      fun i => (measurable_pi_apply i).div_const _).aemeasurable).2 inferInstance
  let m : ℤ := (r / 2 : ℕ)
  have hm : m ≤ (r : ℤ) := by dsimp [m]; omega
  let t := X.physical s
  let t' := X.physical (2 * s)
  let c := (X.drift * (2 * s) + 2 * s * X.speed 0) - (X.drift * s + s * X.speed 0)
  let f : WindowRecord → ℝ × ℝ := fun z => (X.d * spanSum z.2 (-m) m,
    X.d * (readGain 0 t' 0 (r / 8) z - readGain 0 t 0 (r / 8) z) - c)
  let g : WindowRecord → ℝ × ℝ := fun z =>
    (X.d * (spanSum z.2 (-(r : ℤ)) (-m) + spanSum z.2 m r),
      X.d * (readGain 0 t r (r / 8) z - readGain 0 t (-(r : ℤ)) (r / 8) z))
  have hf : Measurable f := ((span_meas _ _).const_mul _).prodMk
    ((((readGain_meas _ _ _ _).sub (readGain_meas _ _ _ _)).const_mul _).sub_const _)
  have hg : Measurable g := (((span_meas _ _).add (span_meas _ _)).const_mul _).prodMk
    (((readGain_meas _ _ _ _).sub (readGain_meas _ _ _ _)).const_mul _)
  have hs := (record_split (data := raw X) X.clocks hE (central r)).comp hf hg
  have hrec (V : Set ℤ) : Measurable (record V (raw X)) :=
    (unpack_meas V).comp (Measurable.of_eval fun _ =>
      (Endgame.Triple.Separation.field_meas (data := raw X) X.clocks).eval)
  have hq : IndepFun ((f ∘ record (central r) (raw X)) ∘ lower X)
      ((g ∘ record (central r)ᶜ (raw X)) ∘ lower X) (ξ.prod X.law) := by
    rw [← hp.map_eq] at hs
    exact pull_indep hp.measurable (hf.comp (hrec _)) (hg.comp (hrec _)) hs
  have hgood : ∀ᵐ z ∂ξ.prod X.law, good (X.N z.2) :=
    Measure.quasiMeasurePreserving_snd.ae ((Displace.good_ae X).mono fun _ h => h.1)
  have hl : Set.Ico (-(r : ℤ)) (-m) ⊆ (central r)ᶜ := by
    intro i hi h
    exact (not_lt_of_ge (Set.mem_Ico.mp h).1) (Set.mem_Ico.mp hi).2
  have hu : Set.Ico m (r : ℤ) ⊆ (central r)ᶜ := by
    intro i hi h
    exact (not_lt_of_ge (Set.mem_Ico.mp hi).1) (Set.mem_Ico.mp h).2
  have e₁ : ((f ∘ record (central r) (raw X)) ∘ lower X) =ᵐ[ξ.prod X.law]
      fun z => (innerStep r z.1, coreG X s r z) := by
    filter_upwards [hgood] with z hn
    apply Prod.ext
    · change X.d * spanSum (record (central r) (raw X) (lower X z)).2 (-m) m = _
      rw [record_sum (raw X) (lower X z) (-m) m (by dsimp [m]; omega)
        (Set.Subset.refl (central r))]
      change X.d * (z.1 m / X.d - z.1 (-m) / X.d) = z.1 m - z.1 (-m)
      rw [← sub_div, mul_div_cancel₀ _ X.d_pos.ne']
    · change X.d * (readGain (raw X).v t' 0 (r / 8) _ - readGain (raw X).v t 0 (r / 8) _) - c = _
      rw [readGain_eq (data := raw X) (w := lower X z) hn t' (middle_box hr),
        readGain_eq (data := raw X) (w := lower X z) hn t (middle_box hr), coreG, cutGain_raw,
        cutGain_raw]
      dsimp only [c, t, t']
      ring
  have e₂ : ((g ∘ record (central r)ᶜ (raw X)) ∘ lower X) =ᵐ[ξ.prod X.law]
      fun z => (outerStep r z.1, coreJ X s r z) := by
    filter_upwards [hgood] with z hn
    apply Prod.ext
    · let q := record (central r)ᶜ (raw X) (lower X z)
      change X.d * (spanSum q.2 (-(r : ℤ)) (-m) + spanSum q.2 m r) = _
      dsimp only [q]
      rw [record_sum (raw X) (lower X z) _ _ (neg_le_neg hm) hl,
        record_sum (raw X) (lower X z) _ _ hm hu]
      change X.d * (z.1 (-m) / X.d - z.1 (-(r : ℤ)) / X.d + (z.1 r / X.d - z.1 m / X.d)) =
        z.1 r - z.1 (-(r : ℤ)) - (z.1 m - z.1 (-m))
      rw [← sub_div, ← sub_div, ← add_div, mul_div_cancel₀ _ X.d_pos.ne']
      ring
    · change X.d * (readGain (raw X).v t r (r / 8) _ - readGain (raw X).v t (-(r : ℤ)) (r / 8) _)
        = _
      rw [readGain_eq (data := raw X) (w := lower X z) hn t (right_box hr),
        readGain_eq (data := raw X) (w := lower X z) hn t (left_box hr), coreJ, cutGain_raw,
        cutGain_raw]
      ring
  have h := hq.congr e₁ e₂
  obtain ⟨hj, he⟩ := cutGain_const s r (-(r : ℤ)) (r / 8) hw hi
  refine ⟨h.symm.comp measurable_id measurable_snd, h.comp measurable_id measurable_snd, ?_,
    (cutGain_meas _ _ _).sub (cutGain_meas _ _ _), (cutGain_meas _ _ _).sub (cutGain_meas _ _ _),
    ?_⟩
  · unfold coreJ
    rw [integral_sub hi hj, he, sub_self]
  · have hm : Measurable (innerStep r) :=
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    exact (hm.comp measurable_fst).aemeasurable

end Law

end TetrominoDeposition.Mix.Double
