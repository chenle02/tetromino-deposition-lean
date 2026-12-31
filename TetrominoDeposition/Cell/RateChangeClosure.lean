/-
Le Chen. Rate change, the proof: the field with the extra launches and the field under the
density have the same laws of cells on every schedule through the ends of the boxes, hence the
same finite-dimensional laws, hence the same law. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.RateChangeLaws
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Probability.ProductMeasure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical Extra

universe u v

namespace Extra

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {N' : Ω' → Counts} {B' : Ω' → Bits}
  {t : ℕ → Time} {O : Finset Observation} {K : ℕ}

/-- A clock field as one family indexed by tag and time. -/
def spread (x : ClockField) (i : Tag × Time) : ℕ := x i.1 i.2

def gather (f : Tag × Time → ℕ) : ClockField := fun p u => f (p, u)

lemma spread_meas : Measurable spread :=
  Measurable.of_eval fun i => (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)

lemma gather_meas : Measurable gather :=
  Measurable.of_eval fun p => Measurable.of_eval fun u => measurable_pi_apply (p, u)

lemma cells_meas (t : ℕ → Time) : Measurable (cells t) := bins_meas fun _ => t

lemma added_meas (lam : Time) (O : Finset Observation) : Measurable (added lam O) :=
  Measurable.of_eval fun p => Measurable.of_eval fun u =>
    (measurable_pi_apply (lam * elapsed O p u)).comp (measurable_pi_apply p)

lemma density_meas (α : unitInterval) (lam : Time) (O : Finset Observation) :
    Measurable (density α lam O) := by
  unfold density
  refine ENNReal.measurable_ofReal.comp (Measurable.mul_const ?_ _)
  refine (Measurable.of_discrete (f := fun n : ℕ => (1 + (lam : ℝ)) ^ n)).comp ?_
  unfold count
  exact Finset.measurable_sum _ fun o _ => by fun_prop

lemma elapsed_zero (O : Finset Observation) (p : Tag) : elapsed O p 0 = 0 := by
  simp [elapsed]

lemma elapsed_mono (hO : Proper O) (p : Tag) : Monotone (elapsed O p) := by
  intro a b hab
  refine Finset.sum_le_sum fun o ho => ?_
  split_ifs
  · rcases le_total a o.2.1 with ha | ha
    · rw [min_eq_left (ha.trans (hO.1 o ho)), min_eq_left ha, tsub_self]
      exact zero_le
    · rw [min_eq_right ha, min_eq_right (ha.trans hab)]
      exact tsub_le_tsub_right (min_le_min_right _ hab) _
  · exact le_rfl

/-- The sum of a field and the extra launches starts at zero and is monotone. -/
lemma added_paths (hO : Proper O) (lam : Time) {x y : ClockField}
    (hx : ∀ p, x p 0 = 0 ∧ Monotone (x p)) (hy : ∀ p, y p 0 = 0 ∧ Monotone (y p)) (p : Tag) :
    (x + added lam O y) p 0 = 0 ∧ Monotone ((x + added lam O y) p) := by
  refine ⟨?_, fun a b hab => ?_⟩
  · simp [added, elapsed_zero, (hx p).1, (hy p).1]
  · exact add_le_add ((hx p).2 hab) ((hy p).2 (mul_le_mul_right (elapsed_mono hO p hab) lam))

/-- Two fields with the same laws of cells on every schedule through a given
finite set of times have the same law. -/
lemma spread_unique {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁}
    {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {X₁ : Ω₁ → ClockField}
    {X₂ : Ω₂ → ClockField} (m₁ : Measurable X₁) (m₂ : Measurable X₂)
    (p₁ : ∀ᵐ ω ∂μ₁, ∀ p, X₁ ω p 0 = 0 ∧ Monotone (X₁ ω p))
    (p₂ : ∀ᵐ ω ∂μ₂, ∀ p, X₂ ω p 0 = 0 ∧ Monotone (X₂ ω p)) (E : Finset Time)
    (hc : ∀ t : ℕ → Time, t 0 = 0 → Monotone t → (∀ e ∈ E, ∃ n, t n = e) →
      μ₁.map (fun ω => cells t (X₁ ω)) = μ₂.map (fun ω => cells t (X₂ ω))) :
    μ₁.map (fun ω => spread (X₁ ω)) = μ₂.map (fun ω => spread (X₂ ω)) := by
  have hl₁ : IsProjectiveLimit (μ₁.map (fun ω => spread (X₁ ω)))
      (fun I : Finset (Tag × Time) => μ₁.map (fun ω => I.restrict (spread (X₁ ω)))) :=
    isProjectiveLimit_map (X := fun i ω => spread (X₁ ω) i) (spread_meas.comp m₁).aemeasurable
  have hl₂ : IsProjectiveLimit (μ₂.map (fun ω => spread (X₂ ω)))
      (fun I : Finset (Tag × Time) => μ₂.map (fun ω => I.restrict (spread (X₂ ω)))) :=
    isProjectiveLimit_map (X := fun i ω => spread (X₂ ω) i) (spread_meas.comp m₂).aemeasurable
  have e : (fun I : Finset (Tag × Time) => μ₁.map (fun ω => I.restrict (spread (X₁ ω)))) =
      fun I => μ₂.map (fun ω => I.restrict (spread (X₂ ω))) := by
    funext I
    classical
    obtain ⟨t, h₀, ht, hr⟩ := schedule (I.image (·.2) ∪ E)
    have hI : ∀ i : I, ∃ n, t n = i.1.2 := fun i =>
      hr ⟨i.1.2, Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.2)⟩
    choose idx he using hI
    let f : (Tag × ℕ → ℕ) → (I → ℕ) := fun c i => reconstruct (fun k => c (i.1.1, k)) (idx i)
    have hf : Measurable f := by
      refine Measurable.of_eval fun i => ?_
      unfold f reconstruct
      fun_prop
    have hrec : ∀ x : ClockField, (∀ p, x p 0 = 0 ∧ Monotone (x p)) →
        I.restrict (spread x) = f (cells t x) := by
      intro x hx
      funext i
      change x i.1.1 i.1.2 = reconstruct (increments t (x i.1.1)) (idx i)
      rw [reconstruct_eq h₀ ht (hx i.1.1).1 (hx i.1.1).2, he]
    have r₁ : (fun ω => I.restrict (spread (X₁ ω))) =ᵐ[μ₁] fun ω => f (cells t (X₁ ω)) := by
      filter_upwards [p₁] with ω hω using hrec _ hω
    have r₂ : (fun ω => I.restrict (spread (X₂ ω))) =ᵐ[μ₂] fun ω => f (cells t (X₂ ω)) := by
      filter_upwards [p₂] with ω hω using hrec _ hω
    have c₁ : μ₁.map (fun ω => f (cells t (X₁ ω))) = (μ₁.map (fun ω => cells t (X₁ ω))).map f :=
      (Measure.map_map hf ((cells_meas t).comp m₁)).symm
    have c₂ : μ₂.map (fun ω => f (cells t (X₂ ω))) = (μ₂.map (fun ω => cells t (X₂ ω))).map f :=
      (Measure.map_map hf ((cells_meas t).comp m₂)).symm
    rw [Measure.map_congr r₁, Measure.map_congr r₂, c₁, c₂,
      hc t h₀ ht fun e he => hr ⟨e, Finset.mem_union_right _ he⟩]
  rw [e] at hl₁
  exact hl₁.unique hl₂

/-- On a schedule through the ends of the boxes, the cells of the field under
the density and the cells of the field with the extra launches have the same
law: independent Poisson variables at the new rates. -/
lemma cells_laws (h : MarkedClocks α P N B) (h' : MarkedClocks α P' N' B') (lam : Time)
    (hO : Proper O) (ht : Monotone t) (hg : OnGrid t O K) :
    (P.withDensity fun ω => density α lam O (clocksOf N B ω)).map
        (fun ω => cells t (clocksOf N B ω)) =
      (P.prod P').map (fun z : Ω × Ω' =>
        cells t (clocksOf N B z.1 + added lam O (clocksOf N' B' z.2))) := by
  have m1 : Measurable (fun ω => cells t (clocksOf N B ω)) := (cells_meas t).comp (clocks_meas h)
  have m2 : Measurable (fun z : Ω × Ω' =>
      cells t (clocksOf N B z.1 + added lam O (clocksOf N' B' z.2))) :=
    (cells_meas t).comp (((clocks_meas h).comp measurable_fst).add
      ((added_meas lam O).comp ((clocks_meas h').comp measurable_snd)))
  have mp : ∀ (S : Finset (Tag × ℕ)) (A : Tag × ℕ → Set ℕ),
      MeasurableSet (Set.pi (S : Set (Tag × ℕ)) A) := fun S A =>
    MeasurableSet.pi S.countable_toSet fun _ _ => .of_discrete
  refine (Measure.eq_infinitePi (μ := fun q => poissonMeasure (rate α lam t O q)) ?_).trans
    (Measure.eq_infinitePi _ ?_).symm
  · intro S A _
    rw [Measure.map_apply m1 (mp S A), withDensity_apply _ (m1 (mp S A)),
      ← lintegral_indicator (m1 (mp S A))]
    refine (lintegral_congr fun ω => ?_).trans (tilted_cells h lam hO ht hg S A)
    by_cases hω : cells t (clocksOf N B ω) ∈ Set.pi (S : Set (Tag × ℕ)) A <;>
      simp [Set.indicator, hω]
  · intro S A _
    rw [Measure.map_apply m2 (mp S A)]
    exact added_cells h h' lam ht hg S A

end Extra

/-- L:power-rate, the change of rate (Chapter 15). -/
theorem rateChange : RateChange.{u, v} := by
  intro α Ω _ P _ N B h Ω' _ P' _ N' B' h' lam O hO F hF
  classical
  have mX : Measurable (clocksOf N B) := clocks_meas h
  have mZ : Measurable (fun z : Ω × Ω' =>
      clocksOf N B z.1 + added lam O (clocksOf N' B' z.2)) :=
    (mX.comp measurable_fst).add ((added_meas lam O).comp ((clocks_meas h').comp measurable_snd))
  have md : Measurable (fun ω => density α lam O (clocksOf N B ω)) :=
    (density_meas α lam O).comp mX
  let E : Finset Time := O.image (·.2.1) ∪ O.image (·.2.2)
  have grid : ∀ t : ℕ → Time, Monotone t → (∀ e ∈ E, ∃ n, t n = e) → ∃ K, OnGrid t O K :=
    fun t ht hE => onGrid_exists ht hO fun o ho =>
      ⟨hE _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ho)),
        hE _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ho))⟩
  have mass : ∫⁻ ω, density α lam O (clocksOf N B ω) ∂P = 1 := by
    obtain ⟨t, -, ht, hr⟩ := schedule E
    obtain ⟨K, hg⟩ := grid t ht fun e he => hr ⟨e, he⟩
    simpa using tilted_cells h lam hO ht hg ∅ fun _ => univ
  have : IsFiniteMeasure (P.withDensity fun ω => density α lam O (clocksOf N B ω)) :=
    isFiniteMeasure_withDensity (by rw [mass]; exact ENNReal.one_ne_top)
  have key := spread_unique (μ₁ := P.withDensity fun ω => density α lam O (clocksOf N B ω))
    (μ₂ := P.prod P') mX mZ
    ((withDensity_absolutelyContinuous P _).ae_le (field_paths h))
    (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (field_paths h),
        Measure.quasiMeasurePreserving_snd.ae (field_paths h')] with z h1 h2
      exact added_paths hO lam h1 h2)
    E fun t _ ht hE => by
      obtain ⟨K, hg⟩ := grid t ht hE
      exact cells_laws h h' lam hO ht hg
  calc ∫⁻ z, F (fieldOf (N z.1) (B z.1) + added lam O (fieldOf (N' z.2) (B' z.2))) ∂(P.prod P')
      = ∫⁻ f, F (gather f) ∂((P.prod P').map fun z : Ω × Ω' =>
          spread (clocksOf N B z.1 + added lam O (clocksOf N' B' z.2))) :=
        (lintegral_map (hF.comp gather_meas) (spread_meas.comp mZ)).symm
    _ = ∫⁻ f, F (gather f) ∂((P.withDensity fun ω => density α lam O (clocksOf N B ω)).map
          fun ω => spread (clocksOf N B ω)) := by rw [key]
    _ = ∫⁻ ω, F (clocksOf N B ω) ∂(P.withDensity fun ω => density α lam O (clocksOf N B ω)) :=
        lintegral_map (hF.comp gather_meas) (spread_meas.comp mX)
    _ = ∫⁻ ω, F (fieldOf (N ω) (B ω)) * density α lam O (fieldOf (N ω) (B ω)) ∂P := by
        refine (lintegral_withDensity_eq_lintegral_mul P md (hF.comp mX)).trans ?_
        exact lintegral_congr fun ω => mul_comm _ _

end TetrominoDeposition.Cell
