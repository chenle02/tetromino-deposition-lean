/-
Le Chen. The set of successes and its conditional probability. The collection is drawn
from a finite list L; for good clocks and seeds one collection in L is right for all systems.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Actual
public import TetrominoDeposition.Shells.Lines.Choice
public import TetrominoDeposition.Shells.Lines.Half
public import TetrominoDeposition.Shells.Lines.Inputs

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ)
open Insertion

universe v

variable {ι I : Type} [Fintype ι] [Fintype I] {k₀ : ℕ} {read : Reader} {k : Request → Rule}
  {q : I → Request} {o : I → Origin}

/-- The successes: allowed lines, a collection in the list which is right and applies, good old
clocks, and no failure of a single change. -/
def successes (ι : Type) (read : Reader) (k : Request → Rule) (q : I → Request) (o : I → Origin)
    (L : Finset (Finset I)) (T : Set (Clock × Seeds I)) (O : Set Clock)
    (R : Set (Clock × (Fin k₀ → Datum) × Seeds I × Finset I)) (B : Set (Fin k₀ → Datum)) :
    Set ((ι → Clock) × (Fin k₀ → Datum) × Seeds I × Finset I) :=
  {w | w.2.1 ∈ B ∧ w.2.2.2 ∈ L ∧ ∀ i, (w.1 i,w.2) ∈ R ∧
    Applies read k q o w.2.2.2 (w.1 i).1 w.2.2.1 ∧ w.1 i ∈ O ∧ (w.1 i,w.2.2.1) ∉ T}

variable {L : Finset (Finset I)} {T : Set (Clock × Seeds I)} {O : Set Clock}
  {R : Set (Clock × (Fin k₀ → Datum) × Seeds I × Finset I)} {B : Set (Fin k₀ → Datum)}

theorem successes_meas (hs : Sampling.{v} read k q) (hT : MeasurableSet T) (hO : MeasurableSet O)
    (hR : MeasurableSet R) (hB : MeasurableSet B) :
    MeasurableSet (successes ι read k q o L T O R B) := by
  have hJ : Measurable fun w : (ι → Clock) × (Fin k₀ → Datum) × Seeds I × Finset I => w.2.2.2 :=
    measurable_snd.snd.snd
  have hx : Measurable fun w : (ι → Clock) × (Fin k₀ → Datum) × Seeds I × Finset I => w.2.2.1 :=
    measurable_snd.snd.fst
  have hZ (i : ι) : Measurable
      fun w : (ι → Clock) × (Fin k₀ → Datum) × Seeds I × Finset I => w.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have hap (i : ι) : MeasurableSet {w : (ι → Clock) × (Fin k₀ → Datum) × Seeds I × Finset I |
      Applies read k q o w.2.2.2 (w.1 i).1 w.2.2.1} := by
    have : {w : (ι → Clock) × (Fin k₀ → Datum) × Seeds I × Finset I |
        Applies read k q o w.2.2.2 (w.1 i).1 w.2.2.1} =
        ⋃ J : Finset I, {w | w.2.2.2 = J} ∩ {w | Applies read k q o J (w.1 i).1 w.2.2.1} := by
      ext w; simp
    rw [this]
    refine .iUnion fun J => (hJ (MeasurableSet.of_discrete (s := {J}))).inter ?_
    exact (applies_meas hs o J).preimage
      ((measurable_subtypeVal.comp (hZ i)).prodMk hx)
  have h₁ : MeasurableSet {w : (ι → Clock) × (Fin k₀ → Datum) × Seeds I × Finset I |
      w.2.1 ∈ B} := measurable_snd.fst hB
  have h₂ : MeasurableSet {w : (ι → Clock) × (Fin k₀ → Datum) × Seeds I × Finset I |
      w.2.2.2 ∈ L} := hJ (MeasurableSet.of_discrete (s := {J | J ∈ L}))
  have h₃ (i : ι) : MeasurableSet {w : (ι → Clock) × (Fin k₀ → Datum) × Seeds I × Finset I |
      (w.1 i,w.2) ∈ R ∧ Applies read k q o w.2.2.2 (w.1 i).1 w.2.2.1 ∧ w.1 i ∈ O ∧
        (w.1 i,w.2.2.1) ∉ T} :=
    (((hZ i).prodMk measurable_snd) hR).inter ((hap i).inter
      ((hZ i hO).inter (((hZ i).prodMk hx) hT).compl))
  have h₄ : successes ι read k q o L T O R B =
      {w | w.2.1 ∈ B} ∩ ({w | w.2.2.2 ∈ L} ∩ ⋂ i, {w | (w.1 i,w.2) ∈ R ∧
        Applies read k q o w.2.2.2 (w.1 i).1 w.2.2.1 ∧ w.1 i ∈ O ∧ (w.1 i,w.2.2.1) ∉ T}) := by
    ext w; simp [successes]
  rw [h₄]
  exact h₁.inter (h₂.inter (.iInter h₃))

/-- The systems for which some single change fails. -/
def someFail (ι : Type) (T : Set (Clock × Seeds I)) : Set ((ι → Clock) × Seeds I) :=
  {w | ∃ i, (w.1 i,w.2) ∈ T}

omit [Fintype I] in
theorem someFail_meas (hT : MeasurableSet T) : MeasurableSet (someFail ι T) := by
  have : someFail ι T = ⋃ i, (fun w : (ι → Clock) × Seeds I => (w.1 i,w.2)) ⁻¹' T := by
    ext w; simp [someFail]
  rw [this]
  exact .iUnion fun i => (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd) hT

theorem success (hs : Sampling.{v} read k q) (hL : L.Nonempty) (hT : MeasurableSet T)
    (hO : MeasurableSet O) (hR : MeasurableSet R) (hB : MeasurableSet B) {Z : ι → Clock}
    (h₁ : ∀ i, Z i ∈ O) (h₂ : Z ∈ passing (uniforms I) (someFail ι T))
    (h₃ : ∀ᵐ x ∂uniforms I, ∀ i, ∀ J ∈ L, Applies read k q o J (Z i).1 x) {l : Fin k₀ → Datum}
    (hl : l ∈ B) (h₄ : ∀ x, (∀ i, ∀ J ∈ L, Applies read k q o J (Z i).1 x) →
      ∃ J ∈ L, ∀ i, (Z i,l,x,J) ∈ R) :
    2⁻¹*(L.card:ℝ≥0∞)⁻¹ ≤ ((uniforms I).prod (drawn L))
      {x | (Z,l,x) ∈ successes ι read k q o L T O R B} := by
  have hm : MeasurableSet {x : Seeds I | (Z,x) ∉ someFail ι T ∧
      ∀ i, ∀ J ∈ L, Applies read k q o J (Z i).1 x} := by
    have g₁ : MeasurableSet {x : Seeds I | (Z,x) ∈ someFail ι T} :=
      measurable_prodMk_left (someFail_meas (ι := ι) hT)
    have g₂ (i : ι) (J : Finset I) : MeasurableSet {x : Seeds I | Applies read k q o J (Z i).1 x} :=
      (applies_meas hs o J).preimage measurable_prodMk_left
    have g₃ : {x : Seeds I | (Z,x) ∉ someFail ι T ∧ ∀ i, ∀ J ∈ L, Applies read k q o J (Z i).1 x} =
        {x | (Z,x) ∈ someFail ι T}ᶜ ∩ ⋂ i, ⋂ J ∈ L, {x | Applies read k q o J (Z i).1 x} := by
      ext x; simp
    rw [g₃]
    exact g₁.compl.inter (.iInter fun i => L.measurableSet_biInter fun J _ => g₂ i J)
  refine choice_success hL (measurable_prodMk_left
    (measurable_prodMk_left (successes_meas hs hT hO hR hB))) hm ?_ ?_
  · refine (passing_success (someFail_meas hT) h₂).trans (measure_mono_ae ?_)
    filter_upwards [h₃] with x h hx
    exact ⟨hx,h⟩
  · rintro x ⟨hx,ha⟩
    obtain ⟨J,hJ,h⟩ := h₄ x ha
    exact ⟨J,hJ,hl,hJ,fun i => ⟨h i,ha i J hJ,h₁ i,fun hi => hx ⟨i,hi⟩⟩⟩

/-- The input event: good old clocks, and conditional failure less than 1/2. -/
theorem input_large {Θ : Measure (ι → Clock)} [IsProbabilityMeasure Θ] (hT : MeasurableSet T)
    (hO : MeasurableSet O) {η₁ η₂ η : ℝ} (hc : Fintype.card ι ≤ 4)
    (h₁ : ∀ i, Θ.real {Z | Z i ∉ O} ≤ η₁)
    (h₂ : ∀ i, (Θ.prod (uniforms I)).real {w | (w.1 i,w.2) ∈ T} ≤ η₂) (h₀ : 0 ≤ η₁) (h₀' : 0 ≤ η₂)
    (hη : 4*η₁+8*η₂ ≤ η) :
    MeasurableSet ({Z : ι → Clock | ∀ i, Z i ∈ O} ∩ passing (uniforms I) (someFail ι T)) ∧
      1-η ≤ Θ.real ({Z : ι → Clock | ∀ i, Z i ∈ O} ∩ passing (uniforms I) (someFail ι T)) := by
  have hc' : (Fintype.card ι:ℝ) ≤ 4 := by exact_mod_cast hc
  have hmO : MeasurableSet {Z : ι → Clock | ∀ i, Z i ∈ O} := by
    have : {Z : ι → Clock | ∀ i, Z i ∈ O} = ⋂ i, (fun Z : ι → Clock => Z i) ⁻¹' O := by
      ext Z; simp
    rw [this]
    exact .iInter fun i => measurable_pi_apply i hO
  have hmP := passing_meas (ρ := uniforms I) (someFail_meas (ι := ι) hT)
  refine ⟨hmO.inter hmP,?_⟩
  have h₃ : (Θ.prod (uniforms I)).real (someFail ι T) ≤ (8*η₂)/2 := by
    have : someFail ι T = ⋃ i, {w : (ι → Clock) × Seeds I | (w.1 i,w.2) ∈ T} := by
      ext w; simp [someFail]
    rw [this]
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ => h₂ i).trans ?_)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    nlinarith
  have h₄ := passing_real (Θ := Θ) (someFail_meas hT) h₃
  have h₅ : Θ.real {Z : ι → Clock | ∀ i, Z i ∈ O}ᶜ ≤ 4*η₁ := by
    have : {Z : ι → Clock | ∀ i, Z i ∈ O}ᶜ = ⋃ i, {Z : ι → Clock | Z i ∉ O} := by
      ext Z; simp
    rw [this]
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ => h₁ i).trans ?_)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    nlinarith
  have h₆ : Θ.real (passing (uniforms I) (someFail ι T)) ≤
      Θ.real ({Z : ι → Clock | ∀ i, Z i ∈ O} ∩ passing (uniforms I) (someFail ι T))+
        Θ.real {Z : ι → Clock | ∀ i, Z i ∈ O}ᶜ := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro Z hZ
    by_cases h : ∀ i, Z i ∈ O
    · exact .inl ⟨h,hZ⟩
    · exact .inr h
  linarith

end TetrominoDeposition.Shells.Lines
