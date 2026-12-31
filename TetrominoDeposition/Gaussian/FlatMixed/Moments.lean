/-
Le Chen. Second-moment bounds and integrability for the flat profile from F01
(`FlatSpatialMoments` via `spatialOscillation` at q = 2), elementary product integrability and
a root-free AM-GM bound for product integrals, and spatial translation invariance of the flat
score profile in law via `Cell.score_field_law`.
-/
module

public import TetrominoDeposition.Gaussian.FlatMixedTarget
import TetrominoDeposition.Cell.SpatialOscillationClosure
import TetrominoDeposition.Cell.SpatialOscillationSplit
import TetrominoDeposition.Cell.ScoreFieldLaw
import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

universe u

namespace TetrominoDeposition.Gaussian

open Graphical Cell Endgame

namespace FlatProof

lemma offered_measurable {A : Finset ℤ} (hA : A.Nonempty) (f : ℤ → ℝ) :
    Measurable (offered A hA f) := by
  have h := Finset.measurable_sup' hA (f := fun i (Y : Profile ℝ) => Y i + f i)
    (fun i _ => by fun_prop)
  convert h using 1
  funext Y
  exact (Finset.sup'_apply hA (fun i (Y : Profile ℝ) => Y i + f i) Y).symm

/-- Product integrability from integrability of the two squares. -/
lemma integrable_mul_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a b : Ω → ℝ}
    (ha : AEStronglyMeasurable a P) (hb : AEStronglyMeasurable b P)
    (ha2 : Integrable (fun ω => (a ω) ^ 2) P) (hb2 : Integrable (fun ω => (b ω) ^ 2) P) :
    Integrable (fun ω => a ω * b ω) P := by
  have hmul : AEStronglyMeasurable (fun ω => a ω * b ω) P := ha.mul hb
  refine (ha2.add hb2).mono' hmul (Eventually.of_forall fun ω => ?_)
  change ‖a ω * b ω‖ ≤ a ω ^ 2 + b ω ^ 2
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|a ω| - |b ω|), sq_abs (a ω), sq_abs (b ω)]

lemma amgm_raw {x y r : ℝ} (hr : 0 < r) :
    2 * r * (x * y) ≤ r ^ 2 * x ^ 2 + y ^ 2 := by
  have hrle : 0 ≤ r := le_of_lt hr
  nlinarith [sq_nonneg (r * x - y), hrle]

/-- Root-free product-integral bound: for every `r > 0`,
`2 r |E(a b)| ≤ r² E(a²) + E(b²)` scaled by the square bounds `A, B`. -/
lemma integral_mul_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a b : Ω → ℝ}
    {A B : ℝ}
    (ha : AEStronglyMeasurable a P) (hb : AEStronglyMeasurable b P)
    (ha2 : Integrable (fun ω => (a ω) ^ 2) P) (hb2 : Integrable (fun ω => (b ω) ^ 2) P)
    (hA : (∫ ω, (a ω) ^ 2 ∂P) ≤ A) (hB : (∫ ω, (b ω) ^ 2 ∂P) ≤ B)
    {r : ℝ} (hr : 0 < r) :
    2 * r * |∫ ω, a ω * b ω ∂P| ≤ r ^ 2 * A + B := by
  have hab := integrable_mul_of_sq ha hb ha2 hb2
  have hl_int : Integrable (fun ω => 2 * r * |a ω * b ω|) P := hab.abs.const_mul (2 * r)
  have hr_int : Integrable (fun ω => r ^ 2 * (a ω) ^ 2 + (b ω) ^ 2) P := (ha2.const_mul (r ^ 2)).add hb2
  have hpt : ∀ ω, 2 * r * |a ω * b ω| ≤ r ^ 2 * (a ω) ^ 2 + (b ω) ^ 2 := by
    intro ω
    rw [abs_mul]
    exact (amgm_raw hr).trans_eq (by rw [sq_abs, sq_abs])
  have hmono := integral_mono hl_int hr_int hpt
  rw [integral_const_mul, integral_add (ha2.const_mul (r ^ 2)) hb2, integral_const_mul] at hmono
  have habs : |∫ ω, a ω * b ω ∂P| ≤ ∫ ω, |a ω * b ω| ∂P := abs_integral_le_integral_abs
  have hmul := mul_le_mul_of_nonneg_left habs (show (0 : ℝ) ≤ 2 * r by positivity)
  have hrB : r ^ 2 * (∫ ω, (a ω) ^ 2 ∂P) ≤ r ^ 2 * A := mul_le_mul_of_nonneg_left hA (sq_nonneg r)
  linarith only [hmono, hmul, hrB, hB]

/-- Divided form of `integral_mul_bound`: `|E(ab)| ≤ (r A + r⁻¹ B)/2`. -/
lemma integral_mul_bound' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a b : Ω → ℝ}
    {A B : ℝ}
    (ha : AEStronglyMeasurable a P) (hb : AEStronglyMeasurable b P)
    (ha2 : Integrable (fun ω => (a ω) ^ 2) P) (hb2 : Integrable (fun ω => (b ω) ^ 2) P)
    (hA : (∫ ω, (a ω) ^ 2 ∂P) ≤ A) (hB : (∫ ω, (b ω) ^ 2 ∂P) ≤ B)
    {r : ℝ} (hr : 0 < r) :
    |∫ ω, a ω * b ω ∂P| ≤ (r * A + r⁻¹ * B) / 2 := by
  have h := integral_mul_bound ha hb ha2 hb2 hA hB hr
  have h2r : (0 : ℝ) < 2 * r := by positivity
  refine le_of_mul_le_mul_left ?_ h2r
  have hR : 2 * r * ((r * A + r⁻¹ * B) / 2) = r ^ 2 * A + B := by
    field_simp <;> ring
  rw [hR]
  exact h

/-- Squared oscillation moments with one constant, for `SpatialMoments`
fields with constant `K`. -/
structure OscSq (K : ℕ → ℝ) (C : ℝ) : Prop where
  sq_int : ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {prof : Ω → Profile ℝ}, SpatialMoments P prof K → ∀ (n : ℕ) (y : ℤ), 1 ≤ n →
    Integrable (fun ω => (oscillation n y (prof ω)) ^ 2) P
  sq_le : ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {prof : Ω → Profile ℝ}, SpatialMoments P prof K → ∀ (n : ℕ) (y : ℤ), 1 ≤ n →
    (∫ ω, (oscillation n y (prof ω)) ^ 2 ∂P) ≤ C * (n : ℝ)

lemma exists_oscSq {α : unitInterval} (hmom : FlatSpatialMoments.{u} α) :
    ∃ (K : ℕ → ℝ) (C : ℝ), 0 < C ∧ OscSq.{u} K C := by
  obtain ⟨K, hK⟩ := hmom
  obtain ⟨C, hC, hosc⟩ := spatialOscillation.{u}.1 K 2 (by norm_num)
  have hrpow2 (x : ℝ) : x ^ (2 : ℝ) = x ^ 2 := by norm_num
  refine ⟨K, C, hC, ?_⟩
  constructor
  · intro Ω _ P _ prof hsp n y hn
    have hm := (hosc Ω P prof hsp n hn y).2.1
    simpa only [hrpow2, sq_abs] using hm
  · intro Ω _ P _ prof hsp n y hn
    have hm := (hosc Ω P prof hsp n hn y).2.2
    simpa only [hrpow2, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)] using hm

/-- Squared integral domination by an integrable squared majorant `G²`. -/
lemma sq_dom_bound {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) {D G : Ω → ℝ}
    (hDmeas : AEStronglyMeasurable D P) (hGfin : Integrable (fun ω => (G ω) ^ 2) P)
    (hpt : ∀ ω, |D ω| ≤ |G ω|) (C : ℝ) (hCbound : (∫ ω, (G ω) ^ 2 ∂P) ≤ C) :
    Integrable (fun ω => (D ω) ^ 2) P ∧ (∫ ω, (D ω) ^ 2 ∂P) ≤ C := by
  have hDsq : ∀ ω, (D ω) ^ 2 ≤ (G ω) ^ 2 := by
    intro ω
    nlinarith [sq_abs (D ω), sq_abs (G ω), hpt ω, abs_nonneg (D ω), abs_nonneg (G ω)]
  have hDpow : AEStronglyMeasurable (fun ω => (D ω) ^ 2) P := by
    have h := hDmeas.mul hDmeas
    convert h using 1
    funext ω
    simp [pow_two]
  have hDint : Integrable (fun ω => (D ω) ^ 2) P :=
    hGfin.mono' hDpow
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hDsq ω)
  exact ⟨hDint, (integral_mono hDint hGfin hDsq).trans hCbound⟩

lemma diff_sq_bound {K : ℕ → ℝ} {C : ℝ} (hosq : OscSq.{u} K C) {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {prof : Ω → Profile ℝ}
    (hsp : SpatialMoments P prof K) (hmeas : ∀ i : ℤ, AEMeasurable (fun ω => prof ω i) P)
    {n : ℕ} (hn : 1 ≤ n) {x y : ℤ} (hl : y - (n : ℤ) ≤ x) (hr : x ≤ y + (n : ℤ)) :
    Integrable (fun ω => (prof ω x - prof ω y) ^ 2) P ∧
      (∫ ω, (prof ω x - prof ω y) ^ 2 ∂P) ≤ C * (n : ℝ) := by
  have ho_int := hosq.sq_int P hsp n y hn
  have hDmeas : AEStronglyMeasurable (fun ω => prof ω x - prof ω y) P := by
    have h := (hmeas x).sub (hmeas y)
    exact h.aestronglyMeasurable
  apply sq_dom_bound P hDmeas ho_int (C := C * (n : ℝ)) (G := fun ω => oscillation n y (prof ω))
  · intro ω
    rw [abs_of_nonneg (SpatialOscillation.osc_pos n y (prof ω))]
    exact SpatialOscillation.inside (prof ω) hl hr
  · exact hosq.sq_le P hsp n y hn

lemma offered_sub_zero_abs_le {A : Finset ℤ} (hA : A.Nonempty) (f : ℤ → ℝ) (Y : Profile ℝ)
    {m : ℕ} (hsub : A ⊆ Finset.Icc (-(m : ℤ)) 0) (hf : A.sup' hA f = 0) :
    |offered A hA f Y - Y 0| ≤ oscillation m 0 Y := by
  have hb (i : ℤ) (hi : i ∈ A) : |Y i - Y 0| ≤ oscillation m 0 Y := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hsub hi)
    exact SpatialOscillation.inside Y (by omega) (by omega)
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hA f
  have fi0 : f i₀ = 0 := by linarith only [hmax, hf]
  unfold offered
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hle1 := Finset.le_sup' (fun j => Y j + f j) hi₀
    have hlb := (abs_le.mp (hb i₀ hi₀)).1
    linarith only [hle1, hlb, fi0]
  · rw [sub_le_iff_le_add]
    apply Finset.sup'_le
    intro b hbm
    have hle := (abs_le.mp (hb b hbm)).2
    have hfb : f b ≤ 0 := by
      have := Finset.le_sup' f hbm
      linarith only [this, hf]
    linarith only [hle, hfb]

lemma offered_sq_bound {K : ℕ → ℝ} {C : ℝ} (hosq : OscSq.{u} K C) {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {prof : Ω → Profile ℝ}
    (hsp : SpatialMoments P prof K) (hmeas : ∀ i : ℤ, AEMeasurable (fun ω => prof ω i) P)
    {A : Finset ℤ} (hA : A.Nonempty) (f : ℤ → ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hsub : A ⊆ Finset.Icc (-(m : ℤ)) 0) (hf : A.sup' hA f = 0) :
    Integrable (fun ω => (offered A hA f (prof ω) - prof ω 0) ^ 2) P ∧
      (∫ ω, (offered A hA f (prof ω) - prof ω 0) ^ 2 ∂P) ≤ C * (m : ℝ) := by
  have ho_int := hosq.sq_int P hsp m 0 hm
  have hleft : AEStronglyMeasurable (fun ω => offered A hA f (prof ω) - prof ω 0) P := by
    have hoff : AEMeasurable (fun ω => offered A hA f (prof ω)) P :=
      (offered_measurable hA f).comp_aemeasurable (AEMeasurable.of_eval hmeas)
    exact (hoff.sub (hmeas 0)).aestronglyMeasurable
  apply sq_dom_bound P hleft ho_int (C := C * (m : ℝ)) (G := fun ω => oscillation m 0 (prof ω))
  · intro ω
    rw [abs_of_nonneg (SpatialOscillation.osc_pos m 0 (prof ω))]
    exact offered_sub_zero_abs_le hA f (prof ω) hsub hf
  · exact hosq.sq_le P hsp m 0 hm

/-- Profile-valued evaluation of a score field at one horizon, and its
relation to the translated score field. -/
def evalProfile (r : Time) (sf : ScoreField) : Profile ℝ :=
  fun z => (sf z (initialWindow r) .output 0).1

lemma evalProfile_measurable (r : Time) : Measurable (evalProfile r) :=
  Measurable.of_eval fun z => (measurable_pi_apply z).eval.eval.eval.fst

lemma profile_shift_ident {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} (hMC : MarkedClocks α P N B)
    (r : Time) (d : ℤ) :
    IdentDistrib
      (fun ω => (fun a => scoreFromZero N (marks ∘ B) .output 0 (a + d) r ω))
      (fun ω => (fun a => scoreFromZero N (marks ∘ B) .output 0 a r ω)) P P := by
  have he := (score_field_law (B := marks ∘ B) (cell_inputs hMC) d).comp (evalProfile_measurable r)
  exact he

lemma integral_profile_shift_eq {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} (hMC : MarkedClocks α P N B)
    (r : Time) (d : ℤ) {Ψ : Profile ℝ → ℝ} (hΨ : Measurable Ψ) :
    (∫ ω, Ψ (fun a => scoreFromZero N (marks ∘ B) .output 0 (a + d) r ω) ∂P) =
      ∫ ω, Ψ (fun a => scoreFromZero N (marks ∘ B) .output 0 a r ω) ∂P :=
  ((profile_shift_ident hMC r d).comp hΨ).integral_eq

end FlatProof

end TetrominoDeposition.Gaussian
