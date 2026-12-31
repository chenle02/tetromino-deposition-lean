/-
Le Chen. The agreement on enlarged windows in the form used by the proofs: outputs on rational
sites, a bad event, and copies with the law of the kernel. An expectation over a copy and the
input is the expectation over the kernel and the input. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Output
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function

namespace TetrominoDeposition.Goe.Jump

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]

/-- The path with a drift. -/
def tilt (H : ℝ → ℝ) (θ : ℝ) : ℝ → ℝ := fun x => H x + θ * x

lemma tilt_continuous {H : ℝ → ℝ} (hH : Continuous H) (θ : ℝ) : Continuous (tilt H θ) := by
  unfold tilt
  fun_prop

@[simp] lemma tilt_zero (H : ℝ → ℝ) : tilt H 0 = H := by
  ext x
  simp [tilt]

lemma tilt_measurable {α : Type*} [MeasurableSpace α] {H : α → ℝ → ℝ} (hH : Measurable H) (θ : ℝ) :
    Measurable fun p => tilt (H p) θ :=
  measurable_pi_iff.2 fun x => ((measurable_pi_apply x).comp hH).add_const _

/-- One kernel k and n independent copies with the law of the kernel K of duration h. Off the event
N the outputs of k on the intervals [a_i,b_i] are those of the copies on the enlarged windows. -/
structure Coupled {T : Type} [MeasurableSpace T] (U : Measure T) (P : Measure Ω)
    (K : Ω → ℝ → ℝ → ℝ) (B : S → ℝ → ℝ) (θ ρ : ℝ) {n : ℕ} (a b : Fin n → ℝ)
    (k : T → ℝ → ℝ → ℝ) (copy : Fin n → T → ℝ → ℝ → ℝ) (N : Set (T × S)) : Prop where
  cont : ∀ τ, Continuous (uncurry (k τ))
  copyCont : ∀ i τ, Continuous (uncurry (copy i τ))
  law : IdentDistrib k K U P
  copyLaw : ∀ i, IdentDistrib (copy i) K U P
  indep : iIndepFun copy U
  agree : ∀ p ∉ N, ∀ i, ∀ y ∈ Icc (a i) (b i), ratOutput (k p.1) univ (tilt (B p.2) θ) y =
    ratOutput (copy i p.1) (Icc (a i - ρ) (b i + ρ)) (tilt (B p.2) θ) y

/-- The local agreement gives such a coupling, with a small bad event. -/
theorem exists_coupled {P : Measure Ω} {K : ℝ → Ω → ℝ → ℝ → ℝ} {Q : Measure S} {B : S → ℝ → ℝ}
    (hB : ∀ σ, Continuous (B σ)) {m : ℕ} {A : ℝ} (hK : LocalAgreement P K Q B m A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ h θ M R : ℝ, 0 < h → h ≤ 1 → |θ| ≤ A → 1 ≤ M → 1 ≤ R →
      ∀ (n : ℕ) (a b : Fin n → ℝ), n ≤ m →
        (∀ i, a i ≤ b i ∧ b i - a i ≤ M * h ^ (2 / 3 : ℝ)) →
        (Pairwise fun i j => Disjoint
          (Icc (a i - R * h ^ (2 / 3 : ℝ)) (b i + R * h ^ (2 / 3 : ℝ)))
          (Icc (a j - R * h ^ (2 / 3 : ℝ)) (b j + R * h ^ (2 / 3 : ℝ)))) →
        ∃ (T : Type) (_ : MeasurableSpace T) (U : Measure T) (_ : IsProbabilityMeasure U)
          (k : T → ℝ → ℝ → ℝ) (copy : Fin n → T → ℝ → ℝ → ℝ) (N : Set (T × S)),
          Coupled U P (K h) B θ (R * h ^ (2 / 3 : ℝ)) a b k copy N ∧
          (U.prod Q) N ≤ ENNReal.ofReal (C * (M + 1) * Real.exp (-(c * R ^ c))) := by
  obtain ⟨C, c, hC, hc, H⟩ := hK
  refine ⟨C, c, hC, hc, fun h θ M R h0 h1 hθ hM hR n a b hn hab hd => ?_⟩
  obtain ⟨T, mT, U, pU, k, copy, c1, c2, l1, l2, ind, bad⟩ :=
    H h θ M R h0 h1 hθ hM hR n a b hn hab hd
  refine ⟨T, mT, U, pU, k, copy, _, ⟨c1, c2, l1, l2, ind, fun p hp i y hy => ?_⟩, bad⟩
  have e := not_not.1 hp i y hy
  have ct := tilt_continuous (hB p.2) θ
  have r0 : 0 < R * h ^ (2 / 3 : ℝ) := by positivity
  have w : a i - R * h ^ (2 / 3 : ℝ) < b i + R * h ^ (2 / 3 : ℝ) := by linarith [(hab i).1]
  have e1 := full_eq_rat (c1 p.1) ct y
  have e2 := window_eq_rat (fine_Icc w) (c2 i p.1) ct y
  exact e1.symm.trans (e.trans e2)

/-- The law of an almost everywhere measurable kernel with the input is the product law. -/
lemma pair_map {T : Type} [MeasurableSpace T] {U : Measure T} [IsProbabilityMeasure U]
    {Q : Measure S} [IsProbabilityMeasure Q] {k : T → ℝ → ℝ → ℝ} (h : AEMeasurable k U) :
    AEMeasurable (fun p : T × S => (k p.1, p.2)) (U.prod Q) ∧
      (U.prod Q).map (fun p : T × S => (k p.1, p.2)) = (U.map k).prod Q := by
  have e : (fun p : T × S => (k p.1, p.2)) =ᵐ[U.prod Q] fun p => (h.mk k p.1, p.2) := by
    have := (Measure.quasiMeasurePreserving_fst (μ := U) (ν := Q)).ae_eq_comp h.ae_eq_mk
    filter_upwards [this] with p hp
    simp only [comp_apply] at hp
    rw [hp]
  have m : Measurable fun p : T × S => (h.mk k p.1, p.2) :=
    (h.measurable_mk.comp measurable_fst).prodMk measurable_snd
  refine ⟨⟨_, m, e⟩, ?_⟩
  rw [Measure.map_congr e, Measure.map_congr h.ae_eq_mk]
  have := Measure.map_prod_map U Q h.measurable_mk measurable_id
  rw [Measure.map_id] at this
  exact this.symm

/-- A copy with the input has the law of the kernel with the input. -/
theorem joint_law {T : Type} [MeasurableSpace T] {U : Measure T} [IsProbabilityMeasure U]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
    {k : T → ℝ → ℝ → ℝ} {K : Ω → ℝ → ℝ → ℝ} (h : IdentDistrib k K U P) :
    IdentDistrib (fun p : T × S => (k p.1, p.2)) (fun p : Ω × S => (K p.1, p.2))
      (U.prod Q) (P.prod Q) :=
  ⟨(pair_map h.aemeasurable_fst).1, (pair_map h.aemeasurable_snd).1, by
    rw [(pair_map h.aemeasurable_fst).2, (pair_map h.aemeasurable_snd).2, h.map_eq]⟩

section Transfer

variable {T : Type} [MeasurableSpace T] {U : Measure T} [IsProbabilityMeasure U]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {k : T → ℝ → ℝ → ℝ} {K : Ω → ℝ → ℝ → ℝ} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E]

lemma transfer_integral [NormedSpace ℝ E] (h : IdentDistrib k K U P) {F : (ℝ → ℝ → ℝ) × S → E}
    (mF : Measurable F) :
    ∫ p : T × S, F (k p.1, p.2) ∂U.prod Q = ∫ p : Ω × S, F (K p.1, p.2) ∂P.prod Q :=
  ((joint_law h).comp mF).integral_eq

lemma transfer_norm [SecondCountableTopology E] (h : IdentDistrib k K U P)
    {F : (ℝ → ℝ → ℝ) × S → E} (mF : Measurable F) :
    eLpNorm (fun p : T × S => F (k p.1, p.2)) 2 (U.prod Q) =
      eLpNorm (fun p : Ω × S => F (K p.1, p.2)) 2 (P.prod Q) :=
  ((joint_law h).comp mF).eLpNorm_eq 2

end Transfer

/-- Independent pairs, for copies that are measurable almost everywhere. -/
theorem pairs_independent₀ {T S ι : Type} [MeasurableSpace T] [MeasurableSpace S] [Fintype ι]
    {U : Measure T} {Q : Measure S} [IsProbabilityMeasure U] [IsProbabilityMeasure Q]
    {κ β : ι → Type} [∀ i, MeasurableSpace (κ i)] [∀ i, MeasurableSpace (β i)]
    {f : ∀ i, T → κ i} {g : ∀ i, S → β i} (mf : ∀ i, AEMeasurable (f i) U)
    (mg : ∀ i, Measurable (g i)) (hf : iIndepFun f U) (hg : iIndepFun g Q) :
    iIndepFun (fun i (p : T × S) => (f i p.1, g i p.2)) (U.prod Q) := by
  have h1 := pairs_independent (fun i => (mf i).measurable_mk) mg
    (hf.congr fun i => (mf i).ae_eq_mk) hg
  refine h1.congr fun i => ?_
  have := (Measure.quasiMeasurePreserving_fst (μ := U) (ν := Q)).ae_eq_comp (mf i).ae_eq_mk
  filter_upwards [this] with p hp
  simp only [comp_apply] at hp
  rw [hp]

end TetrominoDeposition.Goe.Jump
