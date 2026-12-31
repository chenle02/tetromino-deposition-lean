/-
Le Chen. Measurable observations and transfer of real-order moments. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleLocalRadius
public import TetrominoDeposition.Endgame.TripleFarLaws

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.Physical

open Graphical

section Transport

variable {S : Type*} [MeasurableSpace S] {ρ : Measure S} {ι : Type}

/-- A measurable coordinate read after a map known only up to null sets. -/
lemma coordinate_map {T : Type*} [MeasurableSpace T] {σ : Measure T} {f : S → T}
    (hf : HasLaw f σ ρ) {p : T → ι → ℝ} (hp : Measurable p) (i : ι) :
    (σ.map p).map (fun x => x i) = ρ.map (fun s => p (f s) i) := by
  rw [Measure.map_map (measurable_pi_apply i) hp, ← hf.map_eq]
  exact AEMeasurable.map_map_of_aemeasurable
    ((measurable_pi_apply i).comp hp).aemeasurable hf.aemeasurable

/-- Moment uses real powers. AtScale uses the corresponding natural powers. -/
lemma at_scale {ω : ℕ → Measure (ι → ℝ)} {i : ι} {u : ℕ → ℝ} {y : ℕ → S → ℝ}
    (h : ∀ᶠ n : ℕ in atTop, (ω n).map (fun x => x i) = ρ.map (y n))
    (hm : ∀ q : ℝ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Moment ρ (y n) q C (u n)) : AtScale ω i u := by
  intro q hq
  obtain ⟨C, hC, hc⟩ := hm q (by exact_mod_cast hq)
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, hc] with n h hn
  obtain ⟨hy, hi, hb⟩ := hn
  simp only [Real.rpow_natCast] at hi hb
  have hz : HasLaw (fun x => x i) (ρ.map (y n)) (ω n) :=
    ⟨(measurable_pi_apply i).aemeasurable, h⟩
  have hf : Measurable (fun z : ℝ => |z| ^ q) := continuous_abs.measurable.pow_const q
  have ht : Integrable (fun z => |z| ^ q) (ρ.map (y n)) :=
    (integrable_map_measure hf.aestronglyMeasurable hy).mpr hi
  refine ⟨hz.integrable_comp ht, (hz.integral_comp ht.aestronglyMeasurable).trans_le ?_⟩
  rwa [integral_map hy ht.aestronglyMeasurable]

end Transport

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {data : LocalData Ω}
  {ν : Gaussian.Law} {row : ℕ → Ω → Offers.Row} {M : ℕ → Measure MiddleSample}
  {Λ : ℕ → Measure FarSample} {ε : ℝ}

/-- Order one gives measurability of all age-n gains on a common tail. -/
lemma middle_law [IsProbabilityMeasure ν] (hl : LocalBounds P data ν)
    (h : ∀ᶠ n : ℕ in atTop, AEMeasurable (row n) P ∧
      (P.prod ν).map (localMiddle data (row n) n) = M n) :
    ∀ᶠ n : ℕ in atTop, HasLaw (localMiddle data (row n) n) (M n) (P.prod ν) := by
  obtain ⟨_, _, hg⟩ := hl.1 1 le_rfl
  filter_upwards [h, hg] with n hn hg
  have ht : (n : Time) ≤ 2 * (n : Time) := by rw [two_mul]; exact le_add_self
  have hr : AEMeasurable (row n) ((P.prod ν).map Prod.fst) := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact hn.1
  have ha : AEMeasurable (fun w => fun y => data.gain n y w) (P.prod ν) :=
    AEMeasurable.of_eval fun y => (hg n ht y).1
  refine ⟨?_, hn.2⟩
  exact (hr.comp_aemeasurable measurable_fst.aemeasurable).prodMk
    (measurable_snd.aemeasurable.prodMk (ha.prodMk (hg _ le_rfl 0).1))

/-- Recover the extended law with its measurability before projecting it. -/
lemma far_law (he : 0 < ε) (hb : ∀ᶠ n : ℕ in atTop, 1 ≤ data.B n)
    (hl : LocalBounds P data ν)
    (hm : ∀ᶠ n : ℕ in atTop, HasLaw (localMiddle data (row n) n) (M n) (P.prod ν))
    (h : ∀ᶠ n : ℕ in atTop,
      (P.prod ν).map (localFar data (row n) n (Doubling.radius data.B ε n)) = Λ n) :
    ∀ᶠ n : ℕ in atTop, HasLaw (localFar data (row n) n (Doubling.radius data.B ε n))
      (Λ n) (P.prod ν) := by
  let code : CutGain → ℕ
    | .zero => 0
    | .two => 1
    | .plus => 2
    | .minus => 3
  have hi : Function.Injective code := by
    intro i j
    cases i <;> cases j <;> simp [code]
  have : Countable CutGain := hi.countable
  obtain ⟨_, _, hc⟩ := path_moments he hb hl (q := 1) le_rfl zero_lt_one
  filter_upwards [hm, h, hc] with n hm h hc
  let r := Doubling.radius data.B ε n
  have hm' := (measurable_readEnds r).comp_aemeasurable hm.aemeasurable
  have ha : AEMeasurable (pathLoss data n r) (P.prod ν) :=
    AEMeasurable.of_eval fun i => (hc i).1
  exact ⟨hm'.fst.prodMk (hm'.snd.prodMk ha), h⟩

end TetrominoDeposition.Endgame.Triple.Physical
