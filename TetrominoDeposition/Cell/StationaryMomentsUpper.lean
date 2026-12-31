/-
Le Chen. All upper increment moments and the coordinate second moment. Book, Chapter 15
(E:fixed-rough).
-/
module

public import TetrominoDeposition.Cell.StationaryMomentsTest
public import TetrominoDeposition.Cell.ShortfallSupplyMoment

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace StationaryMoments

open Endgame

/-- Remove the cutoff by monotone convergence, including integrability. -/
lemma remove_cap {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {f : S → ℝ} {C : ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hb : ∀ k : ℕ, (∫ x, min (f x) (k : ℝ) ∂μ) ≤ C) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  have hC : 0 ≤ C := by
    refine le_trans (integral_nonneg ?_) (hb 0)
    exact fun x => le_min (hp x) (by simp)
  let g := fun (k : ℕ) x => ENNReal.ofReal (min (f x) (k : ℝ))
  have hg : ∀ k, Measurable (g k) := fun k => (hf.min measurable_const).ennreal_ofReal
  have hmono : Monotone g := fun i j hij x =>
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hij))
  have he (x) : ENNReal.ofReal (f x) = ⨆ k, g k x := by
    apply le_antisymm
    · obtain ⟨k,hk⟩ := exists_nat_ge (f x)
      exact le_iSup_of_le k (by unfold g; rw [min_eq_left hk])
    · exact iSup_le fun k => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hl : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C := by
    simp_rw [he]
    rw [lintegral_iSup hg hmono]
    refine iSup_le fun k => ?_
    have hnn : ∀ x, 0 ≤ min (f x) (k : ℝ) := fun x => le_min (hp x) (by positivity)
    have hi : Integrable (fun x => min (f x) (k : ℝ)) μ :=
      Integrable.of_bound (hf.min measurable_const).aestronglyMeasurable (k : ℝ)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
          exact min_le_right _ _)
    unfold g
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn)]
    exact ENNReal.ofReal_le_ofReal (hb k)
  have hn : 0 ≤ᵐ[μ] f := Eventually.of_forall hp
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable hn).mp
    (hl.trans_lt ENNReal.ofReal_lt_top).ne, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq (ENNReal.toReal_ofReal hC)

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ages.Diagram Ω}
  {ν : Measure (Profile ℝ)} {K : ℕ → ℝ}

def flat (X : Ages.Diagram Ω) (K : ℕ → ℝ) : Prop :=
  ∀ t : Time, 1 ≤ (t : ℝ) → SpatialMoments X.law
    (fun ω i => scoreFromZero X.N (marks ∘ X.B) .output 0 i t ω) K

lemma upper (hl : X.FlatLimit ν) (hs : StationaryPhysical X ν) (hf : flat X K) :
    SpatialMoments (physicalLaw X ν) id K := by
  let : IsProbabilityMeasure (physicalLaw X ν) := hs.1
  intro p hp y m hm
  have hY : Measurable (fun Y : Profile ℝ => Y (y + m) - Y y) :=
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  refine ⟨hY.aemeasurable, ?_⟩
  simp only [id_eq, Real.rpow_natCast]
  apply remove_cap ((continuous_abs.measurable.comp hY).pow_const p) (fun _ => pow_nonneg (abs_nonneg _) _)
  intro k
  apply test_le (g := fun x => min (|x| ^ p) (k : ℝ)) (M := k) hl (y+m) y
    ((continuous_abs.pow p).min continuous_const)
  · intro x
    rw [abs_of_nonneg (by positivity : 0 ≤ min (|x| ^ p) (k : ℝ))]
    exact min_le_right _ _
  filter_upwards [large_age X 1] with t ht
  have hh := (hf _ ht p hp y m hm).2
  simp only [Real.rpow_natCast] at hh
  refine le_trans (integral_mono_of_nonneg ?_ hh.1 ?_) hh.2
  · exact Eventually.of_forall fun _ => le_min (pow_nonneg (abs_nonneg _) _) (by positivity)
  · exact Eventually.of_forall fun _ => min_le_left _ _

open Endgame

lemma square_aux {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {f : S → ℝ} (hm : AEMeasurable f μ) (hi : Integrable (fun x => f x ^ 4) μ)
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun x => f x ^ 2) μ ∧
      (∫ x, f x ^ 2 ∂μ) ≤ b + (∫ x, f x ^ 4 ∂μ) / b := by
  have hd (x) : f x ^ 2 ≤ b + f x ^ 4 / b := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hb]
    nlinarith [sq_nonneg (f x ^ 2 - b), mul_nonneg (sq_nonneg (f x)) hb.le]
  have h := (integrable_const b).add (hi.div_const b)
  have h₂ : Integrable (fun x => f x ^ 2) μ := by
    refine h.mono' (hm.pow_const (2 : ℕ)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hd x
  refine ⟨h₂, (integral_mono h₂ h hd).trans_eq ?_⟩
  simp only [Pi.add_apply, integral_add (integrable_const b) (hi.div_const b),
    integral_const, probReal_univ, one_smul, integral_div]

lemma fourth {S : Type*} [MeasurableSpace S] {μ : Measure S} {Z : S → Profile ℝ}
    {K : ℕ → ℝ} (hm : SpatialMoments μ Z K) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun x => (Z x n - Z x 0) ^ 4) μ ∧
      (∫ x, (Z x n - Z x 0) ^ 4 ∂μ) ≤ K 4 * (n : ℝ)^2 := by
  have h := hm 4 le_rfl 0 n hn
  simp only [Nat.cast_ofNat, zero_add] at h
  exact ShortfallSupply.fourth h

lemma second {σ : Measure (Profile ℝ)} [IsProbabilityMeasure σ]
    {K : ℕ → ℝ} (hz : ∀ᵐ Y ∂σ, Y 0 = 0) (hu : SpatialMoments σ id K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      Integrable (fun Y => Y n ^ 2) σ ∧ (∫ Y, Y n ^ 2 ∂σ) ≤ C * n := by
  refine ⟨1 + |K 4|, by positivity, fun n hn => ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hi, hb⟩ := fourth hu hn
  have he : (fun Y : Profile ℝ => (id Y n - id Y 0) ^ 4) =ᵐ[σ] fun Y => Y n ^ 4 := by
    filter_upwards [hz] with Y hY
    simp [hY]
  rw [integral_congr_ae he] at hb
  obtain ⟨h₂, hle⟩ := square_aux (measurable_pi_apply (n : ℤ)).aemeasurable (hi.congr he) hn'
  refine ⟨h₂, hle.trans ?_⟩
  rw [add_mul, one_mul]
  exact add_le_add le_rfl ((div_le_iff₀ hn').mpr (hb.trans (by
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))))

end StationaryMoments

end TetrominoDeposition.Cell
