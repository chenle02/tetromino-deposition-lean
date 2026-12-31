/- Normalize the lattice and continuum values and remove the auxiliary clock sample. -/
module

public import TetrominoDeposition.Goe.FlatFromReferenceLimit

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe

namespace FlatTransfer
open Graphical Cell StationaryB

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω]
  {μ : Measure T} [IsProbabilityMeasure μ] {N : T → Counts} {A : T → Bits}
  {α : unitInterval} {v : ℝ → ℝ} {H : T → Heights} {n : ℕ → ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Field}

def scaled (H : T → Heights) (c σ : ℝ) (t : ℝ≥0) (w : T) :=
  ((H w 0 t : ℝ) - c * (t : ℝ)) / (σ * (t : ℝ) ^ (1/3:ℝ))

omit [IsProbabilityMeasure μ] in
lemma measurable_scaled (hh : FlatSolution μ N A H) (c σ : ℝ) (t : ℝ≥0) :
    Measurable (scaled H c σ t) := by
  have cast : Measurable (fun a : ℕ => (a : ℝ)) := measurable_of_countable _
  exact ((cast.comp (hh.1 0 t).1).sub measurable_const).div_const _

/-- The length change acts bijectively on the set of starting points.
The zero profile is unchanged and the height is divided by σ. -/
lemma scaled_value {σ ℓ : ℝ} (hs : 0 < σ) (hl : 0 < ℓ) (k : Field) :
    value (unitField σ ℓ k) = σ⁻¹ * value k := by
  simp only [value, forward, step, unitField, mul_zero, zero_add]
  rw [Real.mul_iSup_of_nonneg (inv_pos.2 hs).le]
  exact (Equiv.mulLeft₀ ℓ hl.ne').iSup_congr fun _ => rfl

private lemma remove_auxiliary (hh : FlatSolution μ N A H) (c σ : ℝ) (t : ℝ≥0) :
    μ.map (scaled H c σ t) =
      (μ.prod μ).map ((fun x : ℝ => σ⁻¹*x) ∘ readout H c t) := by
  have e : ((fun x : ℝ => σ⁻¹ * x) ∘ readout H c t) =
      scaled H c σ t ∘ (Prod.snd : T × T → T) := by
    funext w
    simp only [scaled, Function.comp_apply, readout, Real.toNNReal_coe, div_eq_mul_inv,
      mul_inv_rev]
    ring
  rw [e, ← Measure.map_map (measurable_scaled hh c σ t) measurable_snd]
  simp

/-- A subsequence with a candidate limit has the corresponding normalized
limit in the original clock space. No comparison of evolutions is used. -/
theorem normalized_limit (lattice : LatticeTarget.{0})
    (ha : 0 < (α : ℝ)) (hv : Mix.PhysicalSpeed.{0} α v) (hm : MarkedClocks α μ N A)
    (hh : FlatSolution μ N A H) {D : ℝ≥0} {Λ : ℝ} (hd : 0 < D) (hl : 0 < Λ)
    {t : ℕ → ℝ≥0} (hp : ∀ m, 0 < (t m : ℝ)) (hn : Tendsto (fun m => (t m : ℝ)) atTop atTop)
    (hk : CandidateField P K) (lim : LatticeLimit μ N A (v 0) (fun m => t m) P K) :
    TendstoInDistribution (fun m => scaled H (v 0) (flatScale D Λ) (t m)) atTop
      (fun ω => value (unitField (flatScale D Λ) (unitLength D Λ) (K ω))) (fun _ => μ) P := by
  have hd' : (0 : ℝ) < D := hd
  have hs : 0 < flatScale D Λ := by unfold flatScale; positivity
  have he : 0 < unitLength D Λ := by unfold unitLength; positivity
  have h := (flat_limit lattice ha hv hm hh hp hn hk lim).continuous_comp
    (g := fun x => (flatScale D Λ)⁻¹ * x) (by fun_prop)
  simp_rw [scaled_value hs he]
  refine ⟨fun m => (measurable_scaled hh _ _ _).aemeasurable, h.aemeasurable_limit, ?_⟩
  convert h.tendsto using 1
  · funext m
    exact Subtype.ext (remove_auxiliary hh _ _ _)
  · rfl

/-- It suffices to identify the time-one value for each U3 witness. The
dyadic convergence is passed to the identification on the same scales.
Only an initial segment of a sequence of nonnegative times is discarded. -/
theorem of_identification (lattice : LatticeTarget.{0}) (candidate : CandidateTarget)
    (ha : 0 < (α : ℝ)) (hv : Mix.PhysicalSpeed.{0} α v) (hm : MarkedClocks α μ N A)
    (hh : FlatSolution μ N A H) {D : ℝ≥0} {Λ : ℝ} (hd : 0 < D) (hl : 0 < Λ)
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (identify : ∀ n : ℕ → ℝ, (∀ j, 0 < n j) → Tendsto n atTop atTop →
      (∃ h ∈ Icc (1:ℝ) 2, Tendsto (fun j => dyadicTime (n j)) atTop (𝓝 h)) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (K : Ω → Field), CandidateField P K → LatticeLimit μ N A (v 0) n P K →
        IdentDistrib (fun ω => value (unitField (flatScale D Λ) (unitLength D Λ) (K ω)))
          (fun x : ℝ => (4:ℝ) ^ (-(1/3):ℝ) * x) P ρ) :
    FlatConvergence μ H (v 0) D Λ ρ := by
  refine ⟨fun t => (measurable_scaled hh _ _ _).aemeasurable, by fun_prop, ?_⟩
  refine Filter.tendsto_of_subseq_tendsto fun t ht => ?_
  have ht' := NNReal.tendsto_coe_atTop.mpr ht
  obtain ⟨a,ha'⟩ := eventually_atTop.mp (ht'.eventually (eventually_gt_atTop (0:ℝ)))
  let s := fun j => t (j+a)
  let r := fun j => (s j : ℝ)
  have hr : Tendsto r atTop atTop := ht'.comp (tendsto_add_atTop_nat a)
  have hp (j : ℕ) : 0 < r j := ha' (j+a) (Nat.le_add_left a j)
  obtain ⟨φ,hφ,dyad,Ω,_,P,_,K,hk,lim⟩ := candidate α ha v hv T μ N A hm r hp hr
  have hn := hr.comp hφ.tendsto_atTop
  have hdistr := identify (r ∘ φ) (fun _ => hp _) hn dyad Ω P K hk lim
  have hc := normalized_limit lattice ha hv hm hh hd hl (t := s ∘ φ) (fun _ => hp _) hn hk lim
  refine ⟨fun j => φ j + a, ?_⟩
  convert hc.tendsto using 1
  · rfl
  · exact congrArg (fun p : ProbabilityMeasure ℝ => 𝓝 p) (Subtype.ext hdistr.map_eq.symm)

end FlatTransfer
end TetrominoDeposition.Goe
