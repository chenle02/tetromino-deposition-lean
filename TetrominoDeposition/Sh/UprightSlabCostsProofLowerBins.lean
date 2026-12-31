/-
Le Chen. T:sh-order, I10e. P:sh-bar-count III.3. Book, Chapter 20. Use a finite grid of
tilts to bound every path in a bin. Adapted from Shells.Costs.LowerBins. For the interval
argument see Chapter 16, P:tt-cost.
-/
module

public import TetrominoDeposition.Sh.UprightSlabCostsProofInputs
public import TetrominoDeposition.Shells.Costs.LowerBins

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Slab

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

open Shells.Costs (tilt_grid)
open Tilted (gainAt)

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {S : Scales} {v : ℝ → ℝ}

theorem lower_bins (h : Dual.Standing S v)
    (hT : Tilt P f S v) {D Q ξ : ℝ} (hD : 0 < D) (hQ : 0 ≤ Q) (hξ : 0 < ξ) :
    ∃ C c K₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ K₀ ∧ S.t₀ ≤ r₀ ∧
        ∀ K r e z : ℝ, K₀ ≤ K → r₀ ≤ r →
          P.real {w | ¬ ∀ (a b : Layer) (o : History),
            IsLayer none a → IsLayer none b → time a = e → time b = e+K*r →
            o.Across (f w) none a b → |(o.start:ℝ)-z| ≤ D*K*S.B r^2 →
            |(o.displacement:ℝ)| ≤ Q*(K*S.B r^2) →
            K*r*Dual.phi v (o.displacement/(K*r))-ξ*K*S.B r ≤ cost (v 0) o} ≤
              C*Real.exp (-(c*K)) := by
  obtain ⟨F,P₀,r₁,hP,hr₁,hF,hgrid⟩ := tilt_grid h hQ (half_pos hξ)
  obtain ⟨C,c,K₁,r₂,hC,hc,hb⟩ := hT D P₀ (ξ/2) hD (by linarith) (half_pos hξ)
  refine ⟨(F.card+1)*C,c,max K₁ 1,max r₁ r₂,by positivity,hc,le_max_right _ _,
    hr₁.trans (le_max_left _ _),?_⟩
  intro K r e z hK hr
  have hr' : 0 < r := h.t₀_pos.trans_le (hr₁.trans ((le_max_left _ _).trans hr))
  have hK' : 0 < K := zero_lt_one.trans_le ((le_max_right _ _).trans hK)
  have hB := h.B_pos hr'
  let E : ℝ → Set Ω := fun p => {w | ¬ ∀ (a b : Layer) (q : History),
    IsLayer none a → IsLayer none b → time a = e → time b = e+K*r →
    q.Across (f w) none a b → |(q.start:ℝ)-z| ≤ D*K*S.B r^2 →
    p*q.displacement/S.B r-cost (v 0) q ≤ K*r*kappa v (p/S.B r)+ξ/2*K*S.B r}
  have hE : ∀ p ∈ F, P.real (E p) ≤ C*Real.exp (-(c*K)) := fun p hp =>
    hb K r e z p ((le_max_left _ _).trans hK) ((le_max_right _ _).trans hr) (hF p hp)
  calc _ ≤ P.real (⋃ p ∈ F, E p) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro w hw
        by_contra hn
        refine hw fun a b o ha hb' ta tb ho hs hd => ?_
        have good : ∀ p ∈ F, p*o.displacement/S.B r-cost (v 0) o ≤
            K*r*kappa v (p/S.B r)+ξ/2*K*S.B r := by
          intro p hp
          by_contra hq
          exact hn (mem_biUnion hp fun hall => hq (hall a b o ha hb' ta tb ho hs))
        have hKr : 0 < K*r := by positivity
        let x : ℝ := o.displacement/(K*S.B r^2)
        have hx : |x| ≤ Q := by
          rw [abs_div,abs_of_pos (by positivity : 0 < K*S.B r^2),div_le_iff₀ (by positivity)]
          exact hd
        have hsup : Dual.phi v (o.displacement/(K*r)) ≤
            (cost (v 0) o+ξ*K*S.B r)/(K*r) := by
          refine csSup_le ⟨_,mem_range_self 0⟩ ?_
          rintro _ ⟨s,rfl⟩
          obtain ⟨p,hp,hle⟩ := hgrid r x ((le_max_left _ _).trans hr) hx (s*S.B r)
          have hg := good p hp
          have e₁ : ∀ p : ℝ, K*S.B r*(p*x-gainAt S v r p) =
              p*o.displacement/S.B r-K*r*kappa v (p/S.B r) := by
            intro p
            simp only [x,gainAt]
            field_simp
          have hle' := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ K*S.B r)
          rw [mul_add,e₁,e₁,mul_div_cancel_right₀ _ hB.ne'] at hle'
          rw [le_div_iff₀ hKr]
          have e₂ : (s*(o.displacement/(K*r))-kappa v s)*(K*r) =
              s*S.B r*o.displacement/S.B r-K*r*kappa v s := by field_simp
          change (s*(o.displacement/(K*r))-kappa v s)*(K*r) ≤ _
          rw [e₂]
          linarith
        rw [le_div_iff₀ hKr] at hsup
        linarith
    _ ≤ ∑ p ∈ F, P.real (E p) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ F, C*Real.exp (-(c*K)) := Finset.sum_le_sum hE
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have : 0 < C*Real.exp (-(c*K)) := by positivity
      nlinarith

end TetrominoDeposition.Sh.Upright.Slab
