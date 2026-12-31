/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightTiltedProofRate.lean for
square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.BinMoment
public import TetrominoDeposition.Shells.Tilted.MeanLimit

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

open Diameter TetrominoDeposition.Shells.Dual

universe u
/-- Use a fixed physical slope as the number of independent panels
goes to infinity. Only convergence of the mean speed is needed. -/
theorem rate_bound (paths : Facts.{u})
    {v : ℝ → ℝ} (hv : III2.Speed.{u} v)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} (hm : MarkedClocks 1 P N M)
    {A G H h l b U : ℝ} {τ : Time} (hA : 0 < A) (hG : 0 < G) (hH : 0 < H) (hb : 0 < b)
    (hl : 0 ≤ l) (hU : 0 < U) (hτ : 0 < τ)
    (hw : ∀ s : Finset ℤ, ∑ d ∈ s, Real.exp (-(A*(l*U/b)*|(d:ℝ)|)) ≤ H)
    (hZ : TiltBins A G (v 0) h l b U τ (P.prod P)
      (Prod.map (Cell.stored N M) (Cell.stored N M))) :
    τ*kappa v h ≤ b*(Real.log (G*H)/A+l*U/b) := by
  let f := Prod.map (Cell.stored N M) (Cell.stored N M)
  let R := Real.log (G*H)/A+l*U/b
  have hs := Cell.stored_meas hm
  have hcut : ∀ᵐ w ∂P.prod P, Cutting (f w) := by
    filter_upwards [lineInput.{u}.2.2 1 zero_lt_one Ω P N M hm] with w hw
    exact (lineInput.{u}.2.1 _ hw.1).1
  obtain ⟨hfield,_,hlim⟩ := (hv.2.2.2 Ω P N hm.1).2 h
  have key : ∀ n : ℕ, 1 ≤ n →
      (∫ ω, field N (n*τ) h 0 ω ∂P) - n*τ*v 0 ≤ n*(b*R)+b/A := by
    intro n hn
    have ht : (((n:Time)*τ:Time):ℝ) = n*τ := by push_cast; rfl
    have hi : Integrable (panelExcess N M v h (n*τ)) P :=
      (hfield _ _).sub (integrable_const _)
    have h₁ : ∫ ω, panelExcess N M v h (n*τ) ω ∂P ≤ n*(b*R)+b/A := by
      refine mean_of_tail hi (by positivity) fun y hy => ?_
      have h₂ := tilt_sum (hs.prodMap hs) (clockLawSupply axisShift 1 Ω P N M hm) hcut hA hG hH hb
        hl hU (by exact_mod_cast hτ) hw hZ (-(n*τ)) hn {0} y
      rw [Finset.card_singleton,Nat.cast_one,one_mul] at h₂
      refine le_trans ?_ h₂
      have h₃ : (P.prod P).real (univ ×ˢ {ω | n*(b*R)+b/A*y < panelExcess N M v h (n*τ) ω}) =
          P.real {ω | n*(b*R)+b/A*y < panelExcess N M v h (n*τ) ω} := by
        rw [measureReal_def,Measure.prod_prod,measure_univ,one_mul,measureReal_def]
      rw [← h₃]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [excess_greatest paths hm v] with w hw' hbad hgood
      obtain ⟨q,hq,he⟩ := (hw' (n*τ) h).1
      change h*q.displacement-III2.cost (v 0) q = _ at he
      have h₄ := hgood q (by rw [← ht]; exact hq.1) (by simp [hq.2])
      rw [he,div_le_iff₀ hb] at h₄
      have h₅ : n*(b*R)+b/A*y < panelExcess N M v h (n*τ) w.2 := hbad.2
      have h₆ : (n*(Real.log (G*H)/A+l*U/b)+y/A)*b = n*(b*R)+b/A*y := by
        simp only [R]
        ring
      linarith
    unfold panelExcess at h₁
    rw [integral_sub (hfield _ _) (integrable_const _),integral_const,probReal_univ,
      one_smul,ht] at h₁
    exact h₁
  have hτ' : 0 < (τ:ℝ) := hτ
  have hmj : Tendsto (fun j : ℕ => (j:Time)*τ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hτ
  have h₁ := ((hlim.comp hmj).sub_const (v 0)).const_mul (τ:ℝ)
  have h₂ : Tendsto (fun n : ℕ => b*R+(b/A)/n) atTop (𝓝 (b*R+0)) :=
    (tendsto_const_nhds).add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at h₂
  refine le_of_tendsto_of_tendsto h₁ h₂ ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  simp only [comp_apply,NNReal.coe_mul,NNReal.coe_natCast]
  have hk := key n hn
  field_simp at hk ⊢
  linarith only [hk]

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
