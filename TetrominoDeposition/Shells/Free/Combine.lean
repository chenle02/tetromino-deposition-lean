/-
Le Chen. A single choice of rate and constants for the free maximum. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.BridgeProof
public import TetrominoDeposition.Shells.Free.WordExact
public import TetrominoDeposition.Shells.Free.TailProof
public import TetrominoDeposition.Shells.Free.Integrate
public import TetrominoDeposition.Shells.Free.FullWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure AxisZ} {f : Ω → AxisZ} {S : Scales} {v : ℝ → ℝ}

lemma estimate (hf : MeasurePreserving f P μ) (hg : ∀ᵐ ω ∂P, RegularAxis (f ω))
    (hc : ∀ X, RegularAxis X → Cutting X) (hv : 0 ≤ v 0) (h : S.Physical v)
    (hclock : Diameter.ClockLaw μ) (hbins : Diameter.Bins P f S (v 0))
    (hcost : Interior.Costs P f S v) : Estimate μ S (v 0) := by
  obtain ⟨C,_,hC⟩ := connectors hf hg hc h hcost
  obtain ⟨τ,K,t₁,hτ,hK,ht₁,bins⟩ := hbins
  have hr := half_pos hτ
  refine ⟨τ/2,τ/12,2 * Real.exp (τ*C) * K,hr,by positivity,by positivity,?_⟩
  filter_upwards [hC,eventually_ge_atTop t₁] with s hcs hts a z i j
  have hs := ht₁.trans hts
  have hs₀ : 0 < s := zero_lt_one.trans_le (h.t₀_ge.trans hs)
  have hb := h.pos s hs₀
  obtain ⟨F,hF,hinc,hhalf⟩ := hcs a z i j
  obtain ⟨V,hm,hl,he,ha⟩ := tails hf hg hc hclock hv hr hs₀ hb a z i j
  refine ⟨fun X => (V X).toReal,hm.ennreal_toReal,
    fun X Y hx hy hh => congrArg ENNReal.toReal (hl X Y hx hy hh),
    fun X => ENNReal.toReal_nonneg,?_,?_⟩
  · intro X hx hfin
    obtain ⟨w,hw,heq,hbest⟩ := value_exact (a := a) (z := z) (i := i) (j := j)
      hx (hc _ hx) hfin hv hr hs₀ hb
    change Moment _ _ _ _ _ _ _ _ _ (V X).toReal
    rw [he X hx,heq,ENNReal.toReal_ofReal hw]
    exact hbest
  obtain ⟨Z,hmZ,_,hi,hk,hZ⟩ :=
    bins (3*s) (by linarith only [hs₀,hts]) (a-s) (anchor S s z i)
  rw [hf.map_eq] at hi hk
  let A := prefactor τ C i j
  have hA : 0 < A := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  let U (X : AxisZ) := A * Real.exp (τ*Z X)
  have hU : Measurable U := measurable_const.mul (measurable_const.mul hmZ).exp
  have hdom : ∀ᵐ ω ∂P, f ω ∈ F → V (f ω) ≤ ENNReal.ofReal (U (f ω)) := by
    filter_upwards [hg,hZ] with ω hx hz hmem
    rw [he _ hx]
    by_contra! hbad
    obtain ⟨p,hp,hgt⟩ := candidate_approx hx (hc _ hx) hv hr hs₀ hb hbad
    exact hgt.not_ge (full_weight h hs hτ (hc _ hx) ((hF.2 _ hx).mp hmem)
      (penalized_of_bin h hs₀ hz.1 hz.2) hp)
  obtain ⟨hI,hE⟩ := associated_integral hf hm (hi.const_mul A) hU
    (fun X => mul_pos hA (Real.exp_pos _)) hF.1 hhalf (ha F hF.1 hinc) hdom
  refine ⟨hI,hE.trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hA.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold A prefactor
  ring

end TetrominoDeposition.Shells.Free
