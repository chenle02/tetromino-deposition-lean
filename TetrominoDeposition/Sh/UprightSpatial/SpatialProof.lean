/- Le Chen. I5, Chapter 20. Adapted from SQ1 Q6, Sh/Tests/SpatialProof.lean. -/
module

public import TetrominoDeposition.Sh.UprightSpatial.SpatialCover
import TetrominoDeposition.Sh.Tests.SpatialProof

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.BarTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell Cell.SpatialTest

def AtScales (D₁ ω : ℝ) : Prop :=
  ∃ A C c : ℝ, 2 ≤ A ∧ 1 ≤ C ∧ 0 < c ∧
      ∀ (t : Time) (i : ℤ) (d : ℕ), 1 ≤ d → ∀ b x : ℝ, 0 < b → b ≤ 1 → 0 ≤ x →
        let S := scaleAt (d + x) A
        ∃ F : ℕ → Set Cell.ClockField, (∀ j, IsLocal (box t (A * S j).toNNReal i (C * S j)) (F j)) ∧
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts), Clocks P N →
            (∀ᵐ z ∂P, spatialFailure (N z) t i d b x → ∃ j, Cell.fieldOf (N z) full ∈ F j) ∧
            ∀ j, P.real {z | Cell.fieldOf (N z) full ∈ F j} ≤
              C * (1 + S j)^C * Real.exp (-(c * b^D₁ * S j * A^(-((j : ℝ) * ω))))

lemma spatial_scales (h : UprightGrowth.{u}) (env : UprightEnvelope.{u})
    (sec : UprightSecants.{u}) :
    ∃ D : ℝ, 0 < D ∧ ∀ ω : ℝ, 0 < ω → ω < 1 → AtScales.{u} D ω := by
  obtain ⟨V,L,_,hV,_⟩ := env
  obtain ⟨p,cs,hp,hcs,hsl⟩ := (sec V L hV).2
  obtain ⟨S,_,Q,_,M,_,hg⟩ := bits_exist.{u} 1
  obtain ⟨g,hg',_,_⟩ := h.2.1
  have hVe : ∀ x, V (-x) = V x := by
    have ev : Growth.speed Q M = g := funext (hg'.2.2.2 S Q M hg.1).1
    rw [← (hV S Q M hg.1).1,ev]
    exact hg'.1
  have hv : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → Growth.speed P N = V :=
    fun Ω _ P _ N hn => (hV Ω P N hn).1
  obtain ⟨K,d,hK,hd,_,hB⟩ := bounds h hv
  refine ⟨2*p,by linarith,?_⟩
  intro om hom hom1
  let A := (4:ℝ)^(p/om)
  have hA : 2 ≤ A := (show (2:ℝ) ≤ 4 by norm_num).trans
    (Real.self_le_rpow_of_one_le (by norm_num) (by rw [le_div_iff₀ hom]; linarith))
  obtain ⟨C₀,c₀,hC₀,hc₀,HC⟩ := twoAge h A (by linarith)
  have hc : 0 < min 1 cs := lt_min one_pos hcs
  refine ⟨A,C₀*A + A + 2*C₀ + 4*K + 400,min (c₀*(min 1 cs)^2) (d/16),hA,
    by nlinarith,by positivity,?_⟩
  intro t i n hn b x hb hb1 hx
  obtain ⟨a,β,ha⟩ := hsl b ⟨hb,hb1⟩
  have gap (j : ℕ) : 0 < a (j+1) ∧ a (j+1) < β j ∧ β j < a j ∧ a j ≤ b/2 ∧
      cs * b^p * (2:ℝ)^(-p*j) ≤ min (β j - a (j+1)) (a j - β j) *
        (secant V (β j) (a j) - secant V (a (j+1)) (β j)) := by
    simpa only [secant,sub_sub_sub_cancel_right,neg_mul] using ha j
  exact cover_at (A:=A) (C₀:=C₀) (c₀:=c₀) HC (by linarith) hc₀ hv hVe hB hK hd hp hcs hom
    t i n hn hb hb1 hx gap rfl rfl rfl

end TetrominoDeposition.Sh.Upright.BarTest

namespace TetrominoDeposition.Sh.Upright

open Graphical BarTest Cell Cell.SpatialTest

universe u

/-- D. The local tests and the summed tail share one D₁. -/
theorem barSpatialFromScales : BarSpatialFromScales.{u} := by
  intro h _ _ _ env sec
  obtain ⟨D,hD,ht⟩ := spatial_scales h env sec
  refine ⟨D,hD,?_,?_⟩
  · intro ω hω hω'
    obtain ⟨A,C,c,hA,hC,hc,hF⟩ := ht ω hω hω'
    exact ⟨A,C,c,by linarith,by linarith,hc,hF⟩
  obtain ⟨A,C,c,hA,hC,hc,hF⟩ := ht (1/2) (by norm_num) (by norm_num)
  obtain ⟨K,d,hK,hd,hs⟩ := AnchorTest.sum_tests.{u} hA hC (half_pos hc) hD
  refine ⟨2*D,K,d,by linarith,hK,hd,?_⟩
  intro t i n hn b x hb hb1 hx Ω _ P _ N hN
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 1 ≤ (n:ℝ)+x := by linarith
  obtain ⟨F,_,hf⟩ := hF t i n hn b x hb hb1 hx
  obtain ⟨hcov,hpr⟩ := hf Ω P N hN
  refine hs Ω P _ (fun j => {ω | fieldOf (N ω) full ∈ F j}) b (n+x) hb hb1 hr hcov fun j => ?_
  refine (hpr j).trans ?_
  simp only [scaleAt]
  rw [mul_comm ((n:ℝ)+x) (A^j)]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
  have he := mul_le_mul_of_nonneg_left (AnchorTest.half_scale hA hr j) (show 0 ≤ c/2*b^D by positivity)
  linarith only [he]

end TetrominoDeposition.Sh.Upright
