/-
Le Chen. Chapter 20. Q5 supplies the exponent p before the scale ratio is chosen. Sum
the cover at ω = 1/2.
-/
module

public import TetrominoDeposition.Sh.Tests.SpatialCover
public import TetrominoDeposition.Sh.Tests.SpatialTail

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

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

lemma spatial_scales (h : TestInputs.{u}) (H : AgeComparison.{u}) :
    ∃ D : ℝ, 0 < D ∧ ∀ ω : ℝ, 0 < ω → ω < 1 → AtScales.{u} D ω := by
  obtain ⟨V,L,hV,_,p,cs,hp,hcs,hsl⟩ := h.secants
  obtain ⟨S,_,Q,_,M,_,hg⟩ := bits_exist.{u} 1
  obtain ⟨g,hg'⟩ := h.growth.2.1
  have hVe : ∀ x, V (-x) = V x := by
    rw [← (hV S Q M hg.1).1,(hg' S Q M hg.1).1]
    exact (hg' S Q M hg.1).2.2.2.2.1
  have hv : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → anchorSpeed P N = V :=
    fun Ω _ P _ N hn => (hV Ω P N hn).1
  obtain ⟨K,d,hK,hd,_,hB⟩ := bounds h hv
  refine ⟨2*p,by linarith,?_⟩
  intro om hom hom1
  let A := (4:ℝ)^(p/om)
  have hA : 2 ≤ A := (show (2:ℝ) ≤ 4 by norm_num).trans
    (Real.self_le_rpow_of_one_le (by norm_num) (by rw [le_div_iff₀ hom]; linarith))
  obtain ⟨C₀,c₀,hC₀,hc₀,HC⟩ := H A (by linarith)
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

lemma sum_tests {A C c D : ℝ} (hA : 2 ≤ A) (hC : 1 ≤ C) (hc : 0 < c) (hD : 0 < D) :
    ∃ K d : ℝ, 0 < K ∧ 0 < d ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (E : Set Ω) (F : ℕ → Set Ω) (b r : ℝ), 0 < b → b ≤ 1 → 1 ≤ r →
      (∀ᵐ ω ∂P, ω ∈ E → ∃ j, ω ∈ F j) →
      (∀ j : ℕ, P.real (F j) ≤ C * (1+A^j*r)^C *
        Real.exp (-(c*b^D*(r+(A^j*r)^(1-(1/2:ℝ)))))) →
      P.real E ≤ K * Real.exp (-(d*b^(2*D)*r)) := by
  obtain ⟨K,hK,M,hser⟩ := series_at C A hA hC
  obtain ⟨K₂,hK₂,ha⟩ := Traced.absorb M (2*K) (by positivity)
  have hc' : 0 < min c 1 := lt_min hc one_pos
  refine ⟨K₂,(min c 1)^2/2,hK₂,by positivity,?_⟩
  intro Ω _ P _ E F b r hb hb1 hr hcov hprob
  let y := min c 1 * b^D
  have hy : 0 < y := by unfold y; positivity
  have hy1 : y ≤ 1 := (mul_le_of_le_one_left (Real.rpow_nonneg hb.le D) (min_le_right c 1)).trans
    (Real.rpow_le_one hb.le hb1 hD.le)
  have hyc : y ≤ c*b^D := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  let g := K/y^M * Real.exp (-(y*r))
  have hh : P.real E ≤ 2*g := by
    refine union_geometric E F hcov (by unfold g; positivity) fun j => ?_
    refine (hprob j).trans (le_trans ?_ (hser y r hy hr j))
    gcongr
  have h := ha y r _ hy hy1 (by linarith) (measureReal_le_one (μ:=P) (s:=E))
    (by simpa only [g,← mul_div_assoc,← mul_assoc] using hh)
  rw [show y^2*r/2 = (min c 1)^2/2*b^(2*D)*r by
    unfold y; rw [mul_pow,band_pow hb.le]; ring] at h
  exact h

theorem spatialFromTwoAge : SpatialFromTwoAge.{u} := by
  intro h H
  obtain ⟨D,hD,ht⟩ := spatial_scales h H
  refine ⟨D,hD,?_,?_⟩
  · intro ω hω hω'
    obtain ⟨A,C,c,hA,hC,hc,hF⟩ := ht ω hω hω'
    exact ⟨A,C,c,by linarith,by linarith,hc,hF⟩
  obtain ⟨A,C,c,hA,hC,hc,hF⟩ := ht (1/2) (by norm_num) (by norm_num)
  obtain ⟨K,d,hK,hd,hs⟩ := sum_tests.{u} hA hC (half_pos hc) hD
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
  have he := mul_le_mul_of_nonneg_left (half_scale hA hr j) (show 0 ≤ c/2*b^D by positivity)
  linarith only [he]

end TetrominoDeposition.Sh.AnchorTest
