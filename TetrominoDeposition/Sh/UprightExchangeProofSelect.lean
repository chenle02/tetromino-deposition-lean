/-
Le Chen. T:sh-order, I14f. J3 of L:sh-i14. A polynomial saving for the signed integral
over the bulk. All the exponents are chosen before the size, the lists and the clocks. Book,
Chapter 20. The tuning follows Sh/Swap/Selection/Closure of SQ2.
-/
module

public import TetrominoDeposition.Sh.UprightExchangeProofBlocks
public import TetrominoDeposition.Ordered.Threshold

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Matching.Supply

open Ordered

/-- δ is the exponent of the restored mass. The saving γ is at most δ/4. -/
theorem selection {B : Swap.Setting} {M : Swap.Space} (hM : M.Law) (hG : B.Geometry)
    (hr : B.ρ ∈ Ioo 0 (1/2)) (hf : FirstSuccess B M) (hcr : Creation B M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ 4*γ ≤ δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ l : Bool → Ordered.Offers, let t : Swap.Trial := ⟨B,M,n,l⟩
      t.Allowed → Regular t →
      (∫ x, Ordered.mass (weights t) x ∂t.law) ≤ ((n:ℝ)^γ)^2 →
        |∫ x, signed (weights t) x ∂t.law| ≤ 16 * (n:ℝ)^(-γ) := by
  obtain ⟨p,C,K,c₀,b,hpos,hC,hK,hc,hb,hsep,hlarge⟩ := hcr
  let L := slope B.ρ / 2
  let H := 2 * slope B.ρ
  let d := min δ c₀
  have hd : 0 < d := lt_min hδ hc
  have hs := slope_pos hr.1
  have hq := half_pos hpos.1
  obtain ⟨θ,ht,hk,htH,γ,hγ,hγd,hγL⟩ := tuning (L := L) (H := H)
    (by unfold L; positivity) (by unfold H; positivity) hb hC hq hd
  refine ⟨γ,hγ,hγd.trans (min_le_left _ _),?_⟩
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hcost : -c₀ < -d/2 := by linarith [show d ≤ c₀ from min_le_right _ _]
  filter_upwards [hlarge,hf,hn.eventually_ge_atTop 1,
    hn.eventually (large_count hr.1 hr.2 b),hn.eventually (absorb_power K hcost)]
    with n hn' hfirst h₁ hcount hsmall
  obtain ⟨A,m,κ,hκ,c,hchange,hl⟩ := hn'
  intro l t ha hreg htotal
  by_cases hz : t.volume univ = 0
  · have he : t.volume = 0 := Measure.measure_univ_eq_zero.mp hz
    have he' : t.law = 0 := by simp [Swap.Trial.law,jointLaw,he]
    rw [he',integral_zero_measure,abs_zero]
    positivity
  obtain ⟨hdens,htry⟩ := hl l ha
  have hZ : 0 ≤ K * (n:ℝ)^(-c₀) := by positivity
  have hZ' : K * (n:ℝ)^(-c₀) ≤ 7 * (n:ℝ)^(-d/2) := by
    have : (0:ℝ) ≤ (n:ℝ)^(-d/2) := by positivity
    linarith
  have hpow := boost h₁ hcount.2.2 ht htH b
  have hexp := saving h₁ hcount.2.1 hb hcount.1 ht hγL
  exact (signed_bound (t := t) hM hG.2.2.1.1 hreg hz (hfirst l ha).2 hb hsep hcount.1
    hpos.1 hC hchange hdens htry ht hk hZ htotal).trans
    (bulk_bound h₁ hγ hγd ht (by positivity) le_rfl hZ' hpow hexp)

end TetrominoDeposition.Sh.Upright.Matching.Supply
