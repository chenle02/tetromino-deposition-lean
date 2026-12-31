/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Second moment at one
common tilt on a slow interval. Adapted from Cell.PhysicalExcess modules Moment.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofTwoTails
public import TetrominoDeposition.Sh.UprightRatiosProofModulus

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Excess

open Cell Endgame Function Cell.PhysicalExcess Cell.PhysicalScaleRatio Gaussian
open scoped ENNReal

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {v B : ℝ → ℝ}

/-- The moment constant may depend on the lower bound per piece, but is
uniform in the piece count, both times and the tilt. -/
lemma tilted_moment (hm : Clocks P N) (data : Data.{u} v B) :
    ∃ c T : ℝ, 0 < c ∧ 1 ≤ T ∧ ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
      ∀ (s t : Time) (m : ℕ) (h : ℝ), T ≤ (s:ℝ) → 1 ≤ m →
        (t:ℝ) = (m:ℝ)*(s:ℝ) → 0 < h → 1 ≤ h*B t → h*B s ≤ c →
        a*m ≤ h*(B t)^2 / B s →
        let Y := tilted N (v 0) h (B t) t 0
        MemLp Y 2 P ∧ (∫ ω, (Y ω)^2 ∂P) ≤ C^2 := by
  obtain ⟨_,c,C,t₀,θ,C₁,_,_,hc,hC,ht₀,hθ,h₁,_,hu⟩ := Modulus.estimates data
  obtain ⟨_,_,_,_,routes⟩ := hu Ω P N hm
  obtain ⟨t₁,F,r,hF,hr,hflat⟩ := data.tail
  refine ⟨c/2,max t₀ t₁,half_pos hc,le_max_of_le_left ht₀,?_⟩
  intro a ha'
  let K := 5 + (2+C₁)/(θ*a)
  have hK : 5 ≤ K := le_add_of_nonneg_right (by positivity)
  have hk : 2+C₁ ≤ θ*a*K := by
    unfold K
    rw [mul_add,mul_div_cancel₀ _ (mul_pos hθ ha').ne']
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨L,hL,huse⟩ := tail_square (P := P) (by linarith only [hK] : 0 < K) hC hF hr
  refine ⟨L,hL,?_⟩
  intro s t m h hs' hm' ht hh hp hc' hratio
  have h₀ := (le_max_left _ _).trans hs'
  have hpos := zero_lt_one.trans_le (ht₀.trans h₀)
  have hst : (s:ℝ) ≤ (t:ℝ) := by
    rw [ht]
    exact le_mul_of_one_le_left hpos.le (by exact_mod_cast hm')
  have hb := data.scale.1 s hpos
  have hb' := data.scale.1 t (hpos.trans_le hst)
  -- B09 places the bin clause under its route quantifier. One realized
  -- route suffices, since the clause concerns the entire probability law.
  obtain ⟨ω,hw,hg⟩ := ((routes 0 0 s h₀).and (search_event hm)).exists
  obtain ⟨x,q,⟨cs,hq⟩,_⟩ :=
    FixedTails.attain (m := Upright.M) hg.1 (initialWindow s) 0 0
  have bins := (hw x 0 q cs (by simpa [initialWindow] using hq) (by simp [sq_nonneg])).2.2
  have hbin := bins m hm' 0 s t h₀ ht (h*B t) (mul_pos hh hb') (by
    rw [show h*B t*(B s/B t) = h*B s by field_simp]
    exact hc') 0
  refine huse _ (tilted_int hm _ _ _ _ _) (fun z hz =>
    tilt_upper_tail hm hh ha' hb hb' hC h₁ hθ hk hm' hz hratio hbin) ?_
  intro z hz
  exact (tilt_lower_tail hm hh hb' hp hK hz).trans
    (hflat Ω P N hm t (((le_max_right _ _).trans hs').trans hst) 0 z hz)

end Excess

end TetrominoDeposition.Sh.Upright.Ratios
