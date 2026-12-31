/-
Le Chen. Late Poisson lower bounds from the one-block comparison. Book L:rc-late, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.LateLower.Blocks
public import TetrominoDeposition.Ring.ConditionalArray.Closure
public import TetrominoDeposition.Ring.ShiftLow.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical Lift Returns Late Passages

/-- Choose the array constant before the shortfall depth. A large
width then puts every match beyond the common shortfall cutoff. -/
theorem lateLower_of.{v} (hbr : BlockReplace.{v}) : LateLower.{v} := by
  intro α ha
  obtain ⟨exist,harray⟩ := conditionalArray.{v} α ha
  refine ⟨exist,?_⟩
  intro B t₀ a b R F c hrat hab hb hub hF hc C p hC hp δ t₁ q hδ hq
  obtain ⟨L₁,G,hL₁,hG,hbound⟩ :=
    (harray B t₀ a b R F c hrat hab hb hub hF hc C p hC hp).1 4 (by norm_num)
  obtain ⟨S,η,hS,hη,hshift⟩ := (shiftLow.{v} α ha).2 B t₀ a R F c hrat hF hc
    δ t₁ q hδ hq 1 (2*G+2) le_rfl (by linarith)
  obtain ⟨m,hm⟩ := exists_nat_gt ((B S)^2)
  refine ⟨max L₁ m, Real.sqrt (η/2), hL₁.trans (le_max_left _ _), by positivity,?_⟩
  intro Ω _ P _ N M hclk v hpen hj hshort L _ hL T ht hmatch t u htu s A hs H X Y
  obtain ⟨hL',hm'⟩ := max_le_iff.mp hL
  have hl := hL₁.trans hL'
  have hl' : 3 ≤ L := by omega
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (hrat.1.trans ht)
  have hA : 0 < A := hrat.2.2.2.1 T ht
  have hst : S ≤ T := by
    by_contra! h
    have he := pow_le_pow_left₀ hA.le (hrat.2.2.2.2.1 ht hS h.le) 2
    exact hm.not_ge (((Nat.cast_le.mpr hm').trans_eq hmatch.symm).trans he)
  have hwin := hbound Ω P N M hclk hpen hj L hL' T ht hmatch
  have hR (x y : Time) (hxy : x ≤ y) :
      let Z := fun ω => flatRange (window L N M x y ω)
      MemLp Z 4 P ∧ lpNorm Z 4 P ≤ G*A := by
    have h := (hwin x y hxy).2.2
    simp only [ENNReal.ofReal_ofNat] at h
    exact h
  have hD (x y : Time) (hxy : x ≤ y) (he : (y:ℝ)-x = T) :
      let Z := fun ω => cost (window L N M x y ω) (v*T)
      MemLp Z 4 P ∧ lpNorm Z 4 P ≤ G*A := by
    have h := ((hwin x y hxy).1 he.le).2
    simp only [he,ENNReal.ofReal_ofNat] at h
    exact h
  have hE (x y : Time) (hxy : x ≤ y) (he : (y:ℝ)-x = T) :
      η ≤ P.real (window L N M x y ⁻¹' lowWords L (v*T - (2*G+2)*A)) := by
    have h := (hshift Ω P N M hclk hpen hshort L hl x y hxy (hst.trans_eq he.symm) 0).2.1
    simp only [he,one_mul,hmatch] at h
    exact h
  have bound := blocks hbr hclk hl' hT hA hη (v*T) G hR hD hE htu hs
  exact ⟨profile_meas L hclk t u,output_two hclk hl' htu (some 0),output_two hclk hl' htu none,
    bound (some 0),bound none⟩

end TetrominoDeposition.Ring
