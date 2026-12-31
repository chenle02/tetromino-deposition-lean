/-
Le Chen. Separation of distant columns in a short final interval. Book L:rc-apart, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Apart.Scales
public import TetrominoDeposition.Ring.Apart.Transfer
public import TetrominoDeposition.Ring.ConditionalReturn.Closure
public import TetrominoDeposition.Ring.ConditionalExit.Closure
public import TetrominoDeposition.Ring.ShiftLow.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical Lift Returns Intervals Separation

attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- Fix the two first-moment thresholds before shortening the interval.
The shortfall depth and probability can then depend on its relative length. -/
theorem apart.{u} : Apart.{u} := by
  intro α ha
  obtain ⟨exist,hret⟩ := conditionalReturn.{u} α ha
  refine ⟨exist,?_⟩
  intro B t₀ a R F c hr hF hc C p hC hp δ t₁ q hδ hq C₀ hC₀
  obtain ⟨G,hG,ret⟩ := hret B t₀ a R F c hr hF hc C p 1 hC hp le_rfl
  let K := max 1 (max (10*C₀) (10*G))
  have hK : 1 ≤ K := le_max_left _ _
  have hKG : 10*G ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hKC : 10*C₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨c₀,c₁,C',d₀,hc₀,hc₁,hC',hd₀,exit⟩ :=
    (conditionalExit.{u}.2 α ha).2 B t₀ a R F c hr hF hc
  obtain ⟨ℓ₀,hℓ₀,hle,scale⟩ := scales hr.2.1 hr.2.2.1 hc₀ hc₁ hC' hd₀ hK
  refine ⟨ℓ₀,hℓ₀,hle,?_⟩
  intro ℓ hℓ hsmall
  let k := 3*K*Real.sqrt (2/ℓ)
  have hk : 1 ≤ k := by
    have hs : 1 ≤ Real.sqrt (2/ℓ) := by
      rw [Real.one_le_sqrt]
      exact (le_div_iff₀ hℓ).mpr (by linarith only [hsmall,hle])
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hK]) hs
  obtain ⟨S,η,hS,hη,shift⟩ := (shiftLow.{u} α ha).2 B t₀ a R F c hr hF hc
    δ t₁ q hδ hq 1 k le_rfl hk
  obtain ⟨L₀,hL₀,large⟩ := cutoff hr hℓ hS
  have hK' := zero_lt_one.trans_le hK
  refine ⟨L₀,7/10 * η * K,hL₀,by positivity,?_⟩
  intro Ω _ P _ N M hm v hpen hj hshort L _ hL T ht he r hlo hhi
  have hl := hL₀.trans hL
  have hl' : 3 ≤ L := by omega
  have hs := large L hL T ht he r hlo
  have hs' := hS.trans hs
  let A := B T
  let b := B r
  let d := A^2/8/b^2
  have hA : 0 < A := hr.2.2.2.1 _ ht
  have hb : 0 < b := hr.2.2.2.1 _ hs'
  obtain ⟨hd,hprob,hcost,hdepth,hwidth⟩ := scale ℓ hℓ hsmall hr ht hs' hlo hhi
  have hbL : b^2 ≤ (L:ℝ) := hwidth.trans_eq he
  have hdL : d*b^2 = (L:ℝ)/8 := by
    unfold d
    rw [div_mul_cancel₀ _ (by positivity),show A^2 = (L:ℝ) from he]
  intro U _ Q _ w h hw hh hi Z hz hmean H x y far
  have ret' := ret Ω P N M hm hpen hj L hl' 0 r bot_le
  simp only [NNReal.coe_zero,sub_zero,ENNReal.ofReal_one] at ret'
  obtain ⟨_,_,_,m₁,_,mg⟩ := ret' hs' hbL y.val
  have hg := return_prob hA hwidth hG hKG m₁ ((le_add_of_nonneg_right lpNorm_nonneg).trans mg)
  have sh := shift Ω P N M hm hpen hshort L hl 0 r bot_le
  simp only [NNReal.coe_zero,sub_zero] at sh
  have he' : v*r - k*b ≤ v*r - 3*(K*A) := by
    rw [← mul_assoc 3]
    exact sub_le_sub_left hdepth _
  have inj := inject_band (L := L) (z := ((x.val:ℤ):ℝ)) (d := (L:ℝ)/8)
    (by have hpos : 0 < (L:ℝ) := by positivity
        linarith)
  have lowTest := (sh hs x.val).2.2 _ _ (by positivity) he' inj
  obtain ⟨_,hmass,hcomp⟩ := exit Ω P N M hm hpen r hs' (x.val:ℤ) d hd
  have hx := ((hcomp L hl').2.trans hmass).trans hprob
  change P.real {ω | onRing L r (exitStarts (x.val:ℤ) (b^2),(x.val:ℤ),d*b^2)
    (v*r - c₀*d*b) (N ω) (M ω)} ≤ 1/10 at hx
  rw [hdL] at hx
  have hbound : v*r - c₀*d*b ≤ v*r - 3*(K*A) := by
    rw [← mul_assoc 3]
    exact sub_le_sub_left hcost _
  have hf := flat hm ha hl far hbL hbound lowTest hg hx
  rw [mul_assoc (7/10 * η)]
  refine transfer hm hl (mul_pos hK' hA) hη hf hw hh hi hz ?_
  exact (mul_le_mul_of_nonneg_left hmean (by norm_num : (0:ℝ) ≤ 10)).trans
    ((mul_assoc 10 C₀ A).symm.le.trans (mul_le_mul_of_nonneg_right hKC hA.le))

end TetrominoDeposition.Ring
