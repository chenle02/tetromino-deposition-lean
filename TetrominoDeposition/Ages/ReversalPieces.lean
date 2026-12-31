/-
Le Chen. Using opposite choices on the two paths without independence between paths. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Reversal
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u a r k K D w σ t L m A B : ℝ} {i j : ℤ}

lemma reversal_pieces (hc : 0 < k) (hK : 0 < K) :
    ∃ c H : ℝ, 0 < c ∧ 0 < H ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
      {u r a D w : ℝ}, LineInput.{v} → X.KernelInput → 0 ≤ r → 0 ≤ a → 0 < D → 0 < w →
      X.TwoStarts k K u r D w → ∀ n N : ℕ, (N:ℝ) ≤ k/4*(n*w) →
      X.law.real (X.reversal a (n*r) u (n*(H*D)) N)ᶜ ≤ 4*Real.exp (-c*n) := by
  obtain ⟨t,L,ht,hL,hs⟩ := travel_steps.{v} hc hK
  refine ⟨min (t*k/8) (k/4),L+1,by positivity,by positivity,?_⟩
  intro Ω _ X u r a D w h hk hr ha hD hw hg n N hN
  obtain ⟨f,g,hf,hg,_,hgap,_,hf',hg'⟩ := hg
  let p := ∫ ω,(f (X.record r ω):ℝ) ∂X.law
  let q := ∫ ω,(g (X.record r ω):ℝ) ∂X.law
  have he : k*w ≤ q-p := hgap.trans_eq (integral_sub hg'.1 hf'.1)
  have h₁ := travel_tail h hk hr hc ht hD hw (hs h hk hr hD hw
    (show |(1:ℝ)| = 1 by norm_num) hg hg') n 0
  have h₂ := travel_tail h hk hr hc ht hD hw (hs h hk hr hD hw
    (show |(-1:ℝ)| = 1 by norm_num) hf hf') n N
  have hd := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr
  rw [← travel_shift h hk ha hd] at h₁ h₂
  refine le_trans ?_ ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring)))
  refine measureReal_mono ?_
  intro ω h'
  by_contra hn
  obtain ⟨ha',hb'⟩ := not_or.mp hn
  obtain ⟨i,b,hi,hi',hb⟩ := not_not.mp ha'
  obtain ⟨j,d,hj,hj',hd'⟩ := not_not.mp hb'
  refine h' ⟨i,j,?_,⟨b,hi,hb⟩,d,hj,hd'⟩
  simp only [Int.cast_zero,sub_zero,one_mul,neg_mul,Int.cast_natCast] at hi' hj'
  have hji : (j:ℝ) ≤ i := by
    unfold p q at he
    linarith only [hi',hj',hN,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_nonneg (α := ℝ) N]
  exact_mod_cast hji

end Diagram

end TetrominoDeposition.Ages
