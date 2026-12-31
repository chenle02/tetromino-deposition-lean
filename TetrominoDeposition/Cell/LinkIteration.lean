/-
Le Chen. The last tracking phase and the connection to a prescribed site. Book, Chapter 14.
Physical units, fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.LinkSchedule

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

lemma link_iteration (hc : MarkedClocks α P N M) (ha : 0 < (α:ℝ))
    (hf : LinkTail P N M V (θ*h) B D) (hD : 0 ≤ D)
    (hV : 1 < V) (hg : 0 < g) (hv : velocity P N (marks ∘ M) 0 ≤ g*(V-1))
    (hθ : 0 < θ) (hθ' : θ ≤ 1/13) (hh : 0 < h) (hξ : 0 ≤ ξ)
    (hθb : 4*θ ≤ b) (ht : (t:ℝ) ≤ B) (j : ℕ) (hb : b+j*ξ+g ≤ (α:ℝ))
    (h₀ : 1 ≤ (linkTime θ t j:ℝ)) (he : 2*(θ*h) ≤ g*linkTime θ t j)
    (hterm : (linkTime θ t j:ℝ)*velocity P N (marks ∘ M) 0 ≤ C)
    (hs : ∀ i < j, let l : ℝ := linkTime θ t i
                   2*h ≤ l ∧ 1 ≤ θ*l ∧
                   ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 12*θ*l*r ≤ h ∧
                     12*θ*h/r ≤ ξ*((1-θ)*l))
    (x y : ℤ) (hx : |(x:ℝ)-y| ≤ b*t) :
    let v := velocity P N (marks ∘ M)
    P.real (linkFailure N M v V t x y (j*h+C)) ≤ (4*j+3)*D := by
  intro v
  let L := linkTime θ t
  have run : ∀ i ≤ j, ∀ z : ℤ, |(x:ℝ)-z| ≤ (b+i*ξ)*(L i) →
      P.real (linkFailure N M v V (L i) x z (((j:ℝ)-i)*h+C)) ≤ (4*((j:ℝ)-i)+3)*D := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self =>
      intro z hz
      rw [sub_self,mul_zero,zero_mul,zero_add,zero_add]
      refine terminal_tests hc ha hf hD (by linarith) hv h₀
        ((link_time_bound hθ hθ' t j).trans ht) he
        (hz.trans (mul_le_mul_of_nonneg_right (by linarith) (L j).2)) ?_
      exact sub_nonpos.mpr ((best_zero (cell_convex hc) (by linarith : 0 < V) _ _).trans hterm)
    | of_succ i hi ih =>
      intro z hz
      obtain ⟨hh',h₁,r,hr,hr',hk,h₃⟩ := hs i hi
      have hi' : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
      have hi'' : (i:ℝ) ≤ j := by linarith
      have h₄ := mul_le_mul_of_nonneg_right hi'' hξ
      have h₅ : 0 ≤ (i:ℝ)*ξ := by positivity
      have hu := link_time_step hθ' t i
      have hv' : 0 ≤ (4*((j:ℝ)-↑(i+1 : ℕ))+3)*D := by
        push_cast
        exact mul_nonneg (by linarith) hD
      rw [show ((j:ℝ)-i)*h+C = h+(((j:ℝ)-↑(i+1 : ℕ))*h+C) by push_cast; ring,
        show (4*((j:ℝ)-i)+3)*D = 4*D+(4*((j:ℝ)-↑(i+1 : ℕ))+3)*D by push_cast; ring]
      refine link_tick hc ha hf hD hV hg hv (by linarith) (by linarith) hh hh' hθ hθ'
        hr hr' hk hu h₁ ((link_time_bound hθ hθ' t i).trans ht) (ξ:=ξ)
        (by rw [hu]; exact h₃) hv' x z hz ?_
      rw [show b+(i:ℝ)*ξ+ξ = b+↑(i+1 : ℕ)*ξ by push_cast; ring]
      exact ih
  simpa [L] using run 0 (Nat.zero_le j) y (by simpa [L] using hx)

end Chord

end TetrominoDeposition.Cell
