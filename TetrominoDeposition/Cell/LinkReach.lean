/-
Le Chen. The last tracking phase and the connection to a prescribed site. Book, Chapter 14.
Physical units, fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.LinkFailure
public import TetrominoDeposition.Cell.ReachClosure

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

lemma reach_from_price {m : Bits} (hn : good n) (hd : exactDepth n)
    (h₁ : (l:ℝ)*v p-e ≤ laterValue n (marks m) 0 l y p)
    (h₀ : laterValue n (marks m) 0 l y 0 ≤ (l:ℝ)*v 0+e)
    (hp : a*|p| ≤ v p) (hV : v 0 ≤ g*(|p|-1)) (he : 2*e ≤ g*l) :
    ∃ z, canReach n m 0 l z y ∧ (a-g)*l*|p| ≤ p*((z:ℝ)-y) := by
  obtain ⟨k,hk,hi,hj⟩ := chosen_weight hn hd (marks m) 0 l y p
  rw [zero_add] at hk
  obtain ⟨cs,hr⟩ := hk
  refine ⟨_,canReach.of_route hr,?_⟩
  have ht : 0 ≤ (l:ℝ) := l.2
  have h₂ := (hj 0).trans h₀
  rw [zero_mul,add_zero] at h₂
  have h₃ := h₁.trans_eq hi.symm
  linarith only [h₂,h₃,he,mul_le_mul_of_nonneg_left hp ht,
    mul_le_mul_of_nonneg_left hV ht]

lemma link_from_prices {m : Bits} (hn : good n) (hd : exactDepth n)
    (hV : 0 < V) (hr : v 0 ≤ g*(V-1)) (hf : ∀ p, a*|p| ≤ v p)
    (he : 2*e ≤ g*l) (hx : |(x:ℝ)-y| ≤ (a-g)*l)
    (ht : ∀ p ∈ ({0,V,-V} : Finset ℝ),
      |laterValue n (marks m) 0 l y p - (l:ℝ)*v p| ≤ e) :
    ∃ k ∈ weightsAt n (marks m) 0 l x y, 0 ≤ (k:ℝ) := by
  have h₀ := sub_le_iff_le_add'.mp (abs_le.mp (ht 0 (by simp))).2
  have aux (p : ℝ) (hp : |p| = V) (hi : p ∈ ({0,V,-V} : Finset ℝ)) :=
    reach_from_price (p:=p) (v:=v) hn hd
      (by linarith only [(abs_le.mp (ht p hi)).1]) h₀ (hf p) (by rwa [hp]) he
  obtain ⟨i,hi,hi'⟩ := aux (-V) (by simp [abs_of_pos hV]) (by simp)
  obtain ⟨j,hj,hj'⟩ := aux V (abs_of_pos hV) (by simp)
  rw [abs_neg,abs_of_pos hV] at hi'
  rw [abs_of_pos hV] at hj'
  have hix : i ≤ x := by
    have h : (i:ℝ) ≤ x := le_of_mul_le_mul_left
      (by linarith only [hi',mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hV.le]) hV
    exact_mod_cast h
  have hxj : x ≤ j := by
    have h : (x:ℝ) ≤ j := le_of_mul_le_mul_left
      (by linarith only [hj',mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hV.le]) hV
    exact_mod_cast h
  have hx' := (reach_interval (x:=x) hn zero_le).mpr
    ⟨((reach_interval hn zero_le).mp hi).1.trans hix,hxj.trans ((reach_interval hn zero_le).mp hj).2⟩
  obtain ⟨k,_,cs,hk⟩ := optimal_weight hn zero_le hx'
  exact ⟨k,⟨cs,hk⟩,by exact_mod_cast (cell_size hk).2.1⟩

end Chord

end TetrominoDeposition.Cell
