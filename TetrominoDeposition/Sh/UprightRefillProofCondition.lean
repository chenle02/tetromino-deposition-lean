/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Regular radii. Adapted from Sh.Refill.Condition
and Sh.Refill.RegularOrigin (SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofGrid
public import TetrominoDeposition.Exchange.OptionsRadii

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ρ n e K ζ J : ℝ} {S : Scales} {d : Data}

lemma condition (he : 0 < e) (hD : (scales ρ n).Nonempty)
    {fail : ℕ → Set (Ω × Ω)} (hf : ∀ j ∈ scales ρ n, MeasurableSet (fail j))
    (hk : 0 ≤ K)
    (hp : (P.prod P).real {x | e/40 * ((scales ρ n).card : ℝ) <
      (((scales ρ n).filter fun j => x ∈ fail j).card : ℝ)} ≤ K) :
    ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ (40/e)*K ∧
      ∀ ω ∈ E, Most ρ n (e/2) fun j => P.real {y | (ω,y) ∈ fail j} ≤ 1/10 := by
  let I := scales ρ n
  let F := {x | e/2 * (I.card : ℝ) <
    ((I.filter fun j => 1/10 < P.real {y | (x,y) ∈ fail j}).card : ℝ)}
  have h : P F ≤ ENNReal.ofReal (40/e) * ENNReal.ofReal K :=
    rareRadiiSupply Ω Ω P P I fail e _ he hf
      ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hk).2 hp)
  refine ⟨(toMeasurable P F)ᶜ,(measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · rw [compl_compl,measureReal_def,measure_toMeasurable]
    rw [← ENNReal.ofReal_mul (by positivity)] at h
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  · intro x hx
    have hh : x ∉ F := fun hm => hx (subset_toMeasurable _ _ hm)
    refine ⟨hD,?_⟩
    simp only [not_le]
    exact le_of_not_gt hh

omit [IsProbabilityMeasure P] in
lemma across_origins (hd : Regime S ρ ζ d) (hz : ζ ≤ 1) (hk : 0 ≤ K)
    {R : Cut → Ω → Prop}
    (h : ∀ z ∈ origins d, ∃ E : Set Ω, MeasurableSet E ∧
      P.real Eᶜ ≤ K*d.n^(-(J+6)) ∧ ∀ ω ∈ E, ∀ o ∈ bulk d.n d.H ρ, origin o = z → R o ω) :
    ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ (6*K)*d.n^(-J) ∧
      ∀ ω ∈ E, ∀ o ∈ bulk d.n d.H ρ, R o ω := by
  have hn := zero_lt_one.trans_le hd.1.1
  choose! G hm hp hr using h
  refine ⟨⋂ z ∈ origins d, G z,MeasurableSet.biInter (origins d).countable_toSet hm,?_,?_⟩
  · have he : (⋂ z ∈ origins d, G z)ᶜ = ⋃ z ∈ origins d, (G z)ᶜ := by ext; simp
    rw [he]
    calc _ ≤ ∑ z ∈ origins d, P.real (G z)ᶜ := measureReal_biUnion_finset_le _ _
         _ ≤ ∑ _z ∈ origins d, K*d.n^(-(J+6)) := Finset.sum_le_sum hp
         _ ≤ _ := by
           rw [Finset.sum_const,nsmul_eq_mul]
           refine (mul_le_mul_of_nonneg_right (origins_size hd hz) (by positivity :
             0 ≤ K*d.n^(-(J+6)))).trans_eq ?_
           rw [show (-J:ℝ) = 6 + (-(J+6)) by ring,Real.rpow_add hn]
           ring
  · intro ω hω o ho
    have hi := mem_origins hd ho
    exact hr _ hi ω (mem_iInter₂.mp hω _ hi) o ho rfl

lemma split_most {F G H : ℕ → Prop} {a b : ℝ} (ha : Most ρ n a F)
    (hb : Most ρ n b G) (he : a+b ≤ e)
    (ht : ∀ j ∈ scales ρ n, F j → G j → H j) : Most ρ n e H := by
  let I := scales ρ n
  have hs : (I.filter fun j => ¬ H j) ⊆
      (I.filter fun j => ¬ F j) ∪ (I.filter fun j => ¬ G j) := by
    intro j hj
    simp only [Finset.mem_union, Finset.mem_filter] at hj ⊢
    exact or_iff_not_imp_left.mpr fun hf =>
      ⟨hj.1, fun hg => hj.2 (ht j hj.1 (by by_contra h; exact hf ⟨hj.1,h⟩) hg)⟩
  have hc := Nat.cast_le (α := ℝ) |>.mpr
    ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))
  rw [Nat.cast_add] at hc
  refine ⟨ha.1,hc.trans ((add_le_add ha.2 hb.2).trans ?_)⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right he (by positivity)

end TetrominoDeposition.Sh.Upright.Refill
