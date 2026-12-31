/-
Le Chen. T:rate-classification, shortening the word and increasing the atom costs. Book,
Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.RateClassificationTarget
public import TetrominoDeposition.Ring.PastStationary

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.FiniteRing.Rate

open Graphical TetrominoDeposition.Ring

lemma least {μ : Measure Mark} [IsProbabilityMeasure μ] (hp : 0 < interactionMass μ) :
    0 < LineVariance.leastMass μ ∧ LineVariance.leastMass μ ≤ 1 := by
  let V := {p : ℝ | 0 < p ∧ ∃ g : Mark, μ.real {g} = p}
  have hf : V.Finite :=
    (Set.finite_range fun g : Mark => μ.real {g}).subset fun _ h => h.2
  obtain ⟨g,_,hg⟩ := atom_of_mass hp
  have hn : V.Nonempty := ⟨_,hg,g,rfl⟩
  have he : LineVariance.leastMass μ ∈ V := hn.csInf_mem hf
  obtain ⟨a,ha⟩ := he.2
  exact ⟨he.1, ha ▸ (measureReal_le_one (μ := μ) (s := {a}))⟩

lemma positive {a : ℝ} (ha : 0 < a) (m : ℕ) : 0 < rateCoefficient m a := by
  unfold rateCoefficient tau
  positivity

private lemma prod {L : ℕ} (μ : Measure Mark) (w : List (Letter L)) (a : ℝ)
    (ha : 0 ≤ a) (h : ∀ b ∈ w, a ≤ μ.real {b.2}) :
    a ^ w.length ≤ (w.map fun b => μ.real {b.2}).prod := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.length_cons,pow_succ',List.map_cons,List.prod_cons]
    exact mul_le_mul (h b (by simp)) (ih (fun x hx => h x (List.mem_cons_of_mem b hx)))
      (pow_nonneg ha _) (ha.trans (h b (by simp)))

lemma compare {L : ℕ} [NeZero L] (μ : Measure Mark)
    {P : Finset (ZMod L)} (hc : P.card ≤ 20)
    {m : ℕ} (hm : 1 ≤ m) (w : List (Letter L)) (hw : w.length ≤ m)
    {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) (hs : ∀ b ∈ w, a ≤ μ.real {b.2}) :
    1 / (L : ℝ)^2 * rateCoefficient m a ≤ wordProbability μ P w / (312*tau*(L:ℝ)^2) := by
  have ht : 0 < tau := by norm_num [tau]
  have he : Real.exp (-20*tau) ≤ Real.exp (-(P.card:ℝ)*tau) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (by exact_mod_cast hc)) ht.le
  have hx : tau*a ≤ 1 := (mul_le_of_le_one_right ht.le hu).trans (by norm_num [tau])
  have hg : (tau*a)^m ≤ tau^w.length * (w.map fun b => μ.real {b.2}).prod := by
    refine (pow_le_pow_of_le_one (by positivity) hx hw).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (prod μ w a ha.le hs) (by positivity)
  have hf : (w.length.factorial : ℝ) ≤ m.factorial := by
    exact_mod_cast Nat.factorial_le hw
  have hp : Real.exp (-20*tau) * (tau*a)^m / m.factorial ≤ wordProbability μ P w := by
    have hmul := mul_le_mul he hg (by positivity) (Real.exp_pos _).le
    refine (div_le_div₀ (le_trans (by positivity) hmul) hmul (by positivity) hf).trans_eq ?_
    unfold wordProbability
    ring
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hp (by positivity : 0 ≤ 312*tau*(L:ℝ)^2))
  unfold rateCoefficient
  rw [mul_pow,show tau^m = tau^(m-1)*tau by rw [← pow_succ,Nat.sub_add_cancel hm]]
  field_simp

end TetrominoDeposition.FiniteRing.Rate
