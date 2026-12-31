/-
Le Chen. C2 of P:sh-contacts. One cutoff for the short-wait cost over all prices.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Lower.Cost
public import TetrominoDeposition.Sh.Lower.CostGeometric

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Lower

open Graphical

universe u

private lemma cost_small_at {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (hc : Clocks P N)
    (t : Time) (n : ℕ) (J D c' om : ℝ) {U : ℝ} (hu : 0 ≤ U)
    (hb : ∀ m : ℕ,
      (∑' a : ℤ, ∫⁻ s in Ioc (0:ℝ) (t:ℝ), failCost P N t s.toNNReal n a J D c' om m) ≤
        ENNReal.ofReal (U * (1/2)^m)) (L : ℕ) :
    (∑' a : ℤ, ∫⁻ s in Ioc ((t:ℝ)/2) (t:ℝ),
      failCost P N t s.toNNReal n a J D c' om L +
        ∑' e : ℕ, failCost P N t s.toNNReal n a J D c' om (L+e)) ≤
      ENNReal.ofReal (3*U * (1/2)^L) := by
  refine (cost_split hc t n J D c' om L).trans ?_
  refine le_trans (b := ENNReal.ofReal (U * (1/2)^L) +
    ∑' e : ℕ, ENNReal.ofReal (U * (1/2)^L * (1/2)^e)) ?_ ?_
  · refine add_le_add (hb L) (tsum_le_tsum fun e => (hb (L+e)).trans_eq ?_)
    rw [pow_add,mul_assoc]
  · rw [sum_cost_halves (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- Choose the exponent first. All the list constants may then enter
the threshold, before choosing the law, the duration or the distance. -/
lemma fail_cost_small (hj : AnchorContacts.{u}) :
    ∃ om : ℝ, 0 < om ∧ om < 1 ∧
      ∀ J D c' : ℝ, 0 < J → 1 ≤ D → 0 < c' → ∀ ε : ℝ, 0 < ε →
      ∃ m₀ : ℕ, ∀ L : ℕ, m₀ ≤ L →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ n : ℕ, 1 ≤ n →
        (∑' a : ℤ, ∫⁻ s in Ioc ((t:ℝ)/2) (t:ℝ),
          failCost P N t s.toNNReal n a J D c' om L +
            ∑' e : ℕ, failCost P N t s.toNNReal n a J D c' om (L+e)) ≤
          ENNReal.ofReal ε := by
  obtain ⟨η,C,hη,hη₁,hC,hM⟩ := hj 1 le_rfl
  refine ⟨η/2,half_pos hη,by linarith,?_⟩
  intro J D c' hJ hD hc ε hε
  obtain ⟨S,hS,hs⟩ := cost_series hJ hD hC hc (show η/2 < 1 by linarith)
    (show η/2 < η by linarith)
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  let U := 2 * (S*D)
  have hu : 0 < U := by unfold U; positivity
  obtain ⟨m₀,hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε/(3*U) by positivity)
    (by norm_num : (1/2:ℝ) < 1)
  refine ⟨m₀,?_⟩
  intro L hL Ω _ P _ N hN t ht n hn
  have ht₀ : 0 < t := lt_of_lt_of_le (by norm_num : (0:Time) < 2) ht
  have hAB : Contacts.Separated [(0,0)] [(n,0)] := by
    refine ⟨by simp,by simp,?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hx hy
    subst x
    subst y
    change (0:ℤ) < n
    exact_mod_cast (show 0 < n from hn)
  have hterm := hs (Contacts.moment P N t [(0,0)] [(n,0)] 1)
    (fun h hh => (hM Ω P N hN t ht₀ _ _ hAB h hh).2.2)
  refine le_trans (cost_small_at hN t n J D c' (η/2) hu.le ?_ L) ?_
  · intro m
    rw [cost_mean hN]
    refine (cost_cutoff hS.le hD₀.le hterm m).trans_eq ?_
    unfold U
    congr 1
    ring
  · have hdec : (1/2:ℝ)^L ≤ (1/2)^m₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hL
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hdec.trans hm.le)

end TetrominoDeposition.Sh.Lower
