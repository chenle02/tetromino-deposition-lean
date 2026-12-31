/- Le Chen. V.3. Sum over the subsets of at least half the panels. Book, Chapters 16 and 20.
Adapted from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.AnchorClose.Product
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.SquareClose
open Shells Shells.Interior
open Cell (AxisZ Tag)
open Shells.Diameter (panel slab)
open Shells.Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω] (D : World Ω)

def Trials (a t p : ℝ) (E : ℕ → ℤ → Set Cell.Copies) : Prop :=
  ∀ j i, MeasurableSet (E j i) ∧ PairLocal (a+j*t) (a+j*t+t) (E j i) ∧
    (D.μ.prod D.μ).real (E j i) ≤ p

variable {a t r : ℝ} {E : ℕ → ℤ → Set Cell.Copies}

lemma subset_bound (ht : 0 < t) (hr : 0 < r) (hu : r ≤ 1)
    (he : Trials D a t ((r/2)^2) E) (b : ℕ → ℤ) (m : ℕ)
    (J : Finset ℕ) (hj : m ≤ 2*J.card) :
    (D.μ.prod D.μ).real (⋂ j : ↥J, E j.val (b j.val)) ≤ (r/2)^m := by
  rw [panel_product D ht (fun j => (he _ _).1) (fun j => (he _ _).2.1)]
  refine (Finset.prod_le_prod₀ (fun i _ => measureReal_nonneg) (fun i _ =>
    (he i.val (b i.val)).2.2)).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_coe,← pow_mul]
  exact pow_le_pow_of_le_one (by positivity) ((half_le_self hr.le).trans hu) hj

lemma frequent_bound (ht : 0 < t) (hr : 0 < r) (hu : r ≤ 1)
    (he : Trials D a t ((r/2)^2) E) (b : ℕ → ℤ) (m : ℕ) :
    (D.μ.prod D.μ).real (twinFrequent E m b) ≤ r^m := by
  let S := (Finset.range m).powerset.filter (fun J => m ≤ 2*J.card)
  let F (J : Finset ℕ) := ⋂ j : ↥J, E j.val (b j.val)
  have hs : twinFrequent E m b ⊆ ⋃ J ∈ S, F J := by
    rintro Z ⟨J,hJ,hj,h⟩
    exact mem_iUnion₂.mpr ⟨J,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ,hj⟩,
      mem_iInter.mpr (fun j => h _ j.property)⟩
  have hJ : (S.card : ℝ) ≤ 2^m := by
    have hm := Finset.card_le_card (show S ⊆ (Finset.range m).powerset from
      Finset.filter_subset _ _)
    rw [Finset.card_powerset,Finset.card_range] at hm
    exact_mod_cast hm
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le S F).trans
    ((Finset.sum_le_sum fun J h => subset_bound D ht hr hu he b m J
      (Finset.mem_filter.mp h).2).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ (r/2)^m)).trans_eq ?_
  rw [← mul_pow,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end TetrominoDeposition.Sh.SquareClose
