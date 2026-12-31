/-
Le Chen. Uniform rounding to a fixed number of output sites. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapMeshGeometry
public import TetrominoDeposition.Ages.GapRowEvents
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
/-- The integer index set is fixed before taking the record limit. -/
lemma window_net {ρ : ℝ} (hρ : 0 < ρ) (hA : 1 ≤ A) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∃ F : Finset ℤ,
      (∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n → ∃ j ∈ F, |(j:ℝ)| ≤ (A+1)*Y.W n ∧
        |(i:ℝ)-j| ≤ ρ*Y.W n) ∧
      ∀ t : ℝ, 0 ≤ t → (ν.prod X.law).real
        {z | ∃ j ∈ F, |(j:ℝ)| ≤ (A+1)*Y.W n ∧ ε*Y.B n < |Y.dev n (after X t z) j|} ≤ δ := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (1/ρ) (show (1:ℝ) < 2 from one_lt_two)
  have hJ' : 1 ≤ ρ*(2:ℝ)^J := (div_le_iff₀' hρ).mp hJ.le
  let L := 2*A*(2:ℝ)^J+1
  let I := Finset.Icc ⌈-L⌉ ⌊L⌋
  let η := δ/((I.card:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  have hν := G.limit.1
  have ha : 1 ≤ A+1 := hA.trans (le_add_of_nonneg_right zero_le_one)
  filter_upwards [Y.level_large G J,Y.point_small ha he hη G] with n hn hp
  let f := fun j : ℤ => j*2^(Y.level n-J)
  let F := I.image f
  refine ⟨F,?_,?_⟩
  · intro i hi
    obtain ⟨q,hq,hg⟩ := mesh_site hn (Y.upper n) hA i hi
    have hmem : q ∈ I := by
      rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor]
      exact abs_le.mp hq
    obtain ⟨hu,hw⟩ := mesh_size hρ hn hJ' (Y.lower n)
    refine ⟨f q,Finset.mem_image_of_mem f hmem,?_,hg.trans hu⟩
    have h₁ := abs_sub_le (f q:ℝ) (i:ℝ) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at h₁
    exact h₁.trans ((add_le_add (hg.trans hw) hi).trans_eq (by ring))
  intro t ht
  let E := fun j : ℤ => {z | |(j:ℝ)| ≤ (A+1)*Y.W n ∧ ε*Y.B n < |Y.dev n (after X t z) j|}
  have h₁ (j : ℤ) : (ν.prod X.law).real (E j) ≤ η := by
    by_cases hj : |(j:ℝ)| ≤ (A+1)*Y.W n
    · have hm : MeasurableSet {P | ε*Y.B n < |Y.dev n P j|} :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp (Y.dev_measurable n j))
      refine le_trans ?_ (((G.inv.2 t ht).1.measureReal_eq hm).trans_le (hp j hj))
      exact measureReal_mono fun _ hu => hu.2
    simp only [E,hj,false_and,ofPred_false,measureReal_empty,hη.le]
  refine le_trans ?_ ((measureReal_biUnion_finset_le F E).trans
    ((Finset.sum_le_sum fun j _ => h₁ j).trans ?_))
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro _ ⟨j,hj,hj'⟩
    exact mem_iUnion₂.mpr ⟨j,hj,hj'⟩
  rw [Finset.sum_const,nsmul_eq_mul]
  have hcard : (F.card:ℝ) ≤ I.card := by exact_mod_cast (Finset.card_image_le (f := f) (s := I))
  exact (mul_le_mul_of_nonneg_right (hcard.trans (le_add_of_nonneg_right zero_le_one))
    hη.le).trans_eq (mul_div_cancel₀ _ (by positivity))

end GapRow

end Diagram

end TetrominoDeposition.Ages
