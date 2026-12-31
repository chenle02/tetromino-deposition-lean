/-
Le Chen. I6. Adapted from Sh/Lower/VarianceSum. Telescoping at fixed prices from distance
one. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightLower.VariancePrices

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical Cell.Competition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {t : Time} {L : ℝ}

/-- The envelope uses only centring and the first absolute moment.
Compare Cell.Competition.price_envelope, with an arbitrary difference. -/
private lemma envelope {X : Ω → ℝ} (hi : Integrable X P) (he : (∫ ω, X ω ∂P) = 0)
    (hu : (∫ ω, |X ω| ∂P) ≤ 2*L) (a : ℝ) :
    max (-a) 0 ≤ (∫ ω, max (X ω-a) 0 ∂P) ∧
    (∫ ω, max (X ω-a) 0 ∂P) ≤ max (-a) 0 + 2*L := by
  have hx : Integrable (fun ω => X ω-a) P := hi.sub (integrable_const _)
  have hv : Integrable (fun ω => max (X ω-a) 0) P := hx.pos_part
  constructor
  · refine max_le ?_ (integral_nonneg fun _ => le_max_right _ _)
    have hh := integral_mono hx hv fun ω => le_max_left (X ω-a) 0
    simpa only [integral_sub hi (integrable_const a), he, integral_const,
      probReal_univ, one_smul, zero_sub] using hh
  · have h := integrable_const (μ := P) (max (-a) 0)
    have hh := integral_mono hv (h.add hi.abs) fun ω => show max (X ω-a) 0 ≤
        max (-a) 0 + |X ω| from max_le
        (by linarith only [le_abs_self (X ω), le_max_left (-a) 0])
        (add_nonneg (le_max_right _ _) (abs_nonneg _))
    simp only [Pi.add_apply] at hh
    rw [integral_add h hi.abs,integral_const,probReal_univ,one_smul] at hh
    exact hh.trans (add_le_add_right hu _)

lemma window_budget {d : ℝ} (hL : 0 ≤ L)
    (hx : ∀ j : ℕ, 1 ≤ j → Integrable (diff N t j) P ∧
      (∫ ω, diff N t j ω ∂P) = 0 ∧ (∫ ω, |diff N t j ω| ∂P) ≤ 2*L)
    (n : ℕ)
    (hstep : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      d ≤ ∑ i ∈ priceMesh (3+4*L), gain P N t j i) :
    d * (n : ℝ) ≤ 280 * (1+L) * L := by
  let U := fun j => ∑ i ∈ priceMesh (3+4*L), hinge P N t j i
  have htel (m : ℕ) (hm : m ≤ n) : d * (m : ℝ) ≤ U (m+1) - U 1 := by
    induction m with
    | zero => simp
    | succ j ih =>
      have h := hstep (j+1) (by omega) hm
      simp only [gain,Finset.sum_sub_distrib] at h
      change d ≤ U (j+1+1) - U (j+1) at h
      rw [Nat.cast_succ]
      linarith only [h,ih (by omega)]
  refine (htel n le_rfl).trans ?_
  unfold U
  rw [← Finset.sum_sub_distrib]
  refine le_trans (b := ∑ _i ∈ priceMesh (3+4*L), 2*L) (Finset.sum_le_sum ?_) ?_
  · intro i _
    obtain ⟨h₁,e₁,u₁⟩ := hx 1 le_rfl
    obtain ⟨h₂,e₂,u₂⟩ := hx (n+1) (by omega)
    unfold hinge
    linarith only [(envelope h₁ e₁ u₁ ((i:ℝ)/4)).1, (envelope h₂ e₂ u₂ ((i:ℝ)/4)).2]
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (mesh_size (show 0 ≤ 3+4*L by positivity)) (by positivity : 0 ≤ 2*L)).trans_eq
      (by ring)

end TetrominoDeposition.Sh.Upright.Ties
