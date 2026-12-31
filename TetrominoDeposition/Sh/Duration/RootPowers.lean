/-
Le Chen. The two separate equivalences with quadratic growth of the anchor speed.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Duration.RootIdentity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set

namespace TetrominoDeposition.Sh.Duration

def ScaleUpper (b : ℝ → ℝ) : Prop :=
  ∃ C T : ℝ, 0 < C ∧ 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → b t ^ 2 ≤ C * t ^ (2 / 3 : ℝ)

def ScaleLower (b : ℝ → ℝ) : Prop :=
  ∃ c T : ℝ, 0 < c ∧ 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → c * t ^ (2 / 3 : ℝ) ≤ b t ^ 2

variable {g b : ℝ → ℝ}

private lemma hit_abs (hr : Root g b) (hc : ContinuousOn b (Ioi 0))
    (ht : Tendsto b atTop atTop) (he : ∀ x : ℝ, g (-x) = g x)
    {T x : ℝ} (hT : 0 < T) (hx : x ≠ 0) (hxT : |x| ≤ 1 / b T) :
    ∃ t : ℝ, T ≤ t ∧ g (1 / b t) = g x ∧ (1 / b t) ^ 2 = x ^ 2 := by
  obtain ⟨t,htT,hbt⟩ := hr.hit hc ht hT (abs_pos.mpr hx) hxT
  refine ⟨t,htT,?_,by rw [hbt,sq_abs]⟩
  rw [hbt]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, he]

private lemma undo_power {C : ℝ} (hC : 0 < C) :
    (C ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = C := by
  rw [← Real.rpow_mul hC.le, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one]

lemma scaleUpper_iff_quadraticUpper (hr : Root g b) (hc : ContinuousOn b (Ioi 0))
    (ht : Tendsto b atTop atTop) (he : ∀ x : ℝ, g (-x) = g x) :
    ScaleUpper b ↔ QuadraticUpper g := by
  constructor
  · rintro ⟨C,T,hC,hT,h⟩
    have hT₀ := zero_lt_one.trans_le hT
    have hA := Real.rpow_pos_of_pos hC (3 / 2 : ℝ)
    refine ⟨_,1 / b T,hA,one_div_pos.mpr (hr T hT₀).1,?_⟩
    intro x hx
    by_cases hx₀ : x = 0
    · subst x; simp
    obtain ⟨t,htT,hg,hx₂⟩ := hit_abs hr hc ht he hT₀ hx₀ hx
    rw [← hg, ← hx₂]
    apply (hr.comparisons (hT₀.trans_le htT) hA).1.mp
    rw [undo_power hC]
    exact h t htT
  · rintro ⟨C,δ,hC,hd,h⟩
    obtain ⟨T,hT,hsmall⟩ := hr.small ht hd
    refine ⟨C ^ (2 / 3 : ℝ),T,Real.rpow_pos_of_pos hC _,hT,?_⟩
    intro t htT
    exact (hr.comparisons (zero_lt_one.trans_le (hT.trans htT)) hC).1.mpr (h _ (hsmall t htT))

lemma scaleLower_iff_quadraticLower (hr : Root g b) (hc : ContinuousOn b (Ioi 0))
    (ht : Tendsto b atTop atTop) (he : ∀ x : ℝ, g (-x) = g x) :
    ScaleLower b ↔ QuadraticLower g := by
  constructor
  · rintro ⟨c,T,hc',hT,h⟩
    have hT₀ := zero_lt_one.trans_le hT
    have hA := Real.rpow_pos_of_pos hc' (3 / 2 : ℝ)
    refine ⟨_,1 / b T,hA,one_div_pos.mpr (hr T hT₀).1,?_⟩
    intro x hx
    by_cases hx₀ : x = 0
    · subst x; simp
    obtain ⟨t,htT,hg,hx₂⟩ := hit_abs hr hc ht he hT₀ hx₀ hx
    rw [← hg, ← hx₂]
    apply (hr.comparisons (hT₀.trans_le htT) hA).2.mp
    rw [undo_power hc']
    exact h t htT
  · rintro ⟨c,δ,hc',hd,h⟩
    obtain ⟨T,hT,hsmall⟩ := hr.small ht hd
    refine ⟨c ^ (2 / 3 : ℝ),T,Real.rpow_pos_of_pos hc' _,hT,?_⟩
    intro t htT
    exact (hr.comparisons (zero_lt_one.trans_le (hT.trans htT)) hc').2.mpr (h _ (hsmall t htT))

end TetrominoDeposition.Sh.Duration
