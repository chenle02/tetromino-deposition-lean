/-
Le Chen. Short steering with a small allowance and small stationary current. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapSteerTerminal
public import TetrominoDeposition.Ages.GapSteerScale

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram.GapSetup

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma small_steer (G : X.GapSetup ν cap) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ : ℝ, ρ ∈ Ioc (0:ℝ) 1 ∧ ρ ≤ ε ∧ ∀ᶠ t : ℝ in atTop, ∃ τ ∈ Icc 0 t,
      (∀ x y : ℤ, |(x:ℝ)-y| ≤ ρ*X.width 0 (1/8) cap t →
        3/4 ≤ X.law.real (X.success 0 τ 0 (ε*X.envelope 0 (1/8) t) x y)) ∧
      (∫ z, |X.current τ 0 z| ∂ν.prod X.law) ≤ ε*X.envelope 0 (1/8) t := by
  obtain ⟨A,hA,hsteer⟩ := G.shorter_steer
  obtain ⟨R,hR,hshrink⟩ := G.steer_shrink he
  let S := R*A
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le hR hA
  have hS' := zero_lt_one.trans_le hS
  let ρ := min 1 (min ε (1/(G.L*S)))
  have hρ : 0 < ρ := lt_min zero_lt_one (lt_min he (div_pos zero_lt_one (mul_pos G.hL hS')))
  refine ⟨ρ,⟨hρ,min_le_left _ _⟩,(min_le_right _ _).trans (min_le_left _ _),?_⟩
  filter_upwards [eventually_ge_atTop S] with t ht
  let r := t/S
  have hr : 1 ≤ r := (one_le_div hS').mpr ht
  have hrt : S*r = t := mul_div_cancel₀ t hS'.ne'
  obtain ⟨τ,hτ,hs⟩ := hsteer r hr
  have ha : R*(A*r) = t := (mul_assoc R A r).symm.trans hrt
  have hr' := le_mul_of_one_le_left (zero_le_one.trans hr) hA
  have hmul {s : ℝ} (h : s ≤ A*r) : R*s ≤ t :=
    (mul_le_mul_of_nonneg_left h (zero_le_one.trans hR)).trans_eq ha
  refine ⟨τ,⟨hτ.1,(le_mul_of_one_le_left hτ.1 hR).trans (hmul hτ.2)⟩,?_,?_⟩
  · intro x y hxy
    have hw := G.steer_width hr hS hrt hρ ((min_le_right _ _).trans (min_le_right _ _))
    have hb := hshrink r t hr (hmul hr') _ (le_max_left _ _)
    refine (hs x y (hxy.trans hw)).trans (measureReal_mono ?_)
    rintro ω ⟨q,hq,hq'⟩
    exact ⟨q,hq,(sub_le_sub_left hb _).trans hq'⟩
  · obtain ⟨hshort,hlong⟩ := G.stat.2 ν G.limit
    rcases lt_or_ge τ 1 with h|h
    · have hu := G.B_one (t := 1) le_rfl
      exact ((hshort τ ⟨hτ.1,h⟩).trans (le_mul_of_one_le_right G.hD.le hu)).trans
        (hshrink 1 t le_rfl (hmul (hr.trans hr')) _ (le_max_right _ _))
    exact (hlong τ h).2.1.trans (hshrink τ t h (hmul hτ.2) _ (le_max_right _ _))

end TetrominoDeposition.Ages.Diagram.GapSetup
