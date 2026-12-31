/-
Le Chen. One measurable reader for a flat or a pinned incoming profile. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.StationaryFreshLocal
public import TetrominoDeposition.Ages.PieceOutput

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {t : ℝ}

/-- A failed passage test contributes only the value of an idle stay.
The supremum is therefore a countable supremum of real measurable functions. -/
lemma fresh_value_reader (hk : X.KernelInput) (ht : 0 ≤ t) :
    ∃ f : ℤ → Profile ℝ × ClockField → ℝ, (∀ y, Measurable (f y)) ∧
      ∀ a : ℝ, 0 ≤ a → ∀ᵐ ω ∂X.law, ∀ (P : Profile ℝ) (y : ℤ) (v : ℝ),
        ((∀ i q, X.HasScore a t 0 i y ω q → P i + q ≤ v) ∧
          ∃ i q, X.HasScore a t 0 i y ω q ∧ v = P i + q) →
        f y (P,X.piece a t ω) = v := by
  classical
  obtain ⟨R,hm,hr⟩ := hk.2.2.1 t ht
  let g (y : ℤ) (p : ℤ × ℤ) (z : Profile ℝ × ClockField) :=
    if R z.2 p.1 y p.2 then z.1 p.1 + (X.d*p.2 - X.drift*t) else z.1 y - X.drift*t
  have hg (y : ℤ) (p : ℤ × ℤ) : Measurable (g y p) :=
    Measurable.ite (measurable_snd (hm p.1 y p.2))
      (((measurable_pi_apply p.1).comp measurable_fst).add measurable_const)
      (((measurable_pi_apply y).comp measurable_fst).sub measurable_const)
  refine ⟨fun y z => ⨆ p, g y p z,fun y => Measurable.iSup (hg y),?_⟩
  intro a ha
  filter_upwards [hk.1,hr a ha 0] with ω hω hR
  intro P y v hv
  have he (i k : ℤ) : R (X.piece a t ω) i y k ↔ X.slabWeight a t i y ω = ↑k := by
    simpa only [add_zero,Prod.mk.eta] using! hR i y k
  have hstay : P y - X.drift*t ≤ v := by
    have hs : (0 : WithBot ℤ) ≤ X.slabWeight a t y y ω := passage_stay hω.1 (X.slab a t).property
    obtain ⟨k,hk'⟩ := WithBot.ne_bot_iff_exists.mp
      (ne_bot_of_gt ((WithBot.bot_lt_coe (0 : ℤ)).trans_le hs))
    rw [← hk',← WithBot.coe_zero,WithBot.coe_le_coe] at hs
    have hh := hv.1 y _ ⟨k,hk'.symm,rfl⟩
    rw [zero_mul,add_zero,← add_sub_assoc] at hh
    exact (sub_le_sub (le_add_of_nonneg_right
      (mul_nonneg X.d_pos.le (by exact_mod_cast hs : (0:ℝ) ≤ k))) le_rfl).trans hh
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨i,_,⟨k,hk',rfl⟩,hv'⟩ := hv.2
    refine ⟨(i,k),?_⟩
    simp only [g,ite_eq_left ((he i k).mpr hk'),hv',zero_mul,add_zero]
  rintro _ ⟨⟨i,k⟩,rfl⟩
  dsimp only [g]
  split
  · next h =>
    simpa only [zero_mul,add_zero] using hv.1 i _ ⟨k,(he i k).mp h,rfl⟩
  exact hstay

end TetrominoDeposition.Ages.Diagram
