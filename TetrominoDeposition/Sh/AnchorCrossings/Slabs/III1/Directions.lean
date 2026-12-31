/-
Le Chen. III.1, Chapter 20. Q10 fixes the path before choosing a clock realization. Both
atoms of the auxiliary coin have positive mass, so path validity transfers pointwise in the
coin off a single null set in the clocks.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Rule
import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Sh.Crossing.Slab
open Graphical Shells

universe u

namespace III1

/-- The speed and inverse identify the same choices at every positive
duration above the threshold. The law of the stationary profile is unused. -/
lemma choices (hv : AnchorInverseScale.{u}) {g : ℝ → ℝ} {S : Variables.Scales}
    (hg : Cuts.Speed.{u} g) (hS : S.Physical g) :
    ∃ c C t₁ : ℝ, ∃ f : AnchorPathRule, 0 < c ∧ 0 < C ∧
      AnchorChosenPaths.{u} f (g 0) S.B C c t₁ := by
  obtain ⟨g',b,hb,C,c,t₁,hC,hc,ht₁,f,hf,_,_,_,_,h⟩ := hv
  obtain ⟨Ω,_,P,_,N,_,hn⟩ := Cell.bits_exist.{u} 1
  have he : g' = g := (h Ω P N hn.1).1.symm.trans (funext (hg Ω P N hn.1))
  subst g'
  refine ⟨c,C,t₁,f,hc,hC,fun t ht => ⟨(hf t ht).1,?_⟩⟩
  have ht' := ht₁.trans_le ht
  have e : S.B t = b t := (hb.1 t ht').2.2 _ (hS.pos _ ht') (hS.inverse _ ht')
  rw [e]
  exact (hf t ht).2

lemma directions {f : AnchorPathRule} {v C c t₁ : ℝ} {B : ℝ → ℝ}
    (hc : 0 < c) (hC : 0 < C) (hf : AnchorChosenPaths.{u} f v B C c t₁) :
    Directions.{u} v B := by
  refine ⟨c,C,t₁,hc,hC,fun t ht => ?_⟩
  obtain ⟨hm,h⟩ := hf t ht
  refine ⟨readStep f t,readStep_meas hm,readStep_cut f t,?_⟩
  intro Ω _ P _ N M U hn hu hi Z Q
  obtain ⟨hroute,hz,hp,hn',he⟩ := h Ω P N hn.1 0 0
  constructor
  · filter_upwards [Measure.ae_ae_of_ae_prod hroute, (Cell.endpoints hn).2 rfl] with ω hω hM d
    let w := f t d (anchorSlab (N ω) 0 t 0,bit (U ω))
    have hw := ae_iff_of_countable.mp hω (bit (U ω)) (Cell.fair_atom _) d
    have hm₀ : moves 1 (N ω) full 0 0 (Ioc 0 t) w w.sum (reward 1 w) := by
      simpa only [zero_add] using hw
    change (((w.length : ℤ) : ℝ) ∈ valuesAt 1 (N ω) (M ω) 0 t w.sum 0)
    rw [show M ω = full from funext hM]
    exact ⟨w,hm₀.1,by simp [reward]⟩
  · intro d
    let word := fun p : Ω × Bool => f t d (anchorSlab (N p.1) 0 t 0,p.2)
    let z := fun p => ((word p).sum : ℝ)
    let e := fun p => Real.exp (c * (|z p| / B t ^ 2 +
        max ((t:ℝ) * v - reward 1 (word p)) 0 / B t))
    have law := (joint_law hn hu hi).comp (pack_meas hm d)
    have zl : IdentDistrib (fun ω => (Z d ω : ℝ)) z P (P.prod coin) :=
      law.comp (measurable_of_countable (fun p : ℤ × ℤ => (p.1 : ℝ)))
    have el : IdentDistrib (fun ω => Real.exp (c * (|(Z d ω : ℝ)| / B t ^ 2 +
        max 0 ((t:ℝ) * v - Q d ω) / B t))) e P (P.prod coin) := by
      let G := fun p : ℤ × ℤ => Real.exp (c * (|(p.1:ℝ)| / B t ^ 2 +
        max 0 ((t:ℝ) * v - p.2) / B t))
      have ee : e = G ∘ pack f t d ∘ Prod.map N (id : Bool → Bool) := by
        funext p
        simp [e,z,word,G,pack,reward,max_comm]
      rw [ee]
      exact law.comp (measurable_of_countable G)
    refine ⟨zl.integrable_iff.mpr (hz d),?_,el.integrable_iff.mpr (he d).1,
      el.integral_eq.trans_le (he d).2⟩
    rw [zl.integral_eq]
    cases d
    · simp only [Bool.false_eq_true,↓reduceIte,neg_one_mul]
      exact le_neg.mpr hn'
    · simp only [↓reduceIte,one_mul]
      exact hp

end III1

theorem directionSupply : AnchorInverseScale.{u} → DirectionSupply.{u} := by
  intro hv g S hg hS
  obtain ⟨_,_,_,_,hc,hC,hf⟩ := III1.choices hv hg hS
  exact III1.directions hc hC hf

end TetrominoDeposition.Sh.Crossing.Slab
