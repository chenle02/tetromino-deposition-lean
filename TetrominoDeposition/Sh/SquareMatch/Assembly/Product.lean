/- Le Chen. The product estimate under the unnormalized law of the bulk. -/
module

public import TetrominoDeposition.Sh.SquareMatch.Assembly.Retained

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Build

open Shells Exchange Graphical
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Anchor Swap.Restore

variable {t : Swap.Trial} {F : Design} {C K c : ℝ}

def groupCuts : Pairs ≃ᵐ (Cut × Clock) × (Cut × Clock) where
  toFun := Ordered.rearrange
  invFun := fun x => ((x.1.1,x.2.1),x.1.2,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd)
  measurable_invFun := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd)

/-- The first coordinate is true. The definition of the mass multiplies
the two nonnegative weights in the other order. -/
lemma mass_product (hv : AnchorVacancyLaws.{u}) (hm : t.M.Law) (ht : 0 < t.T)
    (ha : t.Allowed) {U : Set ((Cut × Clock) × (Cut × Clock))} (hu : MeasurableSet U) :
    t.mass (groupCuts ⁻¹' U) = (single t true).prod (single t false) U := by
  have := hm.1
  have := Swap.Restore.finite t
  have := high_prob.{u} hm
  have hl : 0 < t.L := cap_pos _ _
  obtain ⟨ix,iy,_,_,hf⟩ := experiment hv hm ht hl ha (clocks.{u} hm) false
  obtain ⟨jx,jy,_,_,_⟩ := experiment hv hm ht hl ha (clocks.{u} hm) true
  have hp : MeasurePreserving groupCuts t.law
      ((t.volume.prod t.M.μ).prod (t.volume.prod t.M.μ)) := pair t.volume t.M.μ
  have m (k : Bool) (h : Integrable (amount t k) (t.volume.prod t.M.μ)) :
      AEMeasurable (fun x => ENNReal.ofReal (amount t k x)) (t.volume.prod t.M.μ) :=
    h.aemeasurable.ennreal_ofReal
  unfold single Swap.Trial.mass
  rw [prod_withDensity₀ (m true (jx.add jy)) (m false (ix.add iy)),withDensity_apply _ hu,
    ← hp.setLIntegral_comp_preimage_emb groupCuts.measurableEmbedding]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (hp.quasiMeasurePreserving.snd.ae hf)] with x hx
  change ENNReal.ofReal (amount t false (groupCuts x).2 * amount t true (groupCuts x).1) =
    ENNReal.ofReal (amount t true (groupCuts x).1) * ENNReal.ofReal (amount t false (groupCuts x).2)
  rw [ENNReal.ofReal_mul (show 0 ≤ amount t false (groupCuts x).2 from add_nonneg hx.1 hx.2),
    mul_comm]

lemma two_errors {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {E G : Set X} {p q : ℝ≥0∞} (hp : p ≠ ∞)
    (hm : μ univ ≤ p) (hn : ν univ ≤ p) (he : μ Eᶜ ≤ q) (hg : ν Gᶜ ≤ q) :
    μ.prod ν (E ×ˢ G)ᶜ ≤ p*q + p*q := by
  have : IsFiniteMeasure μ := ⟨hm.trans_lt (lt_top_iff_ne_top.mpr hp)⟩
  have : IsFiniteMeasure ν := ⟨hn.trans_lt (lt_top_iff_ne_top.mpr hp)⟩
  have h : (E ×ˢ G)ᶜ ⊆ univ ×ˢ Gᶜ ∪ Eᶜ ×ˢ univ := by
    intro x hx
    by_cases hE : x.1 ∈ E
    · exact Or.inl ⟨trivial,fun hG => hx ⟨hE,hG⟩⟩
    · exact Or.inr ⟨hE,trivial⟩
  refine (measure_mono h).trans ((measure_union_le _ _).trans ?_)
  rw [Measure.prod_prod,Measure.prod_prod,mul_comm (μ Eᶜ)]
  exact add_le_add (mul_le_mul' hm hg) (mul_le_mul' hn he)

def Both (t : Swap.Trial) (F : Design) (x : Pairs) :=
  ∀ k, Accepted t.B F (specimen t k) (Swap.counts (side k x.2)) (side k x.1)

theorem both (hv : AnchorVacancyLaws.{u}) (hm : t.M.Law) (ht : 0 < t.T) (ha : t.Allowed)
    (hn : 0 < (t.n : ℝ)) (hC : 0 < C) (hK : 0 < K)
    (ret : ∀ k, Retained t F k (K*(t.n : ℝ)^(c/2)) (C*(t.n : ℝ)^(-c))) :
    ∃ V : Set Pairs, MeasurableSet V ∧
      t.mass Vᶜ ≤ ENNReal.ofReal (2*K*C*(t.n : ℝ)^(-(c/2))) ∧ ∀ x ∈ V, Both t F x := by
  obtain ⟨hu,U,hU,hU',h₁⟩ := ret true
  obtain ⟨hv',V,hV,hV',h₂⟩ := ret false
  refine ⟨groupCuts ⁻¹' (U ×ˢ V),groupCuts.measurable (hU.prod hV),?_,?_⟩
  · rw [← preimage_compl,mass_product hv hm ht ha (hU.prod hV).compl]
    refine (two_errors ENNReal.ofReal_ne_top hu hv' hU' hV').trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show -(c/2) = c/2 + -c by ring,Real.rpow_add hn]
    exact le_of_eq (by ring)
  · intro x hx k
    cases k
    · exact h₂ (groupCuts x).2 hx.2
    · exact h₁ (groupCuts x).1 hx.1

end TetrominoDeposition.Sh.SquareMatch.Build
