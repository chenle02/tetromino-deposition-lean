/- Le Chen. J3-C. Weight successful pairs using an almost everywhere measurable mass. -/
module

public import TetrominoDeposition.Sh.Swap.MassPartsTarget
public import TetrominoDeposition.Ordered.Weigh
public import TetrominoDeposition.Ordered.Marginals

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Supply

open Ordered

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  {P : Measure Ω} {κ : Measure A} {C q : ℝ} {w : Weights Ω}
  {L : Set Ω} {f : Ω × A → Ω} {V : Ω → Ω → Prop}

/-- Use a measurable representative on both sides. Absolute continuity
of the output ensures agreement there even after the change. -/
lemma pair_measure [IsProbabilityMeasure κ] (hl : MeasurableSet L)
    (hq : 0 < q) (hw : Integrable (mass w) P)
    (hf : Measurable f) (hd : (P.prod κ).map f ≤ ENNReal.ofReal C • P)
    (hv : MeasurableSet {z : Ω × Ω | V z.1 z.2})
    (hs : ∀ x ∈ L, ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal q ≤ κ H ∧
      ∀ a ∈ H, mass w (f (x,a)) = mass w x ∧ V x (f (x,a))) :
    ∃ π : Measure (Ω × Ω), IsFiniteMeasure π ∧
      (weighted P w).restrict L ≤ π.map Prod.fst ∧
      π.map Prod.snd ≤ ENNReal.ofReal (C/q) • weighted P w ∧
      ∀ᵐ z ∂π, V z.1 z.2 := by
  let m := hw.aestronglyMeasurable.mk (mass w)
  have hm : Measurable m := hw.aestronglyMeasurable.measurable_mk
  have he : mass w =ᵐ[P] m := hw.aestronglyMeasurable.ae_eq_mk
  let S := {z : Ω × A | m z.1 = m (f z) ∧ V z.1 (f z)}
  have hmS : MeasurableSet S :=
    (measurableSet_eq_fun (hm.comp measurable_fst) (hm.comp hf)).inter
      (hv.preimage (measurable_fst.prodMk hf))
  let D := L ∩ {x | ENNReal.ofReal q ≤ chance κ S x}
  have hD : MeasurableSet D :=
    hl.inter (measurableSet_le measurable_const (measurable_chance (ρ := κ) hmS))
  have he' : ∀ᵐ z ∂P.prod κ, mass w (f z) = m (f z) :=
    ae_of_ae_map hf.aemeasurable (ae_mono hd (Measure.ae_smul_measure he _))
  have hDL : D =ᵐ[P] L := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [he,Measure.ae_ae_of_ae_prod he'] with x hx hy
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    obtain ⟨H,_,hlow,hH⟩ := hs x h
    refine hlow.trans (measure_mono_ae ?_)
    filter_upwards [hy] with a ha ha'
    exact ⟨hx.symm.trans ((hH a ha').1.symm.trans ha),(hH a ha').2⟩
  obtain ⟨μ,h₁,h₂,h₃⟩ := success_marginals (q := q)
    (V := fun x y => m x = m y ∧ V x y) hf hmS hD
    (fun _ h => h.2) hd
    (ae_of_all _ fun _ _ h => h)
    ((measurableSet_eq_fun (hm.comp measurable_fst) (hm.comp measurable_snd)).inter hv)
  rw [Measure.restrict_congr_set hDL] at h₁
  -- Encode m as a product with the second factor one for Ordered.weigh_pairs.
  let v : Weights Ω := fun x k => if k then (1,0) else (m x,0)
  have ev : mass v = m := by funext x; simp [mass,v]
  have ew : weighted P v = weighted P w := by
    apply withDensity_congr_ae
    filter_upwards [he] with x hx
    simp only [ev,hx]
  have : IsFiniteMeasure (weighted P v) := by
    rw [ew]
    exact isFiniteMeasure_withDensity_ofReal hw.2
  obtain ⟨π,hπ,ha,h₄,h₅⟩ := weigh_pairs (w := v) hl hq (by rw [ev]; exact hm) h₁ h₂
    (h₃.mono fun _ h => by rw [ev]; exact h.1)
  rw [ew] at h₄ h₅
  exact ⟨π,hπ,h₄,h₅,ha.ae_le (h₃.mono fun _ h => h.2)⟩

end Supply

end TetrominoDeposition.Sh.Swap
