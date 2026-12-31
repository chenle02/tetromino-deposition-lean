/-
Le Chen. T:sh-order, I14f. J3 of L:sh-i14. The first success exchanges the two weights at
every pair of bulk cuts. Integrate the cancellation over both cuts, at the full bulk volume.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightExchangeTarget
public import TetrominoDeposition.Sh.Swap.MassPartsTarget
public import TetrominoDeposition.Exchange.TimesBulk
public import TetrominoDeposition.Ordered.SelectionClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Matching.Supply

open Exchange (Clock Pairs Cut cuts bulk_meas)

/-! ### A radius which only carries its success set -/

section Plain

variable {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]

/-- Nothing moves. The shell is E and both window tests hold, so the
success set is E. It serves the count of failed attempts only. -/
def plain (w : Ω → ℝ) (E : Set Ω) : Ordered.Radius Ω F where
  swap := id
  fill := fun x _ => x
  flip := id
  shell := E
  windows := fun _ => univ
  value := fun x _ _ => (√(w x),0)

/-- The same weight for both copies, with total mass w. -/
def even (w : Ω → ℝ) : Ordered.Weights Ω := fun x _ => (√(w x),0)

omit [MeasurableSpace Ω] in
lemma even_mass {w : Ω → ℝ} {x : Ω} (h : 0 ≤ w x) : Ordered.mass (even w) x = w x := by
  simp only [Ordered.mass,even,add_zero]
  exact Real.mul_self_sqrt h

omit [MeasurableSpace Ω] in
lemma even_signed (w : Ω → ℝ) (x : Ω) : Ordered.signed (even w) x = 0 := by
  simp [Ordered.signed,even]

omit [MeasurableSpace Ω] in
lemma plain_good (ν : Measure F) (w : Ω → ℝ) (E : Set Ω) :
    Ordered.good ν (plain w E) = E := by
  ext x
  simp [Ordered.good,plain,Ordered.Radius.joint]

lemma plain_laws {P : Measure Ω} {ν : Measure F} [SFinite P] [IsProbabilityMeasure ν]
    (w : Ω → ℝ) {E : Set Ω} (hE : MeasurableSet E) :
    Ordered.FixedLaws P ν (even w) (plain w E) where
  swap_law := .id P
  swap_twice := fun _ => rfl
  fill_law := measurePreserving_fst
  overwrite := fun _ _ _ => rfl
  flip_law := .id ν
  commute := fun _ _ => rfl
  shell_meas := hE
  shell_swap := fun _ => Iff.rfl
  windows_meas := fun _ => .univ
  permute := fun _ _ => Iff.rfl
  original := ae_of_all _ fun _ _ => rfl
  assign := ae_of_all _ fun _ _ _ => rfl
  agree := ae_of_all _ fun _ _ _ => rfl

omit [MeasurableSpace Ω] [MeasurableSpace F] in
lemma plain_nested (w : Ω → ℝ) (E D : Set Ω) :
    Ordered.Nested (plain w E : Ordered.Radius Ω F) (plain w D) :=
  ⟨fun _ _ => rfl,fun _ => Iff.rfl⟩

omit [MeasurableSpace Ω] in
/-- A list stops exactly where one of its radii succeeds. -/
lemma stopped_iff (ν : Measure F) (rs : List (Ordered.Radius Ω F)) (x : Ω) :
    x ∈ Ordered.stopped ν rs ↔ ∃ r ∈ rs, x ∈ Ordered.good ν r := by
  induction rs with
  | nil => simp [Ordered.stopped,Ordered.first]
  | cons r rs ih =>
    simp only [Ordered.stopped,mem_ofPred_eq,Ordered.first,List.mem_cons,exists_eq_or_imp] at ih ⊢
    by_cases h : x ∈ Ordered.good ν r
    · simp [h]
    · simpa [h] using ih

end Plain

/-! ### Cancellation on the stopped event -/

/-- A measure-preserving involution which keeps E and changes the sign of
a function there. Integrability is not needed. -/
lemma cancel {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {f : Ω → Ω} {E : Set Ω}
    {s : Ω → ℝ} (hf : MeasurePreserving f Q Q) (h₂ : Involutive f) (hE : MeasurableSet E)
    (he : ∀ x, f x ∈ E ↔ x ∈ E) (hs : ∀ᵐ x ∂Q, x ∈ E → s (f x) = -s x) :
    ∫ x in E, s x ∂Q = 0 := by
  let e : Ω ≃ᵐ Ω := ⟨h₂.toPerm,hf.measurable,hf.measurable⟩
  have h := hf.setIntegral_preimage_emb e.measurableEmbedding s E
  have hp : f ⁻¹' E = E := Set.ext he
  rw [hp,setIntegral_congr_ae hE hs,integral_neg] at h
  linarith

variable {t : Swap.Trial}

/-- On the fixed cuts, the two orders of the product have equal integrals
over the stopped event. -/
lemma cancel_fixed (h : First t) {o : Cut × Cut} (ho : o ∈ t.region ×ˢ t.region)
    {js : List ℕ} (hj : t.spaced js) :
    let E := Ordered.stopped t.M.fresh (js.map (patch t))
    MeasurableSet E ∧ ∫ x in E, Ordered.signed (weights t) x ∂t.M.fixed o = 0 := by
  obtain ⟨-,hE,hs,h₂,hp,hw⟩ := h o ho js hj
  refine ⟨hE,cancel hp h₂ hE (fun x => ?_) ?_⟩
  · simp only [Ordered.stopped,mem_ofPred_eq,hs]
  · filter_upwards [hw] with x hx he
    simp only [Ordered.signed,hx he,Bool.not_false,Bool.not_true]
    ring

/-- The signed integral over the full bulk is at most the mass where the
list has no success. -/
lemma failure_mass (hM : t.M.Law) (h : First t) (hv : IsFiniteMeasure t.volume)
    (hz : t.volume univ ≠ 0)
    (hw : ∀ᵐ x ∂t.law, ∀ k, 0 ≤ (weights t x k).1 ∧ 0 ≤ (weights t x k).2)
    (hm : Integrable (Ordered.mass (weights t)) t.law)
    (hi : Integrable (Ordered.signed (weights t)) t.law) {js : List ℕ} (hj : t.spaced js) :
    let E := Ordered.stopped t.M.fresh (js.map (patch t))
    MeasurableSet E ∧ |∫ x, Ordered.signed (weights t) x ∂t.law| ≤
      ∫ x in Eᶜ, Ordered.mass (weights t) x ∂t.law := by
  intro E
  have hμ := hM.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Swap.Space.fresh; infer_instance
  have hs : ∀ᵐ o ∂t.volume, o ∈ t.region := ae_restrict_mem (bulk_meas _ _ _)
  have hr : ∀ᵐ o ∂t.volume.prod t.volume, o ∈ t.region ×ˢ t.region :=
    (Measure.quasiMeasurePreserving_fst.ae hs).and (Measure.quasiMeasurePreserving_snd.ae hs)
  obtain ⟨o,ho⟩ : ∃ o, o ∈ t.region := by
    have : NeBot (ae t.volume) := ae_neBot.mpr fun h => hz (by rw [h]; rfl)
    exact hs.exists
  have hE : MeasurableSet E := (cancel_fixed h (o := (o,o)) ⟨ho,ho⟩ hj).1
  have h₀ : ∫ x in E, Ordered.signed (weights t) x ∂t.law = 0 := by
    rw [← integral_indicator hE]
    change ∫ x, _ ∂(t.volume.prod t.volume).prod t.M.fresh = 0
    have hint : Integrable (E.indicator (Ordered.signed (weights t)))
        ((t.volume.prod t.volume).prod t.M.fresh) := hi.indicator hE
    rw [integral_prod _ hint]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hr] with q hq
    have hh := (cancel_fixed h hq hj).2
    rw [← integral_indicator hE,Swap.Space.fixed,Measure.dirac_prod,
      (measurableEmbedding_prodMk_left q).integral_map] at hh
    exact hh
  refine ⟨hE,?_⟩
  rw [← integral_add_compl hE hi,h₀,zero_add]
  refine abs_integral_le_integral_abs.trans (setIntegral_mono_ae hi.abs.integrableOn
    hm.integrableOn (hw.mono fun x hx => ?_))
  have a := hx false
  have b := hx true
  simp only [Ordered.signed,Ordered.mass]
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg a.1 b.1,mul_nonneg a.1 b.2,mul_nonneg a.2 b.1,
    mul_nonneg a.2 b.2]

end TetrominoDeposition.Sh.Upright.Matching.Supply
