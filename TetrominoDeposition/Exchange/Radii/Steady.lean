/-
Le Chen. The signature read from the exterior alone: the value that almost every filling
gives, and none if there is no such value. It depends on a point only through its fillings, at
every point; almost everywhere it is the signature of the point itself. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Tests

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter

namespace TetrominoDeposition.Exchange.Radii

variable {Ω F Y : Type*} [MeasurableSpace F] {ν : Measure F}

open scoped Classical in
/-- The value of f at almost every point, if there is one. -/
def steady (ν : Measure F) (f : F → Option Y) : Option Y :=
  if h : ∃ s, ∀ᵐ v ∂ν, f v = some s then some h.choose else none

lemma steady_some [NeZero ν] {f : F → Option Y} {s : Y} :
    steady ν f = some s ↔ ∀ᵐ v ∂ν, f v = some s := by
  unfold steady
  split_ifs with h
  · have h1 := h.choose_spec
    refine ⟨fun e => ?_, fun h2 => ?_⟩
    · rw [Option.some.injEq] at e
      rwa [e] at h1
    · obtain ⟨v, a, b⟩ := (h1.and h2).exists
      rw [← a, b]
  · exact ⟨fun e => by simp at e, fun h2 => absurd ⟨s, h2⟩ h⟩

/-- A value constant almost everywhere is the steady value, present or not. -/
lemma steady_const [NeZero ν] {f : F → Option Y} {y : Option Y} (h : ∀ᵐ v ∂ν, f v = y) :
    steady ν f = y := by
  cases y with
  | some s => exact steady_some.2 h
  | none =>
    refine Option.eq_none_iff_forall_ne_some.2 fun s hs => ?_
    obtain ⟨v, a, b⟩ := (h.and (steady_some.1 hs)).exists
    rw [a] at b
    exact absurd b (by simp)

/-- Completeness and equality of two steady signatures, as an event for two fillings. -/
lemma steady_iff [IsProbabilityMeasure ν] {f g : F → Option Signature} :
    (Whole (steady ν f) ∧ steady ν f = steady ν g) ↔
      ∀ᵐ p ∂ν.prod ν, (Whole (f p.1) ∧ f p.1 = f p.2) ∧ Whole (f p.1) ∧ f p.1 = g p.2 := by
  constructor
  · rintro ⟨⟨s, hs, hc⟩, e⟩
    rw [hs] at e
    have h1 := steady_some.1 hs
    have h2 := steady_some.1 e.symm
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_snd.ae h1, Measure.quasiMeasurePreserving_snd.ae h2]
      with p a b c
    exact ⟨⟨⟨s, a, hc⟩, a.trans b.symm⟩, ⟨s, a, hc⟩, a.trans c.symm⟩
  · intro h
    obtain ⟨v, hv⟩ := (Measure.ae_ae_of_ae_prod h).exists
    obtain ⟨w, hw⟩ := hv.exists
    obtain ⟨s, hs, hc⟩ := hw.1.1
    have h1 : steady ν f = some s := steady_some.2 (hv.mono fun w h => by rw [← h.1.2, hs])
    have h2 : steady ν g = some s := steady_some.2 (hv.mono fun w h => by rw [← h.2.2, hs])
    exact ⟨⟨s, h1, hc⟩, h1.trans h2.symm⟩

/-- The test of two steady signatures is measurable, at all points. -/
theorem steady_test [MeasurableSpace Ω] [IsProbabilityMeasure ν] {f g : Ω → F → Option Signature}
    (h1 : MeasurableSet {q : Ω × F × F | Whole (f q.1 q.2.1) ∧ f q.1 q.2.1 = f q.1 q.2.2})
    (h2 : MeasurableSet {q : Ω × F × F | Whole (f q.1 q.2.1) ∧ f q.1 q.2.1 = g q.1 q.2.2}) :
    MeasurableSet {x | Whole (steady ν (f x)) ∧ steady ν (f x) = steady ν (g x)} := by
  simp only [steady_iff]
  exact measurable_measure_prodMk_left (ν := ν.prod ν) (h1.inter h2).compl
    (measurableSet_singleton 0)

/-- Where the fillings keep the signature, the steady one is the signature of the point. -/
theorem steady_ae [MeasurableSpace Ω] {P : Measure Ω} [NeZero ν] {fill : Ω → F → Ω}
    {sg : Ω → Option Y} (h : ∀ᵐ x ∂P, ∀ᵐ v ∂ν, sg (fill x v) = sg x) :
    ∀ᵐ x ∂P, steady ν (fun v => sg (fill x v)) = sg x :=
  h.mono fun _ hx => steady_const hx

end TetrominoDeposition.Exchange.Radii
