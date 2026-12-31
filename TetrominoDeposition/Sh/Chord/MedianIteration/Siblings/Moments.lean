/-
Le Chen. P:sh-chord A4c. Conditional moments of an entire child vector. Book, Chapters 14 and
20. Adapted from Cell/StripSiblingsLaw, StripSiblingsMoments and StripMarkedMoments.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Readback
public import TetrominoDeposition.Sh.Chord.MedianIteration.Single.Average
public import TetrominoDeposition.Cell.ShiftedEnergy

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (SlideList endsBy stripDiff stripAverage ramp_pull stripAverage_meas
  stripAverage_bound stripDiff_meas stripDiff_bound shifted_energy finite_fourth)

namespace Marked.Siblings

def bounds {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (D : ℤ → Ω → ℝ)
    (B : ℝ) (L : ℕ) : Prop :=
  (∀ i, Measurable (D i) ∧ (∀ᵐ g ∂P, |D i g| ≤ 4*B) ∧
    (∫ g, D i g ^ 2 ∂P) ≤ 4*B^2 / (2*(L:ℝ)+1)) ∧
  ∀ J : Finset ℤ, (∫ g, (∑ i ∈ J, D i g ^ 2)^2 ∂P) ≤ 96*B^4

lemma pull {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {D : ℤ → Ω → ℝ} {B : ℝ} {L : ℕ}
    (h : bounds P D B L) {r : Ξ → Ω} (hr : MeasurePreserving r Q P) :
    bounds Q (fun i => D i ∘ r) B L := by
  constructor
  · intro i
    obtain ⟨hm,hb,hi⟩ := h.1 i
    exact ⟨hm.comp hr.measurable,hr.quasiMeasurePreserving.ae hb,
      (ramp_pull hr (hm.pow_const (2:ℕ)).aemeasurable).integral_eq.trans_le hi⟩
  · intro J
    have hm : Measurable (fun x => (∑ i ∈ J, D i x ^ 2)^2) :=
      (Finset.measurable_fun_sum _ fun i _ =>
        (h.1 i).1.pow_const (2:ℕ)).pow_const (2:ℕ)
    exact (ramp_pull hr hm.aemeasurable).integral_eq.trans_le (h.2 J)

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]

variable {v : SlideList} {l : Time} {B : ℝ} {W : ℕ} {Z : Catalogue → ℝ}

/-- On the full marked catalogue the moment estimates use only independence
of the anchor rows and invariance under translations by whole strips. -/
lemma catalogue (hc : Inputs μ ρ frames flags)
    {U : Catalogue → ℝ} (hu : Measurable U) (hb : ∀ᵐ x ∂ρ.map tape, |U x| ≤ 2*B)
    (W L : ℕ) :
    bounds (ρ.map tape) (stripDiff (ρ.map tape) W (stripAverage W L U)) B L := by
  have hμ : IsProbabilityMeasure (ρ.map tape) :=
    (Measure.isProbabilityMeasure_map_iff tape_meas.aemeasurable).mpr inferInstance
  have hi := film_rows_indep hc
  have hs := strips_invariant hc W
  have hm := stripAverage_meas W L hu
  have hv := stripAverage_bound hs L hb
  exact ⟨fun i => ⟨stripDiff_meas _ _ hm i,stripDiff_bound hi W hv i,
    shifted_energy hi hs hu hb L i⟩,finite_fourth hi hm hv W⟩

lemma moments (hc : Inputs μ ρ frames flags) (a : Time) (hv : endsBy v l)
    (hW : 0 < W) (hB : 0 ≤ B) (hm : Measurable Z)
    (hb : ∀ᵐ f ∂ρ, |Z (tape f)| ≤ 2*B) (L : ℕ) :
    let D := filmDiff ρ a l v W L Z
    (∀ i, Measurable (D i)) ∧
    ∀ᵐ f ∂ρ, bounds ρ (fun i g => D i (refreshChild a l v f g)) B L := by
  intro D
  have hh := stripReadback a l v hv μ ρ hc W L B Z hW hB hm hb
  refine ⟨fun i => (hh.2.2 i).1,?_⟩
  filter_upwards [hh.2.1] with f hf
  let U := Z ∘ readChild a l v f
  have hu : Measurable U := hm.comp (readChild_meas a l v f)
  have ht : MeasurePreserving tape ρ (ρ.map tape) := ⟨tape_meas,rfl⟩
  have he : (fun i g => D i (refreshChild a l v f g)) =
      fun i => stripDiff (ρ.map tape) W (stripAverage W L U) i ∘ tape :=
    funext fun i => funext fun g => (hh.2.2 i).2.1 f g
  rw [he]
  exact pull (catalogue hc hu hf.1 W L) ht

lemma difference_int (hc : Inputs μ ρ frames flags)
    (a : Time) (hv : endsBy v l) (hW : 0 < W) (hB : 0 ≤ B) (hm : Measurable Z)
    (hb : ∀ᵐ f ∂ρ, |Z (tape f)| ≤ 2*B) (L : ℕ) (i : ℤ) :
    Integrable (filmDiff ρ a l v W L Z i) ρ := by
  obtain ⟨hd,hs⟩ := moments hc a hv hW hB hm hb L
  have hu := Single.from_sections (B := B) (refreshChild_mp hc a l v) (hd i)
    (hs.mono fun _ hf => (hf.1 i).2.1)
  exact (integrable_const (4*B)).mono' (hd i).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hu)

end Marked.Siblings

end TetrominoDeposition.Sh.Link
