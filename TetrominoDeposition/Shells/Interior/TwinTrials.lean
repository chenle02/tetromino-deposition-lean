/-
Le Chen. Transfer the fixed-panel separation estimate to the whole random list. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab)
open Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

abbrev twinReadout (ω : Ω × Ω) := (D.read ω.1,D.read ω.2)

lemma twin_map : MeasurePreserving (twinReadout D) (D.law.prod D.law) (D.μ.prod D.μ) :=
  (show MeasurePreserving D.read D.law D.μ from ⟨D.meas,rfl⟩).prod
    (show MeasurePreserving D.read D.law D.μ from ⟨D.meas,rfl⟩)

lemma twin_support : ∀ᵐ ω ∂D.law.prod D.law,
    RegularAxis (D.read ω.1) ∧ RegularAxis (D.read ω.2) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae D.support,
    Measure.quasiMeasurePreserving_snd.ae D.support] with ω h₁ h₂ using ⟨h₁.1,h₂.1⟩

lemma twin_trial {U p : ℝ} (hU : 0 < U) (hp : 0 < p) (hs : Separation D.μ D.S) :
    ∃ h b : ℝ, 0 < h ∧ 0 < b ∧ ∀ᶠ t : ℝ in atTop, ∀ a,
      ∃ E, TwinTrials D a t p E ∧
        ∀ j i, ReadsPair (TwinNear a t (D.W t) U (b*D.B t) (h*D.W t) j i) (E j i) := by
  obtain ⟨h,b,h₁,h₂,h₃⟩ := hs (twinRadius U) (by unfold twinRadius; linarith) p hp
  refine ⟨h,b,h₁,h₂,?_⟩
  filter_upwards [h₃] with t ht
  intro a
  choose F hm hf using ht
  let E (j : ℕ) (i : ℤ) := F (a+j*t) (binCenter (D.W t) i)
  have he (j i) : ReadsPair (TwinNear a t (D.W t) U (b*D.B t) (h*D.W t) j i) (E j i) :=
    hm _ _
  refine ⟨E,fun j i => ⟨(he _ _).1,?_,hf _ _⟩,he⟩
  intro Y hy
  have hx := he j i
  refine ⟨⟨hx.1.preimage measurable_prodMk_right,?_⟩,⟨hx.1.preimage measurable_prodMk_left,?_⟩⟩
  · intro V W hv hw hl
    change ((V,Y) ∈ E j i) = ((W,Y) ∈ E j i)
    apply propext
    rw [hx.2 _ hv hy,hx.2 _ hw hy]
    simp only [TwinNear,mid_eq (a := a+j*t) (t := t) (binCenter (D.W t) i)
      (twinRadius U * D.W t) (b*D.B t) hl]
  · intro V W hv hw hl
    change ((Y,V) ∈ E j i) = ((Y,W) ∈ E j i)
    apply propext
    rw [hx.2 _ hy hv,hx.2 _ hy hw]
    simp only [TwinNear,mid_eq (a := a+j*t) (t := t) (binCenter (D.W t) i)
      (twinRadius U * D.W t) (b*D.B t) hl]

end TetrominoDeposition.Shells.Interior
