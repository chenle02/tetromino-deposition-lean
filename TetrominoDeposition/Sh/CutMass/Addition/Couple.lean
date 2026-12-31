/-
Le Chen. A3, Chapter 20. Couple the actual output to one measurable draw from the clipped
sample.
-/
module

public import TetrominoDeposition.Sh.CutMass.Addition.Density
public import TetrominoDeposition.Sh.CutMass.Addition.Output

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition

open Graphical Shells
open Cell (AxisZ)
open Shells.Variables (Scales)

open Shells.Insertion
open Common (actual source)
open HistoryJoin (count count_meas)
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {K : ℝ} {read : Reader} {q : Request} {k : Request → Rule}
  {T : Time} {z : Point} {r W b ξ B m v h L : ℝ} {G H : Set AxisZ}

lemma windows (hn : Clocks P N) (hr : 0 < r) (hz : 0 ≤ z.1) (ht : z.1+r ≤ T) (W : ℝ) :
    ∀ᵐ w ∂P.prod P, Window T z r W (N w.2) (pair N w) := by
  have h₀ : ∀ᵐ w ∂P.prod P, RegularAxis (pair N w) :=
    (model hn).reg.mono fun _ h => h.1
  have hq : ∀ᵐ w ∂P.prod P, ∀ i, ¬ Launch (pair N w) (z.1-T+r) i :=
    (model hn).quiet _
  filter_upwards [h₀,hq,Measure.quasiMeasurePreserving_snd.ae (regular_ae hn)] with w hx hu hw
  exact window hr hz ht hw hx rfl hu

/-- The draw preserves exterior launches. Compare the entire updated
record, including the accumulated increments after the insertion band. -/
lemma couple (hn : Clocks P N) (hr : 0 < r) (hz : 0 ≤ z.1) (ht : z.1+r ≤ T)
    (hK : 1 ≤ K) (hm : K⁻¹ ≤ (mass (law P N) read q).toReal)
    (hf : FiniteChanges (P.prod P) (pair N) (law P N) read k (Common.single q))
    (he : Extraction read) (hs : q.band.span = b)
    (hj : (q.band.sites : Set ℤ) = siteWindow z.2 W)
    (hb : 0 < b) (ht' : b ≤ r/2) (hW : 4 ≤ W) :
    let out := fun w : Ω × Seeds Unit =>
      N w.1 + extra T z r read k q (clip T z r W (N w.1),w.2)
    ∀ᵐ w ∂(P.prod P).prod (uniforms Unit),
      let X := result N read k q (z.1-T) w
      let n := out (w.1.2,w.2)
      X.2 = (Anchor.axis n).2 ∧ RegularAxis X ∧
      good (N w.1.2) ∧ regular n ∧ Adds T z b W (N w.1.2) n := by
  intro out
  have ho : ∀ᵐ w ∂(P.prod P).prod (uniforms Unit),
      result N read k q (z.1-T) w ∈ fullOnly := by
    have h₁ : (law P N).real fullOnlyᶜ = 0 := by
      change (model hn).μ.real fullOnlyᶜ = 0
      rw [← (model hn).pres.measureReal_preimage fullOnly_meas.compl.nullMeasurableSet]
      have h₂ : (model hn).f ⁻¹' fullOnlyᶜ = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun w hc => hc (fullOnly_of (n := N w.2) rfl)
      rw [h₂,measureReal_empty]
    have h₂ := density hn hK hm hf (z.1-T) _ fullOnly_meas.compl
    rw [h₁,mul_zero] at h₂
    apply ae_iff.mpr
    rw [← measureReal_eq_zero_iff]
    exact le_antisymm h₂ measureReal_nonneg
  have hc := (hf.2 (source (z.1-T)) Finset.univ
    (fun i _ j _ h => (h (Subsingleton.elim i j)).elim)).2
  have hg : ∀ᵐ w ∂P.prod P, good (N w.2) :=
    Measure.quasiMeasurePreserving_snd.ae (depth_and_good hn).2
  filter_upwards [ho,hc,Measure.quasiMeasurePreserving_fst.ae (windows hn hr hz ht W),
    Measure.quasiMeasurePreserving_fst.ae hg] with w h₁ h₂ hw hgood
  have hy := output_eq hw rfl he hs hj hb ht' hW h₁
  have hy' := regular_axis h₂.2.1 hy
  exact ⟨hy,h₂.2.1,hgood,hy',adds (X := pair N w.1) hgood.1 hy' rfl hy hs hj h₂⟩

lemma dominated (hn : Clocks P N) (hK : 1 ≤ K)
    (hm : K⁻¹ ≤ (mass (law P N) read q).toReal)
    (hf : FiniteChanges (P.prod P) (pair N) (law P N) read k (Common.single q))
    {out : Ω × Seeds Unit → Counts} (ho : Measurable out) {a : ℝ}
    (he : ∀ᵐ w ∂(P.prod P).prod (uniforms Unit),
      (result N read k q a w).2 = (Anchor.axis (out (w.1.2,w.2))).2)
    (U : Set Counts) (hU : MeasurableSet U) :
    (P.prod (uniforms Unit)).real (out ⁻¹' U) ≤ K * P.real (N ⁻¹' U) := by
  let E := (fun X : AxisZ => count X.2) ⁻¹' U
  have hE : MeasurableSet E := (count_meas.comp measurable_snd) hU
  have hp := (measurePreserving_snd (μ := P) (ν := P)).prod (MeasurePreserving.id (uniforms Unit))
  rw [← hp.measureReal_preimage (ho hU).nullMeasurableSet]
  have had : (law P N).real E = P.real (N ⁻¹' U) := by
    have h₁ : (model hn).f ⁻¹' E = Prod.snd ⁻¹' (N ⁻¹' U) := by
      ext w
      change count (pair N w).2 ∈ U ↔ N w.2 ∈ U
      rw [count_axis (X := pair N w) (n := N w.2) rfl]
    change (model hn).μ.real E = _
    rw [← (model hn).pres.measureReal_preimage hE.nullMeasurableSet,h₁]
    exact measurePreserving_snd.measureReal_preimage (hn.1 hU).nullMeasurableSet
  refine le_trans ?_ ((density hn hK hm hf a E hE).trans_eq (congrArg (K * ·) had))
  apply le_of_eq
  apply measureReal_congr
  apply eventuallyEqSet_iff.mpr
  filter_upwards [he] with w hw
  change out (w.1.2,w.2) ∈ U ↔ count (result N read k q a w).2 ∈ U
  rw [count_axis hw]

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition
