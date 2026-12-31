/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Two independent
translates with the same law, using the original clocks. Adapted from Cell.PhysicalConfinement
modules Copies and CopiesLaw.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofReader
public import TetrominoDeposition.Cell.TwoProfiles.Search.Routes
public import TetrominoDeposition.Mix.PathSumCount

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Strip

open Cell Endgame Function Cell.PhysicalConfinement Cell.Chord
open scoped ENNReal

def StripCopies.{u} : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N →
    ∀ (w t : Time) (v₀ b ζ K : ℝ), 0 < (t : ℝ) → 0 < b → 0 < ζ → 1 < ζ * b ^ 2 →
      let k : ℤ := ⌈9 * ζ * b ^ 2⌉
      ∃ Y : ℝ → Ω → ℝ, ∀ z : ℝ,
        Measurable (Y z) ∧
        (∀ᵐ ω ∂P, IsGreatest
          (physicalStripValues (N ω) Upright.M w t z v₀ b ζ K) (Y z ω)) ∧
        IndepFun (Y z) (Y (z + k)) P ∧ IdentDistrib (Y z) (Y (z + k)) P P

def givesMaximum (t : Time) (z v₀ b ζ K : ℝ) (F : Film → ℝ) :=
  ∀ f : Film, good (frames f) →
    IsGreatest (physicalStripValues (frames f) Upright.M 0 t z v₀ b ζ K) (F f)

lemma on_films (hr : StripReader) {t : Time} (ht : 0 < (t : ℝ))
    (v₀ b ζ K : ℝ) (hb : 0 < b) (hζ : 0 < ζ) :
    ∃ F : ℝ → Film → ℝ, ∀ z : ℝ, Measurable (F z) ∧
      givesMaximum t z v₀ b ζ K (F z) ∧ readsOn t z b ζ (F z) := by
  choose G hG using fun z => hr t ht z v₀ b ζ K hb hζ
  refine ⟨fun z => G z ∘ readBits, fun z => ⟨(hG z).1.comp readBits_meas, ?_, ?_⟩⟩
  · intro f hf
    exact (hG z).2.1 (readBits f) hf
  intro f g hf hg he
  exact (hG z).2.2 (readBits f) (readBits g) hf hg he

lemma roll_route {f : Film} {s : Time} {y : ℤ} {w : Set Time}
    {x q : ℤ} {cs : List ℤ}
    (h : Route (frames f) Upright.M s y w cs x q) (k : ℤ) :
    Route (frames (roll k f)) Upright.M s (y+k) w cs (x+k) q := by
  have hr := TwoProfiles.route_shift h (-k)
  rw [sub_neg_eq_add,sub_neg_eq_add] at hr
  exact hr

lemma roll_moves (f : Film) (k : ℤ) :
    Moves (frames f,Upright.M) (frames (roll k f),Upright.M) 0 k := by
  intro s t _ x y q cs
  simp only [zero_add]
  refine ⟨fun h => roll_route h k, fun h => ?_⟩
  have hr := roll_route (f := roll k f) h (-k)
  rw [roll_sum,neg_add_cancel,roll_zero,add_neg_cancel_right,add_neg_cancel_right] at hr
  exact hr

lemma strip_same_law {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hc : MarkedClocks α ρ frames flags) {t : Time} {z v₀ b ζ K : ℝ} {k : ℤ}
    {F G : Film → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hf : givesMaximum t z v₀ b ζ K F) (hg : givesMaximum t (z+k) v₀ b ζ K G) :
    IdentDistrib F G ρ ρ := by
  have hp := roll_mp hc k
  refine IdentDistrib.trans (IdentDistrib.of_ae_eq hF.aemeasurable ?_)
    (ramp_pull hp hG.aemeasurable)
  filter_upwards [film_ready hc,hp.quasiMeasurePreserving.ae (film_ready hc)] with f h₁ h₂
  have h := (roll_moves f k).values t z v₀ b ζ K
  have hm := hf f h₁.1
  change physicalStripValues (frames f) Upright.M 0 t z v₀ b ζ K =
    physicalStripValues (frames (roll k f)) Upright.M 0 t (z+k) v₀ b ζ K at h
  rw [h] at hm
  exact hm.unique (hg _ h₂.1)

/-- One family of readers on the given clocks, with the same choice of
reader for both occurrences of each centre. The restart preserves all
route words on the window, including cuts exactly at either end. -/
theorem stripCopies.{u} (hr : StripReader) : StripCopies.{u} := by
  intro Ω _ P _ N hc w t v₀ b ζ K ht hb hζ hw k
  obtain ⟨ρ,hρ,hcρ,f,hf,he⟩ := build_model (Mix.plain_clocks hc)
  let g := late w ∘ f
  have hp : MeasurePreserving g P ρ := (late_mp hcρ w).comp hf
  obtain ⟨F,hF⟩ := on_films hr ht v₀ b ζ K hb hζ
  refine ⟨fun z => F z ∘ g, fun z => ⟨(hF z).1.comp hp.measurable, ?_, ?_, ?_⟩⟩
  · filter_upwards [he,hf.quasiMeasurePreserving.ae (film_ready hcρ),
      hp.quasiMeasurePreserving.ae (film_ready hcρ)] with ω he' h₁ h₂
    have hv := (hF z).2.1 (g ω) h₂.1
    change IsGreatest (physicalStripValues (resumeAt w (frames (f ω),Upright.M)).1
      (resumeAt w (frames (f ω),Upright.M)).2 0 t z v₀ b ζ K) (F z (g ω)) at hv
    have he₁ : frames (f ω) = N ω := congrArg Prod.fst he'
    rw [values_restart (X := (frames (f ω),Upright.M)) h₁.1,he₁] at hv
    exact hv
  · apply (indep_pull_iff hp (hF z).1 (hF (z+k)).1).mpr
    exact strip_independent hcρ ht hw (Int.le_ceil _)
      (hF z).1 (hF (z+k)).1 (hF z).2.2 (hF (z+k)).2.2
  exact (ramp_pull hp (hF z).1.aemeasurable).trans
    ((strip_same_law hcρ (hF z).1 (hF (z+k)).1 (hF z).2.1 (hF (z+k)).2.1).trans
      (ramp_pull hp (hF (z+k)).1.aemeasurable).symm)

end Strip

end TetrominoDeposition.Sh.Upright.Ratios
