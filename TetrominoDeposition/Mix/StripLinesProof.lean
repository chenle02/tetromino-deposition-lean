/-
Le Chen. L:mix-a71: `StripLinesSupply`. The units, the cost bounds, the
gain and the rules for the added launches of the film of one diagram form a system with
constants common to all fractions, and the supply of lines of such a system is uniform. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Strip.Frame
public import TetrominoDeposition.Mix.Strip.Supply
public import TetrominoDeposition.Mix.FreeScores.Reduce
import TetrominoDeposition.Mix.SharedLaunch.Gain
import TetrominoDeposition.Mix.SharedLaunch.Proof
import TetrominoDeposition.Shells.Insertion.Proof
import TetrominoDeposition.Shells.CuttingPlanarity.Cutting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Strip

open Ages (Diagram)
open Cell (AxisZ)
open Shells Shells.Insertion
open Shells.Diameter (Region Gain)
open FreeScores (flat speed₀)

universe v

/-- A larger radius allows more paths. -/
lemma gain_wider {S : Variables.Scales} {v a t z A H D D' : ℝ} (hW : 0 ≤ S.W t) (h : D ≤ D')
    {Y : AxisZ} (hY : Gain S v a t z A H D Y) : Gain S v a t z A H D' Y := by
  intro i hi y hy
  obtain ⟨p,hp,hs,hf,hc,hv⟩ := hY i hi y hy
  exact ⟨p,hp,hs,hf,fun c hc' => (hc c hc').trans (mul_le_mul_of_nonneg_right h hW),hv⟩

/-- The gain of a panel with a positive radius common to all fractions. -/
theorem wide_panel (h : UniformBoxGain.{v}) : ∃ R p t₁ : ℝ, 0 < R ∧ 0 < p ∧ 1 ≤ t₁ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
      ∀ (a : ℝ) (y : ℤ), ∃ E,
        Reads (Gain (flat A) (speed₀ X) a (t/X.α) y 1 X.d⁻¹ R) E ∧
        (Region.mk a (a+t/X.α) univ).Local (fun Y => Y ∈ E) ∧ p ≤ (filmLaw X).real E := by
  obtain ⟨D,p,t₁,hp,ht₁,h⟩ := SharedLaunch.uniform_panel h
  refine ⟨max D 1,p,t₁,lt_max_of_lt_right one_pos,hp,ht₁,fun S _ X t A ht hA a y => ?_⟩
  have := X.prob
  obtain ⟨E,hE,-,hpE⟩ := h S X t A ht hA a y
  obtain ⟨F,hF⟩ := SharedLaunch.gain_reads (flat A) (speed₀ X) a (t/X.α) y 1 X.d⁻¹ (max D 1)
  refine ⟨F,hF,fun Y Y' hY hY' hh => propext ?_,hpE.trans ?_⟩
  · refine (hF.2 _ hY).trans (Iff.trans ?_ (hF.2 _ hY').symm)
    have hf : Interior.Follows a (t/X.α) 0 Y Y' := fun s hs w => by
      rw [add_zero]
      exact hh s hs w trivial
    have := SharedLaunch.gain_iff (S := flat A) (v := speed₀ X) (z := y) (A := 1) (H := X.d⁻¹)
      (D := max D 1) hf
    rwa [add_zero] at this
  · have hpres := FreeScores.film_preserving X
    rw [filmLaw,map_measureReal_apply hpres.measurable hE.1,
      map_measureReal_apply hpres.measurable hF.1]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [FreeScores.film_regular X] with ω hω hm
    exact (hF.2 _ hω.1).2 (gain_wider (sq_nonneg _) (le_max_left _ _) ((hE.2 _ hω.1).1 hm))

/-- The rules for the added launches of a film, for finitely many requests. -/
theorem film_changes {S : Type v} [MeasurableSpace S] (X : Diagram S) :
    ∃ (read : Reader) (k : Request → Rule), Extraction read ∧
      (∀ b : Band, 0 < b.span → ∀ o : Origin,
        (filmLaw X).map (read b o) = localLaw (filmLaw X) read b) ∧
      ∀ (I : Type) [Fintype I] (r : I → Request),
        (∀ i, Admissible (filmLaw X) read (r i)) →
          FiniteChanges.{v} (X.law.prod X.law) (film X) (filmLaw X) read k r := by
  obtain ⟨read,hex,h⟩ := translatedInsertion.{v}
  have := X.prob
  obtain ⟨hl,k,-,hf⟩ := h X.α X.pos S X.law X.N X.B X.clocks
  rw [SharedLaunch.film_square] at hl
  simp only [SharedLaunch.film_square] at hf
  exact ⟨read,k,hex,hl,hf⟩

/-- **L:mix-a71**, the unit D7. -/
theorem strip_lines_supply : StripLinesSupply.{v} := by
  intro hs hr hc hl hg d hd D δ H e η hD hδ hδ₁ hH he heδ hη hη₁
  obtain ⟨κ,C₁,ν,hC₁,hν,hU⟩ := film_units hs hr hc hl
  obtain ⟨R,p,t₁,hR,hp,-,hgain⟩ := wide_panel hg
  obtain ⟨s₀,hs₀⟩ : ∃ s₀, ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s A B : ℝ),
      s₀ ≤ s → IsScale X s A → IsScale X s B → A = B := by
    obtain ⟨_,_,s₀,-,-,-,h⟩ := hs
    exact ⟨s₀,fun S _ X s A B h1 hA hB => (h S X s h1).1.unique hA hB⟩
  obtain ⟨C,r₁,hC,hr₁,h⟩ := supply.{v} κ (t₁ := max t₁ κ.t₀) hC₁ hν hp hR
    (fun X _ => CuttingPlanarity.cutting X) hd hD hδ hδ₁ hH he heδ hη
  refine ⟨C,max r₁ (max κ.t₀ s₀),hC,hr₁.trans (le_max_left _ _),fun S _ X r A hr hA => ?_⟩
  obtain ⟨b1,b2⟩ := max_le_iff.1 hr
  obtain ⟨b2,b3⟩ := max_le_iff.1 b2
  have := X.prob
  obtain ⟨U,eα,ed,ev,hscale,hcosts⟩ := hU S X
  have hα : (0:ℝ) < X.α := X.pos
  have sys : System U (X.law.prod X.law) (film X) C₁ ν p R (max t₁ κ.t₀) := {
    meas := (FreeScores.film_preserving X).measurable
    quiet := AxisShift.quiet_pair X.clocks
    clocks := SharedLaunch.film_clocks X
    costs := hcosts
    gain := by
      intro t ht a y
      obtain ⟨c1,c2⟩ := max_le_iff.1 ht
      have := hgain S X (U.α*t) (U.A (U.α*t)) c1 (hscale _ c2) a y
      rw [eα,mul_div_cancel_left₀ _ hα.ne',← eα,← ed] at this
      have hv : speed₀ X = U.v := ev.symm
      rw [hv] at this
      exact this
    rules := film_changes X }
  have key := h U (S × S) (X.law.prod X.law) (film X) sys (r/X.α)
    (by rwa [eα,mul_div_cancel₀ _ hα.ne'])
  have eA : U.A r = A := hs₀ S X r _ _ b3 (hscale r b2) hA
  have eW : U.S.W (r/X.α) = A^2 := by
    change U.A (U.α*(r/X.α))^2 = _
    rw [eα,mul_div_cancel₀ _ hα.ne',eA]
  have eb : U.b (r/X.α) = A/X.d := by
    change U.A (U.α*(r/X.α))/U.d = _
    rw [eα,mul_div_cancel₀ _ hα.ne',eA,ed]
  rw [eW,eb,ev] at key
  exact key

end TetrominoDeposition.Mix.Strip
