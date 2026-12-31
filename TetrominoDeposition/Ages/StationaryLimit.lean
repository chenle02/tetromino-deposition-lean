/-
Le Chen. Transfer a uniform estimate to a flat time-average limit. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ClockInput
public import TetrominoDeposition.Ages.StationaryLimitClip
public import TetrominoDeposition.Ages.StationaryLimitTest
public import TetrominoDeposition.Ages.StationaryLimitWindow

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

/-- Truncate the height of a nonnegative local test and require its
dependence to fit within a deterministic finite window. Both restrictions
eventually disappear almost surely. -/
lemma stationary_limit (_h : LineInput.{v}) {ν : Measure (Profile ℝ)} (hl : X.FlatLimit ν)
    {F : Profile ℝ × Ω → ℝ} {B : ℝ}
    (hm : ∀ P, AEMeasurable (fun ω => F (P,ω)) X.law)
    (hn : ∀ z, 0 ≤ F z)
    (hc : ∀ᵐ ω ∂X.law, Continuous (fun P => F (P,ω)))
    (hlocal : ∀ᵐ ω ∂X.law, ∃ J : Finset ℤ,
      ∀ P Q, EqOn P Q (J : Set ℤ) → F (P,ω) = F (Q,ω))
    (hi : Integrable F (ν.prod X.law))
    (ht : ∀ t : ℝ, 0 ≤ t → Integrable
      (fun z : Ω × Ω => F (repin (fun i => X.score 0 t 0 i z.1),z.2)) (X.law.prod X.law) ∧
      (∫ z, F (repin (fun i => X.score 0 t 0 i z.1),z.2) ∂X.law.prod X.law) ≤ B) :
    (∫ z, F z ∂ν.prod X.law) ≤ B := by
  have hν := hl.1
  obtain ⟨E,hE,ha,hj⟩ := stationary_windows hm hc hlocal
  refine le_of_tendsto (stationaryClip_tendsto hi hn hE ha) (Eventually.of_forall fun n => ?_)
  refine stationary_test (M := (n:ℝ)) hl ?_ ?_ ?_ ?_ (stationaryClip_integrable hi (hE n) n) ?_
  · intro P
    exact ((hm P).min (aemeasurable_const (b := (n:ℝ)))).indicator (hE n)
  · intro z
    obtain ⟨hz,_,hh⟩ := stationaryClip_bounds hn (E n) n z
    rw [abs_of_nonneg hz]
    exact hh
  · filter_upwards [hc] with ω hω
    by_cases hw : ω ∈ E n
    · have he : (fun P => stationaryClip F (E n) n (P,ω)) = fun P => min (F (P,ω)) (n:ℝ) :=
        funext fun P => indicator_of_mem (show (P,ω) ∈ Prod.snd ⁻¹' E n from hw) _
      rw [he]
      exact hω.min continuous_const
    · have he : (fun P => stationaryClip F (E n) n (P,ω)) = fun _ => 0 :=
        funext fun P => indicator_of_notMem (show (P,ω) ∉ Prod.snd ⁻¹' E n from hw) _
      rw [he]
      exact continuous_const
  · obtain ⟨J,hJ⟩ := hj n
    refine ⟨J,?_⟩
    filter_upwards [hJ] with ω hω P Q hPQ
    by_cases hw : ω ∈ E n
    · simp only [stationaryClip,indicator_of_mem (show (P,ω) ∈ Prod.snd ⁻¹' E n from hw),
        indicator_of_mem (show (Q,ω) ∈ Prod.snd ⁻¹' E n from hw),hω hw P Q hPQ]
    · simp only [stationaryClip,indicator_of_notMem (show (P,ω) ∉ Prod.snd ⁻¹' E n from hw),
        indicator_of_notMem (show (Q,ω) ∉ Prod.snd ⁻¹' E n from hw)]
  · intro t ht'
    obtain ⟨h₁,h₂⟩ := ht t ht'
    have h₃ := stationaryClip_integrable h₁ (hE n) n
    refine ⟨h₃,(integral_mono h₃ h₁ ?_).trans h₂⟩
    intro z
    exact (stationaryClip_bounds hn (E n) n (repin (fun i => X.score 0 t 0 i z.1),z.2)).2.1

end TetrominoDeposition.Ages.Diagram
