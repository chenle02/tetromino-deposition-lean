/-
Le Chen. Tests against a `SlopeLimit`, adapted from the `FlatLimit` versions
(Ages/StationaryLimitTest.lean and Ages/StationaryLimit.lean; `FlatLimit` is `SlopeLimit` at
slope 0). The proofs are line for line: only `X.score 0 t 0` becomes `X.score 0 t u`. The
window and clip lemmas (`stationary_windows`, `stationaryClip_*`) do not mention the limit and
are used unchanged. Book, Chapter 14 (I1).
-/
module

public import TetrominoDeposition.Speed.SlopeLimitExists
public import TetrominoDeposition.Ages.StationaryLimitWindow
public import TetrominoDeposition.Ages.StationaryLimitClip

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Speed

open Graphical Ages Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {u : ℝ}
  {ν : Measure (Profile ℝ)} {B : ℝ}

/-- A bounded continuous local test against a `SlopeLimit`. -/
lemma slope_bounded (hl : SlopeLimit X u ν) {G : Profile ℝ → ℝ}
    (hc : Continuous G) (hb : ∃ M : ℝ, ∀ P, |G P| ≤ M)
    (hj : ∃ J : Finset ℤ, ∀ P Q, EqOn P Q (J : Set ℤ) → G P = G Q)
    (ht : ∀ t : ℝ, 0 ≤ t → (∫ ω, G (repin (fun i => X.score 0 t u i ω)) ∂X.law) ≤ B) :
    (∫ P, G P ∂ν) ≤ B := by
  obtain ⟨T,hT,_,h⟩ := hl.2.2
  obtain ⟨hi,he⟩ := h G hc hb hj
  refine le_of_tendsto he (Eventually.of_forall fun n => ?_)
  rw [div_le_iff₀ (hT n)]
  have hB : IntegrableOn (fun _ : ℝ => B) (Icc 0 (T n)) := integrableOn_const
  refine (setIntegral_mono_on (hi n) hB measurableSet_Icc (fun t h' => ht t h'.1)).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Icc_of_le (hT n).le, sub_zero, smul_eq_mul, mul_comm]

/-- Integrate out the fresh record before applying the local limit. -/
lemma slope_test (hl : SlopeLimit X u ν) {F : Profile ℝ × Ω → ℝ} {M : ℝ}
    (hm : ∀ P, AEMeasurable (fun ω => F (P,ω)) X.law)
    (hb : ∀ z, |F z| ≤ M)
    (hc : ∀ᵐ ω ∂X.law, Continuous (fun P => F (P,ω)))
    (hj : ∃ J : Finset ℤ, ∀ᵐ ω ∂X.law, ∀ P Q, EqOn P Q (J : Set ℤ) → F (P,ω) = F (Q,ω))
    (hi : Integrable F (ν.prod X.law))
    (ht : ∀ t : ℝ, 0 ≤ t → Integrable
      (fun z : Ω × Ω => F (repin (fun i => X.score 0 t u i z.1),z.2)) (X.law.prod X.law) ∧
      (∫ z, F (repin (fun i => X.score 0 t u i z.1),z.2) ∂X.law.prod X.law) ≤ B) :
    (∫ z, F z ∂ν.prod X.law) ≤ B := by
  have hν := hl.1
  haveI := X.prob
  let G := fun P => ∫ ω, F (P,ω) ∂X.law
  have hd (P : Profile ℝ) : ∀ᵐ ω ∂X.law, ‖F (P,ω)‖ ≤ M :=
    Eventually.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hb _)
  have hG : Continuous G :=
    continuous_of_dominated (F := fun P ω => F (P,ω))
      (fun P => (hm P).aestronglyMeasurable) hd (integrable_const M) hc
  have hM (P : Profile ℝ) : |G P| ≤ M := by
    simpa only [G,Real.norm_eq_abs,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (f := fun ω => F (P,ω)) (hd P)
  rw [integral_prod _ hi]
  refine slope_bounded hl hG ⟨M,hM⟩ ?_ ?_
  · obtain ⟨J,hJ⟩ := hj
    exact ⟨J,fun P Q h => integral_congr_ae (hJ.mono fun _ h' => h' P Q h)⟩
  · intro t ht'
    obtain ⟨h₁,h₂⟩ := ht t ht'
    exact (integral_prod _ h₁).ge.trans h₂

/-- Nonnegative local tests with a random finite window: clip the height and
the window, both restrictions disappear almost surely. -/
lemma slope_limit (hl : SlopeLimit X u ν)
    {F : Profile ℝ × Ω → ℝ}
    (hm : ∀ P, AEMeasurable (fun ω => F (P,ω)) X.law)
    (hn : ∀ z, 0 ≤ F z)
    (hc : ∀ᵐ ω ∂X.law, Continuous (fun P => F (P,ω)))
    (hlocal : ∀ᵐ ω ∂X.law, ∃ J : Finset ℤ,
      ∀ P Q, EqOn P Q (J : Set ℤ) → F (P,ω) = F (Q,ω))
    (hi : Integrable F (ν.prod X.law))
    (ht : ∀ t : ℝ, 0 ≤ t → Integrable
      (fun z : Ω × Ω => F (repin (fun i => X.score 0 t u i z.1),z.2)) (X.law.prod X.law) ∧
      (∫ z, F (repin (fun i => X.score 0 t u i z.1),z.2) ∂X.law.prod X.law) ≤ B) :
    (∫ z, F z ∂ν.prod X.law) ≤ B := by
  have hν := hl.1
  haveI := X.prob
  obtain ⟨E,hE,ha,hj⟩ := stationary_windows hm hc hlocal
  refine le_of_tendsto (stationaryClip_tendsto hi hn hE ha) (Eventually.of_forall fun n => ?_)
  refine slope_test (M := (n:ℝ)) hl ?_ ?_ ?_ ?_ (stationaryClip_integrable hi (hE n) n) ?_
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
    exact (stationaryClip_bounds hn (E n) n (repin (fun i => X.score 0 t u i z.1),z.2)).2.1

end TetrominoDeposition.Speed
