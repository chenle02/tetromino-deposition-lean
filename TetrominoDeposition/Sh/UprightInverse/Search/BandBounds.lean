/-
Le Chen. I9c, strict doubling. Book, Chapter 20. Adapted from SQ1 Q11,
Sh/Duration/BandBounds.lean.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.BandPenalty
public import TetrominoDeposition.Sh.UprightInverse.Search.Flat
public import TetrominoDeposition.Sh.UprightInverse.Search.EndpointBound

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical

universe u

variable {C c eps : ℝ}

/-- The single-site field uses an attaining passage. The inequality B ≤ b T
keeps the slope unchanged and b T ≤ 2B doubles the intercept. -/
lemma band_prefix (hC : 0 < C) (hc : 0 < c) (he : 0 < eps) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Ω → Counts} {v t₀ B : ℝ} {b : ℝ → ℝ} {T s : Time},
        Clocks P N → TailBounds P N v b C c t₀ → t₀ ≤ (T:ℝ) → s ≤ T →
        0 < B → B ≤ b T → b T ≤ 2*B →
        P.real {ω | ¬ ∀ y : ℤ, run (3/4) (N ω) full 0 0 s y - (s:ℝ)*v ≤
          M * B + eps * |(y:ℝ)| / B} ≤ 1/10 := by
  obtain ⟨M,hM,hband⟩ := band_penalty.{u} hC hc he
  refine ⟨2*M,by linarith only [hM],?_⟩
  intro Ω _ P _ N v t₀ B b T s hcl ht hT hs hB hlo hhi
  have hb := hB.trans_le hlo
  refine le_trans ?_ (hband hcl ht hT hs hb)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [Cell.search_event hcl] with ω hω hbad
  obtain ⟨y,hy⟩ := not_forall.mp hbad
  obtain ⟨x,hx⟩ := run_attained hω.1 s y
  refine ⟨x,y,_,hx,lt_of_le_of_lt ?_ (lt_of_not_ge hy)⟩
  refine (sub_le_self _ (by positivity)).trans (add_le_add ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left hhi (zero_le_one.trans hM)).trans_eq (by ring)
  · exact div_le_div_of_nonneg_left (by positivity) hB hlo

/-- The price M' is chosen after k and before the radius A used for the
shortfall. This estimate can thus be intersected by association for any A. -/
lemma band_endpoint (hC : 0 < C) (hc : 0 < c) (he : 0 < eps) {k : ℕ} (hk : 1 ≤ k) :
    ∃ Mp : ℝ, 1 ≤ Mp ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N : Ω → Counts} {v t₀ : ℝ} {b : ℝ → ℝ} {t : Time},
        Clocks P N → TailBounds P N v b C c t₀ → t₀ ≤ (t:ℝ) → 0 < b t →
        1/2 ≤ P.real {ω | endpointBound (N ω) t univ (fun x y =>
          (t:ℝ)*v + Mp * b t + eps * |(y:ℝ)| / (k * b t) - |(x:ℝ)-y| / (2 * b t))} := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  obtain ⟨Mp,hMp,hband⟩ := band_penalty.{u} hC hc (div_pos he hk')
  refine ⟨Mp,hMp,?_⟩
  intro Ω _ P _ N v t₀ b t hcl ht hT hb
  refine (show (1:ℝ)/2 ≤ 1 - 1/10 by norm_num).trans
    (Cell.PhysicalScaleRatio.measureReal_ge_of_compl_le (endpointBound_meas hcl t _ _) ?_)
  refine (measureReal_mono ?_).trans (hband hcl ht hT le_rfl hb)
  intro ω hω
  by_contra hbad
  apply hω
  intro y _ x q hq
  apply le_of_not_gt
  intro hh
  apply hbad
  refine ⟨x,y,q,hq,?_⟩
  rw [div_mul_eq_mul_div, div_div]
  linarith only [hh]

end TetrominoDeposition.Sh.Upright.Inverse.Search
