/-
Le Chen. P:sh-chord. Uniform bound for the least multiplier and removal of regularization.
Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Centring.Mean
public import TetrominoDeposition.Cell.ChordSavingLeast

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Centring.Saving

open Graphical Cell Cell.Chord

open Cell.ChordSaving (widen factor_one envelope_eq)
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {M : Ω → Marks} {h : TailParameters}
  {a o w x q K Y H : ℝ} {t : Time} {z : ℤ}

/-- The least multiplier is at most the one needed before the cutoff. -/
lemma bounded (hh : h.Valid) (hq : 0 < q) (hK : 1 ≤ K)
    (early : ∀ t : Time, 1 ≤ (t:ℝ) → (t:ℝ) ≤ Y → ∀ w : ℝ, |w| < a → ∀ z : ℤ,
      ∀ x : ℝ, 0 < x → P.real {ω | x < |markError P N M o t w z ω|} ≤ (K/x)^q)
    (late : ∀ k ∈ markUsable P N M o h a q, ∀ t : Time, 1 ≤ (t:ℝ) → Y ≤ (t:ℝ) →
      ∀ w : ℝ, |w| < a → ∀ z : ℤ, ∀ x : ℝ, 0 < x →
        P.real {ω | x < |markError P N M o t w z ω|} ≤
          (envelope { h with K := k } (centred (velocity P N M) o) a w t x/2/x)^q)
    (hn : (markUsable P N M o h a q).Nonempty) : K ∈ markUsable P N M o h a q := by
  have hk := Envelope.least hq hn
  set k := sInf (markUsable P N M o h a q)
  have h₁ : 1 ≤ k := hk.1.1
  have hm : max K (k/2) ∈ markUsable P N M o h a q := by
    refine ⟨hK.trans (le_max_left _ _),fun t ht w hw z x hx => ?_⟩
    rcases le_total (t:ℝ) Y with hy|hy
    · refine (early t ht hy w hw z x hx).trans (le_trans ?_
        (widen hh hw ht hx hq (zero_le_one.trans hK) (le_max_left _ _)))
      rw [envelope_eq]
      exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (factor_one hh hw ht)) hx.le) hq.le
    · refine (late k hk.1 t ht hy w hw z x hx).trans (le_trans (le_of_eq ?_)
        (widen hh hw ht hx hq (by positivity) (le_max_right _ _)))
      rw [envelope_eq,envelope_eq]
      ring_nf
  have hc : k ≤ K := (le_max_iff.mp (hk.2 hm)).resolve_right (by linarith only [h₁])
  exact ⟨hK,fun t ht w hw z x hx => (hk.1.2 t ht w hw z x hx).trans
    (widen hh hw ht hx hq (by positivity) hc)⟩

/-- Let the regularization decrease to zero with one multiplier. -/
lemma limit (hq : 0 < q)
    (hu : ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → K ∈ markUsable P N M o (powers H K ζ) a q)
    (ht : 1 ≤ (t:ℝ)) (hw : |w| < a) (hx : 0 < x) :
    P.real {ω | x < |markError P N M o t w z ω|} ≤
      (envelope (powers H K 0) (centred (velocity P N M) o) a w t x/x)^q := by
  have hc : Continuous fun ζ : ℝ =>
      (envelope (powers H K ζ) (centred (velocity P N M) o) a w t x/x)^q := by
    refine Continuous.rpow_const ?_ (fun _ => Or.inr hq.le)
    simp only [envelope,durationFactor,powers]
    fun_prop
  refine ge_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0:ℝ)) _) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with ζ hζ
  exact (hu ζ hζ.1 hζ.2).2 t ht w hw z x hx

lemma small_factor {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ H : ℕ in atTop, 2040000 ≤ (H:ℝ) ∧
      ∀ ε : ℝ, ε ≤ 1/2 → C*(base H)^(-1+ε) ≤ 1/4 := by
  have high : ∀ᶠ H : ℕ in atTop, 2040000 ≤ (H:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [high,tendsto_natCast_atTop_atTop.eventually (base_eventually ((4*C)^2))]
    with H hH hb
  refine ⟨hH,fun ε he => ?_⟩
  have h₁ : 1 ≤ base H := (one_le_pow₀ (by linarith only [hC])).trans hb
  have hp := zero_lt_one.trans_le h₁
  have hs : 4*C ≤ √(base H) := Real.le_sqrt_of_sq_le hb
  have hr := Real.rpow_le_rpow_of_exponent_le h₁ (by linarith only [he] : -1+ε ≤ -(1/2))
  rw [Real.rpow_neg hp.le,← Real.sqrt_eq_rpow] at hr
  have hq : 0 < √(base H) := Real.sqrt_pos.mpr hp
  refine (mul_le_mul_of_nonneg_left hr (by linarith only [hC])).trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ hq]
  linarith only [hs]

end TetrominoDeposition.Sh.Link.Centring.Saving
