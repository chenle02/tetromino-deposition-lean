/-
Le Chen. Absorb the logarithmic cost scale in an arbitrarily small power. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Selected.Miss
public import TetrominoDeposition.Shells.Diameter.SpecializeFit
public import TetrominoDeposition.Shells.Diameter.Control
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Cluster

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω) {p κ δ : ℝ}

lemma controlled (hp : 1 ≤ p) (hk : κ ∈ Ioo (0:ℝ) (1/2)) (hd : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ m : ℕ, ∀ site : Fin m → ℤ, (∀ i, |(site i:ℝ)| ≤ T^p) →
      ∀ offer : Fin m → ℝ,
        D.law.real {ω | ∃ z, Contender (slab 0 T (D.read ω)) (Free site offer)
          (D.B (T^(1-κ))) z ∧ ¬ RangeCost D.S D.v (T^(1-κ)) (T^δ) z} ≤ T^(-κ) := by
  have hJ : 1 ≤ p/κ+1 := le_add_of_nonneg_left (div_nonneg (zero_le_one.trans hp) hk.1.le)
  have h := D.control le_rfl hJ (div_pos hd hk.1) le_rfl
  have hm := tendsto_rpow_atTop hk.1
  filter_upwards [eventually_ge_atTop D.S.t₀,hm.eventually h,
    hm.eventually (eventually_ge_atTop D.S.t₀),
    hm.eventually (eventually_ge_atTop (1/D.W D.S.t₀))] with T ht hM hs hw
  intro m site hsite offer
  have hT := D.physical.t₀_ge.trans ht
  have ht' := zero_lt_one.trans_le hT
  have he := Real.rpow_le_rpow_of_exponent_le hT (by linarith only [hk.2] : κ ≤ 1-κ)
  have he' : T^(1-κ)*T^κ = T := by rw [← Real.rpow_add ht',sub_add_cancel,Real.rpow_one]
  have hu := hM _ (hs.trans he) he 0 m (Layout.free site)
  rw [he',← Real.rpow_mul ht'.le κ (δ/κ),mul_div_cancel₀ _ hk.1.ne',
    ← Real.rpow_mul ht'.le κ (-1),mul_neg,mul_one] at hu
  exact hu (specialize_fit D.physical hk.1 ht hw (P := p) (K := 1)
    (l := Layout.free site) hsite) offer

lemma narrow {m : ℕ} {site : Fin m → ℤ} {T b w u : ℝ}
    (h : Uniform D.μ u (Wide 0 T b w (.free site))) (offer : Fin m → ℝ) :
    D.law.real {ω | Wide 0 T b w (.free site) offer (D.read ω)} ≤ u := by
  obtain ⟨E,hE,he,hb,_⟩ := h
  have hu := hb offer
  have hm : MeasurableSet {X | (offer,X) ∈ E} := hE.preimage measurable_prodMk_left
  rw [D.transport hm] at hu
  refine le_trans ?_ hu
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hw hw'
  exact (he (D.read ω) hw.1 hw.2 offer).mpr hw'

end Cluster

end TetrominoDeposition.Shells.Selected
