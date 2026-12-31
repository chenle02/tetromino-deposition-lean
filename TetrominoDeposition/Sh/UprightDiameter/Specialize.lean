/-
Le Chen. IV.3. Book, Chapter 20. Adapted for upright payment from Shells/Diameter
(SpecializeWide, SpecializePair, SpecializeLayers, Specialize).
-/
module

public import TetrominoDeposition.Shells.Diameter.Proof
public import TetrominoDeposition.Sh.UprightDiameter.Family
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Priced.Core

open Shells
open Cell (AxisZ)
open Variables (Scales)
open Diameter hiding Hits WideAt Wide Ordinary Gain ConfinedGain Bins Uniform

section

variable {Ω : Type*} [MeasurableSpace Ω] {a T b b' w w' c δ : ℝ} {m : ℕ} {l : Layout m}

lemma specialize_wide {X : AxisZ} {r : Fin m → ℝ} (hb : b' ≤ b) (hw : w ≤ w')
    (h : Wide a T b' w' l r X) : Wide a T b w l r X := by
  obtain ⟨x,p,q,⟨d,s,t,hs,hd,hd'⟩,⟨e,s₁,t₁,hs₁,he,he'⟩,hp,hq,hu⟩ := h
  exact ⟨x,p,q,⟨d,s,t,hs,hd,hd'.trans hb⟩,⟨e,s₁,t₁,hs₁,he,he'.trans hb⟩,hp,hq,hw.trans_lt hu⟩

lemma Basis.uniform_wide (D : Basis Ω) (hu : Diameter.Uniform D.μ c (Wide a T b w l))
    (hb : b' ≤ b) (hw : w ≤ w') (hd : 0 ≤ δ) (hc : c ≤ δ) :
    Diameter.Uniform D.μ δ (Wide a T b' w' l) := by
  obtain ⟨A,hA,hE,h,_⟩ := hu
  apply D.uniform (wide_joint _ _ _ _ _) hd
  intro r
  have hr := h r
  have hm : MeasurableSet {X | (r,X) ∈ A} := hA.preimage measurable_prodMk_left
  rw [D.transport hm] at hr
  refine le_trans ?_ (hr.trans hc)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω he
  exact (hE (D.read ω) hω.1 hω.2 r).mpr (specialize_wide hb hw he)

end

section

variable {Ω : Type*} [MeasurableSpace Ω] (D : Basis Ω) {K d : ℝ}

lemma Basis.pair_estimates (h : Family D.μ D.S K)
    (hd : d ∈ Ioo (0:ℝ) (min D.S.a (1/4))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      let s := T/M
      D.S.t₀ ≤ s ∧ ∀ a : ℝ, ∀ m : ℕ, ∀ ends : Fin m → ℤ × ℤ,
        (Layout.pairs ends).fits 0 (K*D.W T) →
        Diameter.Uniform D.μ (C*(M:ℝ)^(-meshExponent D.S d))
          (Wide a T (D.B s) ((M:ℝ)^(-meshExponent D.S d)*D.W T) (.pairs ends)) ∧
        ∀ c ∈ Icc (before a) (after (a+T)), IsLayer none c →
          Diameter.Uniform D.μ (C*(M:ℝ)^(-cutExponent D.S d))
            (WideAt a T (D.B s) ((M:ℝ)^d*D.W s) c (.pairs ends)) := by
  obtain ⟨C,t₀,hC,ht,hM⟩ := h 1 le_rfl d hd
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually hM] with M h₀ h'
  have hp : (0:ℝ) < M := Nat.cast_pos.mpr h₀
  filter_upwards [eventually_ge_atTop (max t₀ (M:ℝ)*M)] with T hT
  obtain ⟨hl,hu⟩ := max_le_iff.mp ((le_div_iff₀ hp).mpr hT)
  refine ⟨ht.trans hl,?_⟩
  intro a m ends hf
  have he := h' _ hl hu a m (.pairs ends)
  rw [div_mul_cancel₀ _ hp.ne'] at he
  exact (he hf).2

lemma Basis.pair_cut (h : Family D.μ D.S K) : CutBound D.μ D.S K := by
  intro d hd
  obtain ⟨C,hC,hM⟩ := D.pair_estimates h hd
  refine ⟨C,hC,?_⟩
  filter_upwards [hM] with M hm
  filter_upwards [hm] with T ht
  intro s a c hc hc' m ends hf
  exact (ht.2 a m ends hf).2 c hc hc'

end

section

variable {Ω : Type*} [MeasurableSpace Ω] (D : Basis Ω) {K : ℝ}

lemma Basis.pair_layers (h : Family D.μ D.S K) : LayersBound D.μ D.S K := by
  intro ρ δ hρ hδ
  obtain ⟨d,hd⟩ := pick_d D.physical
  obtain ⟨C,hC,hM⟩ := D.pair_estimates h hd
  have hm := (tendsto_rpow_neg_atTop (mesh_pos D.physical hd).1).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hM,eventually_ge_atTop 1,hm.eventually (Iic_mem_nhds hρ),
    hm.eventually (Iic_mem_nhds (div_pos hδ hC))] with M hu hm' hw hc
  filter_upwards [hu] with T ht
  intro a n ends hf
  obtain ⟨hT,hb⟩ := specialize_slack D.physical (M := (M:ℝ)) (by exact_mod_cast hm') ht.1
  refine D.uniform_wide (ht.2 a n ends hf).1 hb
    (mul_le_mul_of_nonneg_right hw (power_width_pos D.physical hT).le) hδ.le ?_
  rw [mul_comm C]
  exact (le_div_iff₀ hC).mp hc

end

section

namespace Basis

variable {Ω : Type*} [MeasurableSpace Ω] (D : Basis Ω) {K P κ : ℝ}

lemma small (h : Family D.μ D.S K) (hP : 1 ≤ P) (hκ : κ ∈ Ioo (0:ℝ) (1/2)) :
    SmallBound D.μ D.S P K κ := by
  obtain ⟨d,hd⟩ := pick_d D.physical
  have hJ : 1 ≤ P/κ+1 := le_add_of_nonneg_left (div_nonneg (zero_le_one.trans hP) hκ.1.le)
  obtain ⟨C,t₀,hC,_,he⟩ := h _ hJ d hd
  refine ⟨κ*meshExponent D.S d,C,mul_pos hκ.1 (mesh_pos D.physical hd).1,
    zero_lt_one.trans_le hC,?_⟩
  have hu : κ ≤ 1-κ := by linarith only [hκ.2]
  have hm := tendsto_rpow_atTop hκ.1
  filter_upwards [eventually_ge_atTop D.S.t₀,hm.eventually he,hm.eventually
    (eventually_ge_atTop t₀),hm.eventually (eventually_ge_atTop (1/D.W D.S.t₀))]
    with T ht hM hs hw
  intro s a n l hf
  have hT := D.physical.t₀_ge.trans ht
  have hp := zero_lt_one.trans_le hT
  have hl : s*T^κ = T := by
    unfold s
    rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
  have h' := hM s (hs.trans (Real.rpow_le_rpow_of_exponent_le hT hu))
    (Real.rpow_le_rpow_of_exponent_le hT hu) a n l
  rw [hl,← Real.rpow_mul hp.le κ (-meshExponent D.S d),mul_neg] at h'
  exact (h' (specialize_fit D.physical hκ.1 ht hw hf)).imp_right And.left

end Basis

end

end TetrominoDeposition.Sh.Upright.Priced.Core
