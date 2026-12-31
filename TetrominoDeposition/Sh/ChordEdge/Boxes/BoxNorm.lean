/-
Le Chen. P:sh-chord B1. Attainment, integrability and the probability of selecting the cutoff.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Rewards

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

open Link.MarkReplace
open Edge (row rev maxSum listOf signedBall listConst)

variable {μ : Measure Mark} {Q : Measure Film} [IsProbabilityMeasure Q]
  {f : Film} {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time} {x y z q : ℤ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {B : Ω → Marks} {g : Ω → Film}

variable [IsProbabilityMeasure P]

variable {A : Ω → ℝ}

lemma cutoff_risk (hb : 0 < b) (hi : Integrable A P)
    (hp : MemLp (fun ω => max (A ω) 0) 80 P)
    (hn : eLpNorm (fun ω => max (A ω) 0) 80 P ≤ 1)
    (hm : -ε ≤ ∫ ω, A ω ∂P) : P.real {ω | A ω = -b} ≤ (1+ε)/b := by
  let U := fun ω => max (A ω) 0
  have hU : Integrable U P := hp.integrable (by norm_num)
  have h1 : (∫ ω, U ω ∂P) ≤ 1 :=
    (mean_le_norm hp).trans ((ENNReal.toReal_mono ENNReal.one_ne_top hn).trans_eq
      ENNReal.toReal_one)
  have hd : Integrable (fun ω => U ω - A ω) P := hU.sub hi
  have he := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω => sub_nonneg.mpr (le_max_left _ _)) hd b
  rw [integral_sub hU hi] at he
  rw [le_div_iff₀ hb,mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _)) hb.le)
    (he.trans (by linarith))
  intro ω hw
  change b ≤ U ω - A ω
  change A ω = -b at hw
  have : 0 ≤ U ω := le_max_right _ _
  linarith

lemma box_stats (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    (he : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω)) (hs : Sizes μ P N B v)
    (hr : 1 ≤ r) (hT : r ≤ T) (hρ : ρ ≤ 1) (hb : 0 ≤ b) (σ : ℝ) (z : ℤ) :
    let M := scale μ P N B v T r
    let A := box μ N B v M r ρ σ b z
    (∀ᵐ ω ∂P, IsGreatest (offers (N ω) (B ω) (chordTime μ r) v M r ρ σ b z) (A ω)) ∧
    Integrable A P ∧ MemLp (fun ω => max (A ω) 0) 80 P ∧
      eLpNorm (fun ω => max (A ω) 0) 80 P ≤ 1 := by
  let M := scale μ P N B v T r
  let A := box μ N B v M r ρ σ b z
  obtain ⟨hu,hf⟩ := box_read hc hg he v M r ρ σ b z
  have hle : ⌊ρ*r⌋₊ ≤ ⌊r⌋₊ :=
    Nat.floor_mono (mul_le_of_le_one_left (zero_le_one.trans hr) hρ)
  have hA : AEMeasurable A P := (field_meas hg.measurable).aemeasurable.congr hf
  have ht := (IdentDistrib.of_ae_eq (field_meas hg.measurable).aemeasurable hf).comp
    (show Measurable (fun x : ℝ => max x 0) by fun_prop)
  obtain ⟨hm,hn⟩ := field_norm hc hg he hs hr hT hle (neg_nonpos.mpr hb)
    (offer_le (σ:=σ) hb) z
  have hp : MemLp (fun ω => max (A ω) 0) 80 P := ht.memLp_snd hm
  refine ⟨hu,?_,hp,(ht.eLpNorm_eq 80).symm.trans_le hn⟩
  have hi := (hp.integrable (by norm_num)).add (integrable_const b)
  refine hi.mono' hA.aestronglyMeasurable ?_
  filter_upwards [hu] with ω hω
  have hl : -b ≤ A ω := hω.2 (.inl rfl)
  change ‖A ω‖ ≤ max (A ω) 0 + b
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [le_max_right (A ω) 0],by linarith [le_max_left (A ω) 0]⟩

end TetrominoDeposition.Sh.ChordEdge.Boxes
