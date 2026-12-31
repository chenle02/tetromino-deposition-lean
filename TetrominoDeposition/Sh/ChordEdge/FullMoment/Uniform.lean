/-
Le Chen. P:sh-chord B5. One norm constant for every realization and every output. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Running
public import TetrominoDeposition.Graphical.Inputs

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.FullMoment

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {r T v M C L c q b ε η d δ A H u a s : ℝ} {n k m : ℕ} {t : Time}

open Link.MarkReplace

/-- Transfer a centred flat norm, allowing a change of law and reflection
of the site as well as a different realization. -/
lemma transfer {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {ν : Measure Mark} {N' : Ω' → Counts} {B' : Ω' → Marks} {x y : ℤ}
    (he : chordSpeed μ P N B 0 = chordSpeed ν Q N' B' 0)
    (hz : IdentDistrib (chordScore μ N B s 0 x) (chordScore ν N' B' s 0 y) P Q)
    (h : ChordNorm ν Q N' B' 80 s 0 y C) (hle : C ≤ L) :
    ChordNorm μ P N B 80 s 0 x L := by
  unfold ChordNorm at h ⊢
  rw [he]
  have hi := hz.comp (measurable_id.sub_const (s * chordSpeed ν Q N' B' 0))
  exact ⟨hi.symm.memLp_snd h.1,(hi.eLpNorm_eq 80).trans_le
    (h.2.trans (ENNReal.ofReal_le_ofReal hle))⟩

def supports (g : ℝ → ℝ) := IsChordSlope g 1 ∧ ∃ p < 1, IsChordSlope g p

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

/-- On a fixed realization use B4's single-site estimate at p = 80
with the bounded scale obtained from the contraction. -/
lemma fixed_right (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) :
    ∃ C : ℝ, 0 < C ∧ (supports (chordSpeed μ P N B) →
      ∀ s : ℝ, 1 ≤ s → ∀ y : ℤ, ChordNorm μ P N B 80 s 0 y (C*s^(1/16:ℝ))) := by
  by_cases h : supports (chordSpeed μ P N B)
  · let v := chordSpeed μ P N B 0
    obtain ⟨D,hD,hk⟩ := (right hμ hc h.1 h.2).2
    have hd := zero_lt_one.trans_le hD
    refine ⟨2*D,by positivity,?_⟩
    intro _ s hs y
    let f := fun ω => chordScore μ N B s 0 y ω - s*v
    let M := scale μ P N B v s s
    have hM : 0 < M := zero_lt_one.trans_le (Boxes.scale_one hs)
    have hz : MemLp f 80 P ∧ (∫ ω, f ω ^ 80 ∂P) ≤ 2*M^80 := by
      simpa only [Nat.cast_ofNat,(show Even 80 by decide).pow_abs] using
        TwoOutputs.flat_power hc (Boxes.sizes hμ hc) hs le_rfl y (p := 80) (by decide) (by norm_num)
    have hb : Bound80 P f ((2*M)^80) := by
      refine ⟨(power_eq hz.1).1,hz.2.trans ?_⟩
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    refine ⟨hz.1,(size_of_power hz.1 (by positivity) hb).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hk s hs)
      (Real.rpow_nonneg (zero_le_one.trans hs) _)) (by norm_num)
  exact ⟨1,one_pos,fun hh => (h hh).elim⟩

/-- Fix one law of the complete record. The constants for this law
therefore precede the arbitrary marked clock space. -/
theorem uniform_right.{w} (μ : Measure Mark) [IsProbabilityMeasure μ] (hμ : 0 < chordClock μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
        supports (chordSpeed μ P N B) → ∀ s : ℝ, 1 ≤ s → ∀ y : ℤ,
          ChordNorm μ P N B 80 s 0 y (C*s^(1/16:ℝ)) := by
  obtain ⟨S,_,Q,_,U,V,hm⟩ := inputs_exist.{0} μ
  obtain ⟨ρ,_,hρ,_⟩ := build_model hm
  obtain ⟨C,hC,h⟩ := fixed_right hμ hρ
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ N B hc hs s h1 y
  have he : chordSpeed μ P N B = chordSpeed μ ρ frames labels := by
    unfold chordSpeed
    rw [velocity_model hc hρ]
  rw [he] at hs
  exact transfer (congrFun he 0) (gain_equiv hc hρ (chordTime μ s) 0 y)
    (h hs s h1 y) le_rfl

end TetrominoDeposition.Sh.ChordEdge.FullMoment
