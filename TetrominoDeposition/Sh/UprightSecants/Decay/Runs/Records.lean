/- Le Chen. I4b, following SQ1 Q5d (b). The profile and scale estimates needed on a run.
Adapted from Sh/Decay/Runs/Records.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.Runs.Energy
public import TetrominoDeposition.Graphical.Inputs

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.Dyadic

open Graphical Ages.Diagram

variable {L B h : Time → ℝ} {ν : Measure (Profile ℝ)} {T : ℕ → Time}
  {t : Time} {δ b : ℝ} {n : ℕ}

/-- We only use spatial invariance and the first moment at each site.
The bound on the envelope at earlier times is used to make the ages diverge. -/
structure Data (B h : Time → ℝ) (ν : Measure (Profile ℝ)) where
  pinned : Pinned ν
  D : ℝ
  hD : 0 < D
  B_one : ∀ {t : Time}, 1 ≤ t → 1 ≤ B t
  H_pos : ∀ {t : Time}, 1 ≤ t → 0 < h t
  H_le : ∀ {t : Time}, 1 ≤ t → h t ≤ 1
  mono : ∀ {t s : Time}, 1 ≤ t → t ≤ s → B t ≤ B s
  past : ∀ {t : Time}, 1 ≤ t → ∀ i : ℤ, (∫ p, |p i| ∂ν) ≤ D * (B t + |(i:ℝ)| * h t)

lemma of_scales.{u} {g : ℝ → ℝ} {cap : ℝ} (hs : Scaled.{u} g L ν cap B h) :
    Nonempty (Data B h ν) := by
  obtain ⟨_,ha,_,_,hc,_,D,_,_,hD,_,_,henv,hR,_,h₁⟩ := hs
  obtain ⟨Ω,m,P,hP,N,_,hN⟩ := inputs_exist.{u} (Measure.dirac ((0,false) : Mark))
  refine ⟨⟨⟨ha.1,ha.2.1,ha.2.2.2.1,ha.2.2.1⟩,D,hD,fun {_} ht => (henv _ ht).1,
    fun {_} ht => (henv _ ht).2.1,fun {_} ht => (henv _ ht).2.2.2.1.1.2.trans hc.2,
    ?_,fun {t} ht => ((h₁ Ω P N hN.1).2 t ht).1⟩⟩
  intro t s ht hts
  have ht' : (0:ℝ) < t := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ht)
  have hB := zero_lt_one.trans_le (henv _ ht).1
  have he := (hR t s ht hts).1
  have hr : 1 ≤ (s:ℝ) / t := (one_le_div ht').mpr (by exact_mod_cast hts)
  exact (one_le_div hB).mp ((Real.one_le_rpow hr (by norm_num)).trans he)

namespace Data

variable (G : Data B h ν)
include G

lemma B_pos (ht : 1 ≤ t) : 0 < B t := zero_lt_one.trans_le (G.B_one ht)

lemma W_one (ht : 1 ≤ t) : 1 ≤ Upright.Scale.reach B h t :=
  (one_le_div (G.H_pos ht)).mpr ((G.H_le ht).trans (G.B_one ht))

lemma W_pos (ht : 1 ≤ t) : 0 < Upright.Scale.reach B h t := zero_lt_one.trans_le (G.W_one ht)

lemma WH (ht : 1 ≤ t) : Upright.Scale.reach B h t * h t = B t :=
  div_mul_cancel₀ _ (G.H_pos ht).ne'

end Data

end TetrominoDeposition.Sh.UprightSecants.Decay.Dyadic
