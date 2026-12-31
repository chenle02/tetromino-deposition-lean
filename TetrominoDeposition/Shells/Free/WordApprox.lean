/-
Le Chen. Strict approximation of the free weight by paths on deterministic cuts. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.WordPad
public import TetrominoDeposition.Shells.Free.WordCuts
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales)
open Interior (certTimes)

variable {S : Scales} {v rate a s : ℝ} {z i j : ℤ} {X : AxisZ} {t : ℝ≥0∞}

private lemma word_margin {p : History} (ht : t < weight S v rate s p) :
    ∃ ε : ℝ, 0 < ε ∧
      t < ENNReal.ofReal (Real.exp (rate * ((p.centered v - v*(2*ε)) / S.B s))) := by
  let f := fun e : ℝ => ENNReal.ofReal (Real.exp (rate * ((p.centered v - v*(2*e)) / S.B s)))
  have hf : Continuous f := ENNReal.continuous_ofReal.comp (by fun_prop)
  have h₀ : t < f 0 := by simpa only [f,weight,mul_zero,sub_zero] using ht
  have hh : ∀ᶠ e in 𝓝[>] (0:ℝ), t < f e :=
    (hf.continuousWithinAt.tendsto.eventually (lt_mem_nhds h₀))
  exact ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and hh).exists

lemma candidate_approx (hx : RegularAxis X) (_hc : Cutting X) (hv : 0 ≤ v)
    (hr : 0 < rate) (hs : 0 < s) (hb : 0 < S.B s) (ht : t < value S v rate a s z i j X) :
    ∃ p, Candidate S a s z i j X p ∧ t < weight S v rate s p := by
  obtain ⟨p,ht⟩ := lt_iSup_iff.mp ht
  obtain ⟨hp,ht⟩ := lt_iSup_iff.mp ht
  obtain ⟨ε,he,hε⟩ := word_margin ht
  obtain ⟨l,hl,u,hu,hlt,h₁,h₂,hd⟩ := word_cuts hs hp.2.1 hp.1.2.2.1 hp.2.2.1 he
  obtain ⟨q,hq,hstart,hend,hw,_⟩ := word_pad hx hp.1 h₁ h₂ hlt
  have hq' : Between S a s z i j X q :=
    ⟨hq.1,(Selected.before_mono hl.1.1).trans_eq hq.2.1.symm,
      hq.2.2.trans_le (Selected.after_mono hu.1.2),hstart.symm ▸ hp.2.2.2.1,
      hend.symm ▸ hp.2.2.2.2⟩
  refine ⟨q,⟨hq',l,hl,u,hu,hlt,hq.2⟩,hε.trans_le (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hb.le) hr.le)))⟩
  have htime : q.duration ≤ p.duration + 2*ε := by
    rw [History.duration,hq.2.1,hq.2.2]
    exact hd
  unfold History.centered
  linarith only [mul_le_mul_of_nonneg_left htime hv,
    show (p.reward : ℝ) ≤ q.reward from Int.cast_le.mpr hw]

end TetrominoDeposition.Shells.Free
