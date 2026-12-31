/-
Le Chen. Combine the two variance regimes and the two width arguments. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PoissonEstimates.Profiles
public import TetrominoDeposition.Ring.PoissonEstimates.Small

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.PoissonEstimates

open Graphical Crossover

private lemma widen {k K a A Z z : ℝ} (h : bounds a A Z z) (hl : k ≤ a)
    (hu : A ≤ K) (hz : 0 ≤ z) : bounds k K Z z :=
  ⟨(mul_le_mul_of_nonneg_right hl hz).trans h.1, h.2.trans (mul_le_mul_of_nonneg_right hu hz)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℕ} [NeZero L] {H : Ω → Surface L}

/-- Early width comes from V − U for small t. Otherwise use the lower
bound on separated columns and W ≤ L. At the match retain both rows. -/
lemma one_table {B : ℝ → ℝ} {T t ε ke Ke kl Kl kw Kw k K : ℝ}
    (hT : 0 < T) (ht : 0 ≤ t) (hA : 0 < B T) (hb : 0 < B t)
    (he : (B T)^2 = (L:ℝ)) (hε : ε ≤ 1)
    (hke : 0 < ke) (hkw : 0 < kw)
    (hle : k ≤ ke/2) (hll : k ≤ kl) (hlw : k ≤ kw)
    (hue : Ke ≤ K) (hul : Kl ≤ K) (huw : Kw ≤ K)
    (hs : Statistics P H)
    (hearly : t ≤ T → (B t)^2 ≤ (L:ℝ) ∧ both P H (B t) ((B t)^2 / Real.sqrt L) ke Ke)
    (hlate : T ≤ t → let z := B T * Real.sqrt (t/T)
      both P H z z kl Kl)
    (hsmall : t ≤ T → t ≤ ε*T → Ke * (B t)^2 ≤ (ke/2) * (L:ℝ))
    (hwide : ε*T ≤ t → bounds kw Kw (∫ ω, widthSq (H ω) ∂P) (L:ℝ)) :
    PoissonEstimates.table P H B T t k K := by
  let X := fun ω => H ω 0
  let Y := mean ∘ H
  have mem : MemLp (fun ω => X ω - ∫ ξ, X ξ ∂P) 4 P ∧
      MemLp (fun ω => Y ω - ∫ ξ, Y ξ ∂P) 4 P := by
    rcases le_total t T with hh|hh
    · exact ⟨(hearly hh).2.1.2.1, (hearly hh).2.2.2.1⟩
    · exact ⟨(hlate hh).1.2.1, (hlate hh).2.2.1⟩
  refine ⟨hs, (hs.2.2.1 0).integrable (by norm_num), hs.2.2.2.1.integrable (by norm_num),
    mem.1, mem.2, ?_, ?_⟩
  · intro h
    obtain ⟨hw,hx,hy⟩ := hearly h
    have hv := hx.2.2.1
    have hu := hy.2.2.1
    rw [mean_scale] at hu
    have hk := hle.trans (half_le_self hke.le)
    have hV := widen hv hk hue (sq_nonneg _)
    refine ⟨⟨?_,?_⟩, hV, widen hu hk hue (by positivity),
      hx.2.2.2.trans (mul_le_mul_of_nonneg_right hue hb.le), ?_⟩
    · rcases le_total t (ε*T) with hh|hh
      · exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans
          (subtract_width (by exact_mod_cast NeZero.pos L : 0 < (L:ℝ)) (sq_nonneg (B t)) hv hu hs.2.2.2.2.2 (hsmall h hh))
      · exact (mul_le_mul_of_nonneg_right hlw (sq_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left hw hkw.le).trans (hwide hh).1)
    · exact (le_add_of_nonneg_right (variance_nonneg Y P)).trans
        (hs.2.2.2.2.2.symm.le.trans hV.2)
    · rw [mul_div_assoc]
      exact hy.2.2.2.trans (mul_le_mul_of_nonneg_right hue (by positivity))
  · intro h
    obtain ⟨hx,hy⟩ := hlate h
    have hw := hwide ((mul_le_of_le_one_left hT.le hε).trans h)
    have hv := hx.2.2.1
    have hu := hy.2.2.1
    have hr := div_nonneg ht hT.le
    rw [late_scale he hr] at hv hu
    have hn := mul_le_mul_of_nonneg_right hul (mul_nonneg hA.le (Real.sqrt_nonneg (t/T)))
    refine ⟨widen hw hlw huw (by positivity), widen hv hll hul (by positivity),
      widen hu hll hul (by positivity), ?_, ?_⟩
    · rw [mul_assoc]
      exact hx.2.2.2.trans hn
    · rw [mul_assoc]
      exact hy.2.2.2.trans hn

end TetrominoDeposition.Ring.PoissonEstimates
