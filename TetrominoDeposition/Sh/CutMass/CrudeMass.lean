/- Le Chen. B2–B4, Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Early.Reach
public import TetrominoDeposition.Sh.CutMass.Integrals

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

namespace Polynomial

open Search Vacancy

variable {d : Data} {m : Counts} {R : ℝ} {S : Scales} {C₀ c₀ : ℝ}

lemma weight_le (hx : AnchorVacancyBounds) (hd : d.Allowed S C₀ c₀)
    (hm : good m) (hs : Short d m R) (ht : (d.T : ℝ) ≤ R)
    (hf : Starts d) (o : Cut) (ho : o.1 ∈ Ioo 0 (d.T : ℝ))
    (hw : 0 < d.weight m o) :
    d.weight m o ≤ 10^6 * R^2 ∧ |(o.2 : ℝ)| ≤ 201*R := by
  have h1 := (hd.1.trans hd.2.1).trans ht
  obtain ⟨ha,hb⟩ := faces d o.1 true
  have he : atAge m d.T d.A d.right o.1 =
      rows m d.T d.A d.right (atLayer d o.1 true) := by
    rw [atAge,face_eq d ho.1]
  have h := hx m hm d.T (horizon hd) d.A d.right (separated hd) o ho
  dsimp only at h
  rw [he] at h
  obtain ⟨u,_,hu,_⟩ := (h.2.2.2.2 hw).1
  have hz := short_reached hm hs ht hf ha o.2 (.inl (by rw [hu]; exact WithBot.coe_ne_bot))
  refine ⟨?_, hz⟩
  let U := rows m d.T d.A d.right (atLayer d o.1 true)
  have hh (j : ℤ) (hj : |(j:ℝ)| ≤ 205*R) : height U j ∈ Icc 0 (200*R) := by
    obtain ⟨v,hv,hmx⟩ := cont_max hm hb j
    have hj' : height U j = v := WithBot.coe_eq_coe.mp ((h.1.2.1 j).symm.trans hv)
    obtain ⟨p,hp,hj₀,rfl⟩ := hmx.1
    rw [hj']
    exact ⟨Nat.cast_nonneg _,(short_pay hm hs ha hb hp (by rwa [hj₀])).le⟩
  obtain ⟨i,hi,hi'⟩ := h.1.2.2.1.1
  have hi₁ : |(i:ℝ) - o.2| ≤ 2 := by exact_mod_cast hi
  have hi₂ : |(i:ℝ)| ≤ 205*R := by
    rw [abs_le] at hz hi₁ ⊢
    constructor <;> linarith
  have hi₃ := hh i hi₂
  have hz₃ := hh o.2 (by linarith)
  have hl : |height U i - height U o.2| ≤ 200*R := by
    rw [abs_le]
    constructor <;> linarith [hi₃.1,hi₃.2,hz₃.1,hz₃.2]
  change localVariation U o.2 - 2 = |height U i - height U o.2| at hi'
  have hl' : localVariation U o.2 ^ 2 ≤ (202*R)^2 := by
    apply pow_le_pow_left₀
    · linarith [abs_nonneg (height U i - height U o.2)]
    · linarith
  have hy : Y m d.T d.A d.right o ≤ 2 := by unfold Y; split_ifs <;> norm_num
  unfold Data.weight
  have hx' : X m d.T d.A d.right o ≤ 16 * localVariation U o.2 ^ 2 := h.2.2.1
  nlinarith [one_le_pow₀ h1 (n := 2)]

lemma mass_le (hx : AnchorVacancyBounds) (hd : d.Allowed S C₀ c₀)
    (hm : good m) (hs : Short d m R) (ht : (d.T : ℝ) ≤ R) (hf : Starts d) :
    ‖d.mass m univ‖ ≤ 10^9 * R^4 := by
  have h1 := (hd.1.trans hd.2.1).trans ht
  have hr : 0 ≤ R := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _ _ _),Data.mass,Measure.restrict_univ]
  by_cases hi : Integrable (d.weight m) (cuts 1 d.T)
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (weight_nonneg d m)) hi.aestronglyMeasurable]
    have h := cuts_bounded (α := 1) (N := d.T) (f := fun o => ENNReal.ofReal (d.weight m o))
      (c := ENNReal.ofReal (10^6*R^2)) (r := 201*R) (by positivity) (by
        filter_upwards [fresh hm d] with o ho
        intro hw
        have hb := weight_le hx hd hm hs ht hf o ho.1 (ENNReal.ofReal_ne_zero_iff.mp hw)
        exact ⟨ENNReal.ofReal_le_ofReal hb.1,hb.2⟩)
    refine (ENNReal.toReal_mono (by finiteness) h).trans ?_
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (10:ℝ)^6*R^2),
      ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal (show 0 ≤ (d.T:ℝ) from d.T.2),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*(201*R)+1),one_mul]
    calc
      _ ≤ 10^6 * R^2 * (R * (403*R)) := by gcongr; linarith
      _ ≤ 10^9 * R^4 := by nlinarith [show 0 ≤ R^4 by positivity]
  · rw [integral_undef hi]
    positivity

end Polynomial

end TetrominoDeposition.Sh.Cuts.Parts
