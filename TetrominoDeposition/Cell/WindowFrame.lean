/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RangeCutoff

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {J W η ρ z₀ : ℝ}

lemma window_frame {K ζ : ℝ} (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hX : 2040000 ≤ X) (hK : 1 ≤ K) (hz : 0 < ζ) (hz' : ζ ≤ 1)
    (ht : RangeCutoff v a (periodRatio X) T)
    (hu : Relevant (powers X K ζ) v a b T r)
    (hs : L ∈ Icc (T/periodRatio X) (2*T)) :
    let H := powers X K ζ
    RangeFrame H v a b T (periodRatio X) (base X) r (momentOrder X) L
      (widthScale H v a b T r) (heightScale H v a b L r) := by
  intro H
  have ho := range_order hX hK hz hz'
  have h₀ : 204000 ≤ X := by linarith
  have hb := hu.1
  have hr := hu.2.2.1
  have ha := (abs_nonneg b).trans_lt hb
  obtain ⟨h₁,h₂⟩ := numericalScales X K ζ h₀ hK hz hz' v hv hf a b T hb ht.time ht.tiny r hr
  obtain ⟨h₃,h₄,_,h₅⟩ := h₂ hu
  have hL := (h₁ L hs).1
  have hT : T ∈ Icc (T/periodRatio X) (2*T) :=
    ⟨div_le_self (zero_le_one.trans ht.time) ho.period,by linarith [ht.time]⟩
  have hw (Z : ℝ) (hm : Z ∈ Icc (T/periodRatio X) (2*T)) :
      1 ≤ widthScale H v a b Z r := by
    refine le_trans ((one_le_div ha).mpr ?_) (h₅ Z hm).2.2.1
    exact ht.minSite.trans ((tp_mono ht.time (by norm_num : (480:ℝ) ≤ 499)).trans (h₅ Z hm).1)
  have h₆ := range_ratios hv hf ho.valid hb hr ht.time ho.period hL hs
  have hd : H.δ ≤ 1/10000 := delta_small h₀
  refine ⟨ho,hv,hf,hb,ht.time,hL,hs.2,ht.ceiling,(h₅ L hs).1,
    (scale_solution ho.valid hv hf hb hL hr).2,hw _ hs,h₆.1,h₆.2,hw _ hT,?_,hr,?_,
    ht.period,h₃.trans h₄,ht.tiny,ht.minSite,ht.velocity⟩
  · exact (add_le_add_left (mul_le_mul_of_nonneg_left (h₅ T hT).2.2.2
      (by positivity : 0 ≤ (periodRatio X)^8)) _).trans ht.strip
  refine hu.2.2.2.trans ?_
  exact (Real.rpow_le_rpow_of_exponent_le ht.time
    (by linarith only [hd] : 4*H.δ ≤ 1)).trans_eq (Real.rpow_one _)

end Chord

end TetrominoDeposition.Cell
