/-
Le Chen. T:sh-order, I12c. Integrate the two gains on their common interval. Book,
Chapter 20. The indicator comparison follows price_le in Exchange/WitnessPrice.lean.
-/
module

public import TetrominoDeposition.Sh.Witness.Gains

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Witness

open Graphical Shells
open Anchor (pre)
open Bar (edgeMarks pval hMax)
open Ages.Insert (addRing)

universe u

variable {n : Counts} {r H s t : Time} {l : Ordered.Offers} {x y z i : ℤ}
  {d : Datum} {a b j K R L : ℝ}

lemma price_bound (P : PriceUnits) (hq : d.Quiet) (hR : 0 ≤ R) (hn : Near d R) :
    d.data.X d.o.2 ≤ 4*(R+1)^2 := by
  let I := Icc (d.A-d.B-(R+1)) (d.A-d.B+(R+1))
  let f := I.indicator fun _ => 2*(R+1)
  have hi : Integrable f :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have h0 (x : ℝ) : 0 ≤ f x := indicator_nonneg (fun _ _ => by positivity) x
  have hle (b : ℝ) (hb : b ∈ d.data.prices d.o.2) :
      d.data.density d.o.2 b ≤ f b := by
    by_cases hv : 0 < d.data.density d.o.2 b
    · obtain ⟨c,hc⟩ := some_gain hv
      have hh := abs_le.mp (show |d.A-(d.B+b)| ≤ R+1 from
        by linarith only [hc,(diff_bounds hq hn hb c).2])
      have he : b ∈ I := ⟨by linarith,by linarith⟩
      unfold f
      rw [indicator_of_mem he,gains,two_mul]
      exact add_le_add (max_le (diff_bounds hq hn hb false).1 (by positivity))
        (max_le (diff_bounds hq hn hb true).1 (by positivity))
    exact (le_of_not_gt hv).trans (h0 b)
  calc
    d.data.X d.o.2 ≤ ∫ b in d.data.prices d.o.2, f b := by
      unfold CutData.X
      by_cases hm : IntegrableOn (d.data.density d.o.2) (d.data.prices d.o.2)
      · exact integral_mono_ae hm hi.integrableOn
          ((ae_restrict_iff' (measurable_prices P hq)).mpr (.of_forall hle))
      rw [integral_undef hm]
      exact integral_nonneg h0
    _ ≤ ∫ b, f b := setIntegral_le_integral hi (.of_forall h0)
    _ = _ := by
      unfold f I
      rw [integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc_of_le (by linarith),
        smul_eq_mul]
      ring

lemma price_weak (P : PriceUnits) (hq : d.Quiet) (hR : 0 ≤ R) (hn : Near d R)
    {v : ℝ} (hv : 1 ≤ v) : d.data.X d.o.2 ≤ 16*(v+R)^2 := by
  refine (price_bound P hq hR hn).trans ?_
  have h : (R+1)^2 ≤ (v+R)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  linarith only [h,sq_nonneg (R+1)]

end TetrominoDeposition.Sh.Upright.Witness
