/-
Le Chen. I8c. Uniform increment moments at every site and square oscillation. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPriceSumTarget
public import TetrominoDeposition.Sh.Bar
public import TetrominoDeposition.Sh.AnchorProof
public import TetrominoDeposition.Gaussian.FlatMixed.PriceSum
public import TetrominoDeposition.Cell.SpatialOscillationClosure
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Price

open Graphical Upright Gaussian

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {t : Time}

def height (N : Ω → Counts) (t : Time) (ω : Ω) : Profile ℝ :=
  fun i => Cell.scoreFromZero N (fun _ => Bar.edgeMarks) .output 0 i t ω / 4

lemma height_eq (hn : Clocks P N) (t : Time) :
    ∀ᵐ ω ∂P, ∀ i, height N t ω i = field N t 0 i ω := by
  filter_upwards [anchorLayer.{u}.1.2 Ω P N hn] with ω hω i
  have he := (barConversion.2 _ hω.1).2.2.2 hω.2 i (Cell.initialWindow t) .output 0
  rw [mul_zero] at he
  exact he.symm

lemma height_int (hn : Clocks P N) (t : Time) (i : ℤ) :
    Integrable (fun ω => height N t ω i) P := by
  obtain ⟨_,_,hb⟩ := anchorLayer.{u}.2.2.2.1.1 1 (span (Cell.initialWindow t))
  have hi : MemLp (field N t 0 i) 1 P := by
    change MemLp (fun ω => score (3/4) (N ω) full i (Cell.initialWindow t) .output 0) 1 P
    simpa only [ENNReal.coe_one] using ((hb (3/4) (by constructor <;> norm_num) Ω P N hn
      (Cell.initialWindow t) le_rfl).1 i .output 0).1
  exact (hi.integrable le_rfl).congr ((height_eq hn t).mono fun _ he => (he i).symm)

lemma translated (hn : Clocks P N) (t : Time) (y z : ℤ) :
    IdentDistrib (fun ω => (field N t 0 (y+z) ω, field N t 0 z ω))
      (fun ω => (field N t 0 y ω, field N t 0 0 ω)) P P := by
  let R (F : AnchorField) :=
    ((F y (Cell.initialWindow t)).2 .output 0, (F 0 (Cell.initialWindow t)).2 .output 0)
  have hR : Measurable R := by unfold R; fun_prop
  have h := ((anchorLayer.{u}.2.2.2.2.1 (3/4) (by constructor <;> norm_num)
    Ω P N hn).1 z).comp hR
  simpa only [Function.comp_def,R,shift,zero_add,anchorField,field] using h

lemma height_mean (hn : Clocks P N) (t : Time) (i : ℤ) :
    (∫ ω, height N t ω i ∂P) = ∫ ω, height N t ω 0 ∂P := by
  rw [integral_congr_ae ((height_eq hn t).mono fun _ e => e i),
    integral_congr_ae ((height_eq hn t).mono fun _ e => e 0)]
  exact ((translated hn t 0 i).comp measurable_snd).integral_eq

omit [IsProbabilityMeasure P] in
lemma moment_bound {X : Ω → ℝ} {q K a : ℝ} (hq : 1 ≤ q) (hK : 0 < K) (ha : 0 ≤ a)
    (hi : MemLp X (ENNReal.ofReal q) P) (hb : lpNorm X (ENNReal.ofReal q) P ≤ K * a) :
    Endgame.Moment P X q (K ^ q) a := by
  have hp := zero_lt_one.trans_le hq
  have hn : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have h := (integrable_norm_rpow_iff hi.aestronglyMeasurable hn ENNReal.ofReal_ne_top).2 hi
  rw [lpNorm_eq_integral_norm_rpow_toReal hn ENNReal.ofReal_ne_top hi.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le] at hb
  simp only [Real.norm_eq_abs,ENNReal.toReal_ofReal hp.le] at h hb
  refine ⟨hi.aemeasurable,h,?_⟩
  have hn' : 0 ≤ ∫ ω, |X ω| ^ q ∂P :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hn' _) hb hp.le
  rwa [Real.rpow_inv_rpow hn' hp.ne',Real.mul_rpow hK.le ha] at hpow

/-- Translate the pair before taking the moment. -/
lemma moments (hf : FlatMoments.{u}) :
    ∃ K : ℕ → ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N →
        ∀ t : Time, 0 < t → Cell.SpatialMoments P (height N t) K := by
  have hex (p : ℕ) : ∃ D : ℝ, 4 ≤ p → ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N → ∀ t : Time, 0 < t →
      ∀ y : ℤ, ∀ m : ℕ, 1 ≤ m → Endgame.Moment P
        (fun ω => height N t ω (y+m) - height N t ω y) p D (Real.sqrt m) := by
    by_cases hp : 4 ≤ p
    · have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
      obtain ⟨K,hK,h⟩ := hf p hp'
      refine ⟨K ^ (p:ℝ),?_⟩
      intro _ S _ Q _ M hn r hr y m hm
      obtain ⟨hi,hb⟩ := h S Q M hn r hr m hm
      obtain ⟨_,hint,hle⟩ := moment_bound hp' hK (Real.sqrt_nonneg _) hi hb
      let X (ω : S) := height M r ω (y+m) - height M r ω y
      let Y (ω : S) := field M r 0 m ω - field M r 0 0 ω
      have hd : IdentDistrib X Y Q Q := by
        have hXY := (translated hn r m y).comp
          (show Measurable (fun a : ℝ × ℝ => a.1 - a.2) by fun_prop)
        refine (IdentDistrib.of_ae_eq hXY.aemeasurable_fst (g := X) ?_).symm.trans hXY
        filter_upwards [height_eq hn r] with ω e
        simp only [X,Function.comp_apply,e,add_comm y]
      have hd' := hd.comp (show Measurable (fun v : ℝ => |v| ^ (p:ℝ)) by fun_prop)
      exact ⟨hd.aemeasurable_fst,hd'.integrable_iff.mpr hint,hd'.integral_eq.trans_le hle⟩
    exact ⟨0,fun hp' => (hp hp').elim⟩
  choose K hK using hex
  exact ⟨K,fun S _ Q _ M hn r hr p hp => hK p hp S Q M hn r hr⟩

/-- The oscillation at order two, using the dyadic estimate in SpatialOscillation. -/
lemma oscillation (K : ℕ → ℝ) : ∃ C : ℝ, 0 < C ∧ FlatProof.OscSq.{u} K C := by
  obtain ⟨C,hC,h⟩ := Cell.spatialOscillation.{u}.1 K 2 (by norm_num)
  refine ⟨C,hC,?_,?_⟩
  · intro S _ Q _ X hx n y hn
    simpa only [Real.rpow_two,sq_abs] using (h S Q X hx n hn y).2.1
  · intro S _ Q _ X hx n y hn
    simpa only [Real.rpow_two,sq_abs,Real.sq_sqrt (Nat.cast_nonneg n)] using
      (h S Q X hx n hn y).2.2

end TetrominoDeposition.Sh.UprightSpatial.Price
