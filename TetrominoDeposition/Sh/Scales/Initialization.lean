/-
Le Chen. Transfer the square column bound to the preliminary envelope. Book, Chapter
20, using E1–E3 and U2.
-/
module

public import TetrominoDeposition.Sh.Scales.CommonLaw
public import TetrominoDeposition.Sh.Columns
public import TetrominoDeposition.Sh.Scales.HeightBounds
public import TetrominoDeposition.Shells.Selected.DeficitLinear

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Scales

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

private lemma bond_cost (hi : Inputs.{u}) (hn : Clocks P N) (t : Time) :
    let X := anchorScore N t 0
    Integrable (fun ω => |X (-1) ω - X 0 ω|) P ∧
    (∫ ω, |X (-1) ω - X 0 ω| ∂P) ≤ 4 * anchorSpeed P N 0 := by
  intro X
  have hm := (hi.1.2.2.2.2.1 1 ⟨one_pos,le_rfl⟩ Ω P N hn).2.2.1
  let read := fun (A : AnchorField) (i : ℤ) => (A i (initialWindow t)).2 .output 0
  have hid := hm.comp (show Measurable (fun A => |read A 1 - read A 0|) from
    (show Continuous (fun x : ℝ => |x|) from continuous_abs).measurable.comp
      ((read_output 1 (initialWindow t) 0).sub (read_output 0 (initialWindow t) 0)))
  have hd : IdentDistrib (fun ω => |X (-1) ω - X 0 ω|) (fun ω => |X 1 ω - X 0 ω|) P P := by
    simpa only [Function.comp_def,read,reflectField,neg_zero,X,anchorScore,anchorField] using hid
  have he : (fun ω => |X 1 ω - X 0 ω|) =ᵐ[P] fun ω => |anchorBond N t 0 0 ω| := by
    filter_upwards [hi.1.1.2 Ω P N hn] with ω h
    simp only [X,anchorScore,← incoming h.1,initialWindow,zero_mul,sub_zero,
      anchorBond,Speed.grad,xi,zero_add]
  obtain ⟨hb,hb'⟩ := hi.2.2.1.2.2 Ω P N hn t 0
  refine ⟨hd.integrable_iff.mpr (hb.abs.congr he.symm),?_⟩
  rw [hd.integral_eq,integral_congr_ae he]
  simpa using hb'

private lemma column_error (hi : Inputs.{u}) (hn : Clocks P N) (t : Time)
    (hc : Integrable (tiltedColumn N t 0) P) :
    anchorMad P N t 0 ≤ (∫ ω, |tiltedColumn N t 0 ω -
      t * velocity P N (fun _ _ => (10,false)) 0| ∂P) + 8 * anchorSpeed P N 0 := by
  let X := anchorScore N t 0 0
  let Y := tiltedColumn N t 0
  let v := velocity P N (fun _ _ => (10,false)) 0
  have hX : Integrable X P := (flat_two hi.1 hn t).integrable (by norm_num)
  obtain ⟨hb,hb'⟩ := bond_cost hi hn t
  have hY : Integrable (fun ω => |Y ω - (t:ℝ)*v|) P := (hc.sub (integrable_const _)).abs
  have hle : (∫ ω, 2 * |X ω - (t:ℝ)*v/2| ∂P) ≤
      ∫ ω, |Y ω - (t:ℝ)*v| + 2 * |anchorScore N t 0 (-1) ω - X ω| ∂P := by
    refine integral_mono_ae ((hX.sub (integrable_const _)).abs.const_mul 2)
      (hY.add (hb.const_mul 2)) ?_
    filter_upwards [hi.1.1.2 Ω P N hn] with ω h
    have e : Y ω = 2 * max (anchorScore N t 0 (-1) ω) (X ω) := by
      simpa [Y,X,tiltedColumn,anchorScore,scoreFromZero] using
        ((squareConversion _ h.1).2 t 0 0).2
    rw [e]
    have k := abs_le.mp (le_refl |anchorScore N t 0 (-1) ω - X ω|)
    have l := abs_le.mp (le_refl |2 * max (anchorScore N t 0 (-1) ω) (X ω) - (t:ℝ)*v|)
    have m := le_max_right (anchorScore N t 0 (-1) ω) (X ω)
    have p : max (anchorScore N t 0 (-1) ω) (X ω) ≤
        X ω + |anchorScore N t 0 (-1) ω - X ω| :=
      max_le (by linarith) (le_add_of_nonneg_right (abs_nonneg _))
    rw [abs_eq_max_neg,mul_max_of_nonneg _ _ zero_le_two]
    exact max_le (by linarith) (by linarith)
  rw [integral_const_mul,integral_add hY (hb.const_mul 2),integral_const_mul] at hle
  refine (Shells.Selected.deficit_mad hX ((t:ℝ)*v/2)).trans (hle.trans ?_)
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hb' zero_le_two).trans_eq (by ring))

lemma regular_scales (hi : Inputs.{u}) {g : ℝ → ℝ} {L : Time → ℝ}
    {ν : Measure (Profile ℝ)} (hm : Model.{u} g L ν)
    {cap : ℝ} (hc : cap ∈ Ioc (0:ℝ) 1) : ∃ B h, Regular g L B h cap := by
  obtain ⟨S,ms,Q,hq,M,hM⟩ := clock_example.{u}
  obtain ⟨eq,dev⟩ := hm.laws S Q M hM
  obtain ⟨γ,U,C,hγ,_,hu,hC,col⟩ := hi.2.2.2.1
  let K := C + 8 * g 0
  have hk : 0 < K := by unfold K; linarith [hm.speed]
  have hl (r : Time) : 0 ≤ L r := by
    rw [← dev r]
    exact integral_nonneg fun _ => abs_nonneg _
  have hL (r : Time) (hr : 1 ≤ r) : L r ≤ K * Real.sqrt r := by
    obtain ⟨hi',hc'⟩ := col S Q M hM r hr 0 (by simpa using hu.le)
    have h := column_error hi hM r hi'
    rw [eq,dev] at h
    have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    rw [show K = C + 8 * g 0 from rfl,add_mul]
    refine h.trans (add_le_add (hc'.trans ?_) ?_)
    · rw [Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr' (sub_le_self _ hγ.le)) hC.le
    exact le_mul_of_one_le_right (by linarith [hm.speed]) (Real.one_le_sqrt.mpr hr')
  have he := envelope hm.lip hc.1 hl (fun t _ => local_bounded hk.le hL t)
  exact ⟨_,_,hc,he,1+K,by positivity,fun _ ht => height_upper hl hL he ht⟩

end TetrominoDeposition.Sh.Scales
