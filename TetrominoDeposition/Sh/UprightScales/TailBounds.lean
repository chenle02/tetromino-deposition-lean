/-
Le Chen. I4a, following SQ1 Q4. Local moment bounds from the two terminal tails. Adapted
from Sh/Scales/TailBounds.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.FlatPacking
public import TetrominoDeposition.Ages.TailMoment
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

namespace Packing

open Ages.Diagram (tail_moments tailMomentConstant)

variable {v B l C c : ℝ} {T p : Time}

/-- Use stationarity to put the flat interval at the terminal end. A maximizing
start witnesses the singleton suffix event, whose extra penalty is nonnegative. -/
lemma upper_flat (q : AnchorLayer.{u}) (hn : Clocks P N) (ht : Tails.{u} v T B l C c)
    (hl : 0 < l) (hB : 0 < B) (hp : p ≤ T) (z : ℝ) (hz : 1 ≤ z) :
    P.real {ω | z*B + (p : ℝ)*v < Upright.field N p 0 0 ω} ≤ C * Real.exp (-(c*z)) := by
  let w := moveWindow (T-p) (initialWindow p)
  let Y := fun ω => score (3/4) (N ω) full 0 w .output 0
  have hd : IdentDistrib Y (Upright.field N p 0 0) P P :=
    ((q.2.2.2.2.1 (3/4) (by constructor <;> norm_num) Ω P N hn).2.1 (T-p)).comp
      (read_output 0 (initialWindow p) 0)
  have hw : w.val.1 = T-p := add_zero _
  have hw' : w.val.2 = T := tsub_add_cancel_of_le hp
  have he := hd.measure_mem_eq (s := Ioi (z*B + (p:ℝ)*v)) measurableSet_Ioi
  change (P ((Upright.field N p 0 0) ⁻¹' Ioi (z*B + (p:ℝ)*v))).toReal ≤ _
  rw [← he]
  refine le_trans ?_ ((ht Ω P N hn z hz).1 {0} ?_)
  · refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [q.1.2 Ω P N hn] with ω h
    intro hω
    change z*B + (p:ℝ)*v < score (3/4) (N ω) full 0 w .output 0 at hω
    obtain ⟨i,a,ha,eq⟩ :=
      ((scoreMaxima (3/4) (by constructor <;> norm_num) (N ω) h.1 full 0 w 0).2 h.2 .output).1.1
    simp only [EndFixed.start,EndFixed.finish,zero_add,hw,hw'] at ha
    simp only [zero_mul,add_zero] at eq
    refine ⟨p,hp,0,rfl,i,a,ha,?_⟩
    exact lt_add_of_lt_of_nonneg (by linarith only [hω,eq]) (by positivity)
  · rintro i (rfl : i = 0) j (rfl : j = 0)
    simp [div_nonneg hB.le hl.le]

lemma abs_flat (q : AnchorLayer.{u}) (hn : Clocks P N) (ht : Tails.{u} v T B l C c)
    (hl : 0 < l) (hB : 0 < B) (hp : p ≤ T) (z : ℝ) (hz : 1 ≤ z) :
    P.real {ω | z*B < |Upright.field N p 0 0 ω - (p:ℝ)*v|} ≤ 2*C * Real.exp (-c*z) := by
  have hu := upper_flat q hn ht hl hB hp z hz
  have hd := (ht Ω P N hn z hz).2 p hp
  rw [neg_mul,mul_assoc,two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hu hd))
  intro ω hω
  change z*B < |Upright.field N p 0 0 ω - (p:ℝ)*v| at hω
  rcases lt_abs.mp hω with h|h
  · left
    exact lt_sub_iff_add_lt.mp h
  · right
    show z*B < (p:ℝ)*v - Upright.field N p 0 0 ω
    linarith

lemma moment_bounds (q : AnchorLayer.{u}) (hn : Clocks P N) (ht : Tails.{u} v T B l C c)
    (hc : 0 < c) (hl : 0 < l) (hB : 0 < B) {r : ℝ} (hr : 0 ≤ r) (hp : r.toNNReal ≤ T) :
    (∫ ω, loss v N r ω ∂P) ≤ tailMomentConstant c (2*C) * B ∧
    Var[F N r; P] ≤ (tailMomentConstant c (2*C) * B)^2 := by
  have hX : AEStronglyMeasurable (F N r) P := (flat_two q hn _).aestronglyMeasurable
  have hY : AEStronglyMeasurable (fun ω => F N r ω - r*v) P :=
    hX.sub aestronglyMeasurable_const
  have hf : AEMeasurable (fun ω => |F N r ω - r*v|) P := by
    simpa only [Real.norm_eq_abs] using hY.norm.aemeasurable
  obtain ⟨hi,_,h₁,h₂⟩ := tail_moments (C := 2*C) hf
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) hc hB
    (fun z hz => by simpa only [F,Real.coe_toNNReal _ hr] using abs_flat q hn ht hl hB hp z hz)
  constructor
  · refine (integral_mono (flat_shortfall_integrable v q hn r) hi ?_).trans h₁
    intro ω
    exact max_le ((le_abs_self _).trans_eq (abs_sub_comm _ _)) (abs_nonneg _)
  · rw [← variance_sub_const hX (r*v)]
    simp only [sq_abs] at h₂
    exact (variance_le_expectation_sq hY).trans h₂

end Packing

end TetrominoDeposition.Sh.UprightScales
