/-
Le Chen. I4a, following SQ1 Q4c. Reading a connection and transporting it along the line.
Adapted for the anchor field from this project's Ages modules, SteerPass and SteerJoin.
Adapted from Sh/Scales/SteerPass.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.ChoicePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe v

namespace Diagram

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

open Cell

def success (X : Diagram Ω) (a p u B : ℝ) (x y : ℤ) : Set Ω :=
  {ω | ∃ q, X.HasScore a p u x y ω q ∧ p*X.speed u-B ≤ q}

def failure (X : Diagram Ω) (a p u B : ℝ) (x y : ℤ) := (X.success a p u B x y)ᶜ

variable {a p u B : ℝ}

lemma success_reads (h : LineInput.{v}) (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (u B : ℝ) (x y : ℤ) : X.Reads (X.past (a+p)) (X.success a p u B x y) :=
  (X.past_sees h ha hp le_rfl).test hk ha hp u x y _

lemma failure_prob (h : LineInput.{v}) (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (u B : ℝ) (x y : ℤ) : X.law.real (X.failure a p u B x y) =
      1-X.law.real (X.success a p u B x y) :=
  probReal_compl_eq_one_sub₀ ((success_reads h hk ha hp u B x y).nullSet (X.clock_cut h _).1)

lemma success_check {ω : Ω} (hn : good (X.N ω)) (a p u B : ℝ) (x y : ℤ) :
    ω ∈ X.success a p u B x y ↔
      let k := pairValue (3/4) (X.N ω) (X.slab a p) x y
      0 ≤ k ∧ p*X.speed u-B ≤ k+u*((x:ℝ)-y) := by
  unfold success HasScore slabWeight pairValue
  simp only [mem_ofPred_eq]
  cases h : best (3/4) (X.N ω) full (X.slab a p).val.1 (X.slab a p).val.2 x y with
  | bot => simp
  | coe k =>
    obtain ⟨cs,_,he⟩ := ((best_coe hn (X.slab a p).property).mp h).1
    have hk : 0 ≤ k := by rw [he,reward]; linarith only [Nat.cast_nonneg (α := ℝ) cs.length, Nat.cast_nonneg (α := ℝ) (cs.count 0)]
    simp [hk]

lemma failure_law (h : LineInput.{v}) (hk : X.KernelInput) (p u B : ℝ) (x y : ℤ) :
    X.law.real (X.failure 0 p u B x y) = X.law.real (X.failure 0 p u B (x-y) 0) := by
  let q := X.slab 0 p
  let f := fun Z : AnchorField => (Z 0 q).1 (x-y)
  have hf : Measurable f := measurable_id.eval.eval.fst.eval
  let E := {Z : AnchorField | ¬(0 ≤ f Z ∧ p*X.speed u-B ≤ f Z+u*((x:ℝ)-y))}
  have me : MeasurableSet E := ((measurableSet_le measurable_const hf).inter
    (measurableSet_le measurable_const (hf.add measurable_const))).compl
  have hd := (h.1.2.2.2.2.1 (3/4) (by constructor <;> norm_num) Ω X.law X.N X.clocks).1 y
  apply congrArg ENNReal.toReal
  refine Eq.trans (measure_congr ?_) ((hd.measure_mem_eq me).trans (measure_congr ?_))
  · filter_upwards [hk.1] with ω hω
    simp only [failure,mem_compl_iff,success_check hω.1,mem_preimage,E,mem_ofPred_eq,f,
      shift,anchorField,q,zero_add,add_sub_cancel]
  · filter_upwards [hk.1] with ω hω
    simp only [failure,mem_compl_iff,success_check hω.1,mem_preimage,E,mem_ofPred_eq,f,
      anchorField,q,zero_add,Int.cast_sub,Int.cast_zero,sub_zero]

lemma fail_iff {ω : Ω} (r : Time) (B : ℝ) (x : ℤ) :
    ω ∈ X.failure 0 r 0 B x 0 ↔
      best (3/4) (X.N ω) full 0 r x 0 < ↑((r:ℝ)*X.speed 0 - B) := by
  simp only [failure,mem_compl_iff,success,mem_ofPred_eq,HasScore,slabWeight,X.slab_zero,
    physical,Real.toNNReal_coe,initialWindow,zero_mul,add_zero]
  cases best (3/4) (X.N ω) full 0 r x 0 <;> simp [lt_sub_iff_add_lt]

variable {a p u B D q R s C : ℝ} {x y z : ℤ}

lemma success_join {ω : Ω} (h₁ : ω ∈ X.success 0 a u B x y)
    (h₂ : ω ∈ X.success a p u D y z) (hn : good (X.N ω)) (ha : 0 ≤ a) (hp : 0 ≤ p) :
    ω ∈ X.success 0 (a+p) u (B+D) x z := by
  obtain ⟨b,hb,hb'⟩ := h₁
  obtain ⟨d,hd,hd'⟩ := h₂
  have hd₁ : X.HasScore (0+a) p u y z ω d := by rwa [zero_add]
  obtain ⟨q,hq,hq'⟩ := hb.join hd₁ hn le_rfl ha hp
  exact ⟨q,hq,by linarith only [hb',hd',hq']⟩

end Diagram

end TetrominoDeposition.Sh.UprightScales.Path
