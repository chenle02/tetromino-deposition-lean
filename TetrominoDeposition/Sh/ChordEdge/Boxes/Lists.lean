/-
Le Chen. P:sh-chord B1. A common list bound for all chains with controlled travel. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Field
public import TetrominoDeposition.Sh.ChordEdge.Boxes.Indices

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

open Link.MarkReplace
open Edge (row rev maxSum listOf signedBall listConst)

variable {μ : Measure Mark} {Q : Measure Film} [IsProbabilityMeasure Q]
  {f : Film} {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time} {x y z q : ℤ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {B : Ω → Marks} {g : Ω → Film}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

variable {F : ℤ → ℤ → ℝ} {φ : ℝ → ℝ} {m : ℕ}

def cost (D : ℝ) := 32 * (1 + 12 * listConst (budget D))

lemma cost_pos (D : ℝ) : 0 < cost D := by
  unfold cost
  have := Edge.listConst_nonneg (budget D)
  positivity

/-- The exact passage dominates every reward of an actual route. -/
lemma read_dominates (hf : readyFilm f) (hF : ∀ i, Monotone (F i)) (s : Time)
    (hy : y ∈ Icc z (z + (m : ℤ)))
    (hq : q ∈ weightsAt (frames f) (labels f) s (s+t) x y) :
    F (x-y) q ≤ read t m 0 F z (excerpt s t f) := by
  have hu := best_weight hf.1 le_self_add hq
  obtain ⟨d,hd,_⟩ := optimal_weight hf.1 le_self_add
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hu))
  rw [hd,WithBot.coe_le_coe] at hu
  exact (hF _ hu).trans ((read_options hf s).2 (.inr ⟨y,hy,x,d,hd,rfl⟩))

def cells (g : Ω → Film) (t : Time) (r : ℝ) (k : ℕ) (F : ℤ → ℤ → ℝ) (φ : ℝ → ℝ) :=
  rowOf g t k (fun _ j f => φ (read t ⌊r⌋₊ 0 F (start r j) f))

lemma list_dominates (hf : readyFilm f) (hF : ∀ i, Monotone (F i)) (hφ : Monotone φ)
    (hr : 1 ≤ r) {x q : ℕ → ℤ} (hx : Chain (frames f) (labels f) t k x q)
    (hd : travel r k x ≤ D * k) :
    ∑ j ∈ Finset.range k, φ (F (x j - x (j+1)) (q j)) ≤
      maxSum (cells id t r k F φ) k (budget D * k) f := by
  obtain ⟨s,hs,hy⟩ := indices hr hx.1 hd
  rw [← Finset.sum_range_reflect]
  refine le_trans ?_ (Finset.le_sup'
    (fun s => ∑ i ∈ Finset.range k, cells id t r k F φ i (listOf s i) f) hs)
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hq := hx.2 (k-1-i) (by omega)
  have ht : cut t (k-1-i+1) = cut t (k-1-i) + t := Edge.cut_succ' t _
  rw [ht] at hq
  have hy' := hy i hi'.le
  rw [show k-i = k-1-i+1 by omega] at hy'
  simp only [cells,rowOf,rev,ite_eq_left hi',id_eq]
  exact hφ (read_dominates hf hF _ hy' hq)

/-- This conclusion refers to all actual chains, including nonmaximizing ones. -/
def controls (n : Counts) (d : Marks) (t : Time) (r D : ℝ) (k : ℕ)
    (F : ℤ → ℤ → ℝ) (φ : ℝ → ℝ) (a : ℝ) :=
  ∀ x q, Chain n d t k x q → travel r k x ≤ D * k →
    ∑ j ∈ Finset.range k, φ (F (x j - x (j+1)) (q j)) ≤ a * k

omit [IsProbabilityMeasure μ] in
theorem list_control (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    (he : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω)) (hr : 1 ≤ r) (D : ℝ) (hk : 1 ≤ k)
    (hF : ∀ i, Monotone (F i)) (hφ : Monotone φ) (h0 : ∀ x, 0 ≤ φ x)
    (hm : Measurable φ) {d : ℕ} (hd : 2 ≤ d) (hb : 0 < b)
    (ht : ∀ u : ℝ, 0 < u → P {ω | u < φ (field g t ⌊r⌋₊ 0 F 0 ω)} ≤
      ENNReal.ofReal ((b/u)^(2*d))) :
    AtLeast P (31/32) fun ω => controls (N ω) (B ω) t r D k F φ (cost D * b) := by
  let H := fun (_ : ℕ) (j : ℤ) (f : Film) => φ (read t ⌊r⌋₊ 0 F (start r j) f)
  let Z := cells g t r k F φ
  have hH (i j) : Measurable (H i j) := hm.comp (read_meas _ _ _ _ _)
  have hmZ : ∀ i j, Measurable (Z i j) := rowOf_meas hg.measurable t k hH
  have hi : iIndepFun (row Z) P := rowOf_indep hc hg t k hH
  have htZ (u : ℝ) (hu : 0 < u) (i j) :
      P {ω | u < Z i j ω} ≤ ENNReal.ofReal ((b/u)^(2*d)) := by
    have hl := (read_law (t:=t) (m:=⌊r⌋₊) (a:=0) (F:=F) hc hg
      (rev k i) (start r j) 0).comp hm
    exact (hl.measure_mem_eq (measurableSet_Ioi (a:=u))).trans_le (ht u hu)
  have hc0 := cost_pos D
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hp : 0 < cost D * b * k := by positivity
  have hu := Edge.maxSum_markov hi hmZ (fun _ _ _ => h0 _) hd hb htZ
    (le_refl (budget D * k)) hp
  refine AtLeast.of_outer (S := {ω | cost D * b * k < maxSum Z k (budget D * k) ω})
    (hu.trans ?_) ?_
  · rw [div_le_iff₀ hp, cost]
    exact le_of_eq (by ring)
  · filter_upwards [on_model hc hg he] with ω hω
    intro h x q hx htravel
    rw [← hω.2.1,← hω.2.2] at hx
    exact (list_dominates hω.1 hF hφ hr hx htravel).trans (le_of_not_gt h)

end TetrominoDeposition.Sh.ChordEdge.Boxes
