/-
Le Chen. T:sh-order, I4a, following SQ1 Q4f. From one terminal output to all prefix
times. Book, Chapter 20. Adapted from Sh/Scales/PathForward.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PathNear

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T p τ : Time} {v B h C c z w D : ℝ}

variable {b r l m : ℝ}

lemma extend_bridge {n : Counts} (hn : good n) (hp : p ≤ T)
    (hr : r + C * D + z * B < flat p 0 (anchorField (3/4) n) - p * v)
    (he : later p (anchorField (3/4) n) ∈
      bridge τ (T-p) w (τ * v - C * D) (((T-p : Time) : ℝ) * v - z * B)) :
    r < flat (T+τ) 0 (anchorField (3/4) n) - ((T+τ : Time) : ℝ) * v := by
  obtain ⟨x,hx,hx'⟩ := mem_iUnion.mp he
  have h₁ := (hit_iff hn p τ 0 x.val _).mp hx
  have e : later τ (later p (anchorField (3/4) n)) = later (p+τ) (anchorField (3/4) n) := by
    funext i w
    simp [later,moveWindow,add_assoc]
  change later τ (later p (anchorField (3/4) n)) ∈ hit (T-p) x.val 0
    (((T-p : Time) : ℝ) * v - z * B) at hx'
  rw [e,hit_iff hn] at hx'
  rw [show p + τ + (T-p) = T+τ by rw [add_right_comm,add_tsub_cancel_of_le hp],
    NNReal.coe_sub hp] at hx'
  have hl := flat_extend hn (le_add_of_nonneg_right bot_le) h₁
  have hu := flat_extend hn (add_le_add hp le_rfl) hx'
  rw [flat_run hn] at hr
  rw [flat_run hn,NNReal.coe_add]
  linarith only [hl,hu,hr]

def gridEvent (G : Finset Time) (i : ℤ) (v r : ℝ) : Set AnchorField :=
  ⋃ p : G, {X | r < flat p.val i X - (p.val : ℝ) * v}

lemma grid_m (G : Finset Time) (i : ℤ) (v r : ℝ) : MeasurableSet (gridEvent G i v r) :=
  MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const ((flat_m _ _).sub measurable_const)

lemma grid_bound (I : AnchorLayer.{u}) (H : Clocks P N)
    (ht : Tails.{u} v T B h C c) (hB : 0 < B) (hh : 0 < h) (hz : 1 ≤ z)
    (hz' : C * Real.exp (-(c * z)) ≤ 1 / 8) (hw : 4 * z * (B / h) ≤ w)
    (hc : Connect.{u} v τ D w C) (G : Finset Time) (hg : ∀ p ∈ G, p ≤ T) (i : ℤ)
    (r : ℝ) :
    P.real (field N ⁻¹' gridEvent G i v (r + C * D + z * B)) ≤
      2 * P.real {ω | r < flat (T+τ) 0 (field N ω) - ((T+τ : Time) : ℝ) * v} := by
  let R := r + C * D + z * B
  let Y (p : G) := fun ω => past p.val (field N ω)
  let Z (p : G) := fun ω => later p.val (field N ω)
  let A (p : G) := {ω | R < flat p.val 0 (field N ω) - (p.val : ℝ) * v}
  let E (p : G) := (bridge τ (T-p.val) w (τ * v - C * D)
    (((T-p.val : Time) : ℝ) * v - z * B))ᶜ
  let J := {ω | r < flat (T+τ) 0 (field N ω) - ((T+τ : Time) : ℝ) * v}
  have hu : P.real (field N ⁻¹' gridEvent G i v R) = P.real (⋃ p, A p) := by
    rw [show field N ⁻¹' gridEvent G i v R =
        (fun ω => shift i (field N ω)) ⁻¹' gridEvent G 0 v R by
          ext ω; simp [gridEvent,flat,shift],eq_law ((fields I H).2.1 i) (grid_m _ _ _ _),
        gridEvent,preimage_iUnion]
    rfl
  have ham (p : G) : NullMeasurableSet (A p) P :=
    ((fields I H).2.1 0).aemeasurable_snd.nullMeasurableSet_preimage
      (s := {X | R < flat p.val 0 X - (p.val : ℝ) * v})
      (measurableSet_lt measurable_const ((flat_m _ _).sub measurable_const))
  have hs : P.real ((⋃ p, A p) ∩ Jᶜ) ≤ 1 / 2 * P.real (⋃ p, A p) := by
    refine scan (Y := fun p : G => Past p.val) (Z := fun _ => AnchorField) Y Z
      (fun p => (fields I H).2.2.2 p.val) A ham ?_ E
      (fun _ => (bridge_m _ _ _ _ _).compl) ?_ ?_
    · intro p q hq
      refine ⟨{X | R < (X 0 ⟨initialWindow q.val,hq⟩).2 .output 0 - (q.val : ℝ) * v},
        measurableSet_lt measurable_const (by fun_prop), rfl⟩
    · intro p
      unfold Z E
      rw [eq_law ((fields I H).2.2.1 p.val) (bridge_m _ _ _ _ _).compl]
      exact bridge_bound I H ht hB hh hz hz' tsub_le_self hw hc
    · intro p
      filter_upwards [(fields I H).1] with ω hn ha hj he
      exact hj (extend_bridge hn (hg _ p.property) ha he)
  have hsub : (⋃ p, A p) ⊆ J ∪ ((⋃ p, A p) ∩ Jᶜ) :=
    fun _ ha => or_iff_not_imp_left.mpr fun hj => ⟨ha,hj⟩
  change P.real (field N ⁻¹' gridEvent G i v R) ≤ 2 * P.real J
  rw [hu]
  linarith only [hs,(measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)]

def grid (T : Time) : Finset Time :=
  (Finset.range (⌈T⌉₊ + 1)).image fun n : ℕ => min (n : Time) T

lemma grid_le (T : Time) : ∀ p ∈ grid T, p ≤ T := by
  intro p hp
  obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hp
  exact min_le_right _ _

lemma forward (v : ℝ) (hv : 0 ≤ v) {n : Counts} (hn : good n) {i : ℤ}
    (he : anchorField (3/4) n ∉ gridEvent (grid T) i v r) (hp : p ≤ T) :
    run (3/4) n full 0 0 p i ≤ (p : ℝ) * v + (r + v) := by
  let q := min (⌈p⌉₊ : Time) T
  have hq : q ∈ grid T := Finset.mem_image.mpr
    ⟨⌈p⌉₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_mono hp)), rfl⟩
  have hpq : p ≤ q := le_min (Nat.le_ceil _) hp
  have hq' : (q : ℝ) ≤ p + 1 := by
    exact_mod_cast (show q ≤ p + 1 from
      (min_le_left _ _).trans (Nat.ceil_lt_add_one (show 0 ≤ p from bot_le)).le)
  have hu : flat q i (anchorField (3/4) n) - (q : ℝ) * v ≤ r := by
    exact le_of_not_gt fun hf => he (mem_iUnion.mpr ⟨⟨q,hq⟩,hf⟩)
  rw [flat_run hn] at hu
  have hl := flat_extend hn hpq (d := 0) (x := i) (y := i)
    (by rw [WithBot.coe_zero]; exact best_self (by constructor <;> norm_num) hn hpq)
  linarith only [hl,hu,mul_le_mul_of_nonneg_right hq' hv]

end TetrominoDeposition.Sh.UprightScales.Path
