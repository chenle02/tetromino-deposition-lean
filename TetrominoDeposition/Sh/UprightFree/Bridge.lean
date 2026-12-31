/-
Le Chen. T:sh-order, I11b, P:sh-bar-count A2. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightFree.Grid
public import TetrominoDeposition.Sh.UprightFree.Distance
public import TetrominoDeposition.Sh.UprightFree.Restart

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.A2

open Graphical Shells Shells.Variables

open Cell (elapsed)

universe u

/-- A single slab test, on fresh counts, works for all cuts and all
sites in the first bin. Its start at time zero is deterministic. -/
def Return (S : Scales) (v L s : ℝ) (z i : ℤ) (n : Counts) : Prop :=
  ∀ d : Time, s ≤ (d:ℝ) → (d:ℝ) ≤ 2*s → ∀ x ∈ Free.bin S s z i,
    connect v n (Anchor.pre d) (Anchor.pre 0) (Free.anchor S s z i) x (L * S.B s)

lemma bridges {S : Scales} {v : ℝ} (hc : OneScale.{u} v S) :
    ∃ L s₀ : ℝ, S.t₀ ≤ s₀ ∧ ∀ s, s₀ ≤ s → ∀ z i : ℤ,
      ∃ F : Set Counts, MeasurableSet F ∧
        (∀ n, good n → n ∈ F → Return S v L s z i n) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts), Clocks P N → 1/2 ≤ P.real (N ⁻¹' F) := by
  obtain ⟨C,k,hC,_,bridge⟩ := hc 2 (by norm_num)
  let w := 1 + 2 * C
  let L := C * w^k
  have hw : 1 ≤ w := by unfold w; linarith
  have he : C * Real.exp (-w) ≤ 1/2 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have h := Real.add_one_le_exp w
    unfold w at *
    linarith only [h]
  refine ⟨L,max S.t₀ L,le_max_left _ _,?_⟩
  intro s hs z i
  obtain ⟨h₀,hL⟩ := max_le_iff.mp hs
  have hs' : 0 ≤ s := le_trans (show 0 ≤ L by
    have : 0 < w := zero_lt_one.trans_le hw
    unfold L
    positivity) hL
  let X := Free.anchor S s z i
  obtain ⟨F,hm,_,hfail,hg⟩ := bridge 0 X w s hw h₀ hL
  refine ⟨F,hm,?_,?_⟩
  · intro n hn hF d hd hd' x hx
    have hW : 0 ≤ S.W s := sq_nonneg _
    have ht : time (Anchor.pre 0) - time (Anchor.pre d) = d := by
      change -(↑(0:Time):ℝ) - -(d:ℝ) = _
      simp
    have hi : inside 0 (2*s) (Anchor.pre d) (Anchor.pre 0) := by
      refine ⟨Anchor.span_pre bot_le,?_,le_rfl⟩
      change -(↑(0:Time) + 2*s : ℝ) ≤ -(d:ℝ)
      simpa using hd'
    have hh := hg n hn hF (Anchor.pre d) (Anchor.pre 0) X x hi
      (by rw [ht]; linarith) (ht.le.trans hd')
      (by rw [sub_self,abs_zero]; positivity) ((Free.bridge_displacement hx).trans (by linarith))
    suffices L * S.B s = C * S.B s * w^k by rwa [this]
    unfold L
    ring
  · intro Ω _ P _ N hN
    have hf : P.real (N ⁻¹' F)ᶜ ≤ 1/2 := (hfail Ω P N hN).trans he
    rw [probReal_compl_eq_one_sub (hN.1 hm)] at hf
    linarith only [hf]

lemma clock_remaining {e T : Time} {s : ℝ} (hT : (T:ℝ) = 2*s) (hs : 0 < s)
    (l : Grid e s) :
    clock l ≤ e + T ∧ s ≤ ((e+T-clock l : Time):ℝ) ∧
      ((e+T-clock l : Time):ℝ) ≤ 2*s := by
  have h₁ := NNReal.coe_le_coe.mpr (clock_mem l).1
  have h₂ := (clock_mem l).2
  have h : clock l ≤ e + T := by
    rw [← NNReal.coe_le_coe,NNReal.coe_add,hT]
    linarith
  refine ⟨h,?_⟩
  rw [NNReal.coe_sub h,NNReal.coe_add,hT]
  constructor <;> linarith

end TetrominoDeposition.Sh.Upright.A2
