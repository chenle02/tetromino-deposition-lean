/-
Le Chen. Joint WbMeas models for passage reward on windows with moving clock cut r.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.JointBase

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

lemma ceil_mul_meas (m : ℕ) : Measurable (fun r : ℝ => ⌈r * (2:ℝ) ^ m⌉) := by
  apply measurable_int_of_levels
  intro k
  have hmpos : (0 : ℝ) < (2:ℝ) ^ m := by positivity
  have heq : {r : ℝ | ⌈r * (2:ℝ) ^ m⌉ = k} =
      Set.Ioc (((k : ℝ) - 1) / (2:ℝ) ^ m) ((k : ℝ) / (2:ℝ) ^ m) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
    rw [Int.ceil_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(div_lt_iff₀ hmpos).mpr (by nlinarith), (le_div_iff₀ hmpos).mpr (by nlinarith)⟩
    · rintro ⟨h1, h2⟩
      have h1' := (div_lt_iff₀ hmpos).mp h1
      have h2' := (le_div_iff₀ hmpos).mp h2
      exact ⟨by nlinarith, by nlinarith⟩
  rw [heq]
  exact measurableSet_Ioc

/-- Window `(Real.toNNReal (rfun ω), hor]` moving left clock cut. -/
def pvalRWindowJ {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) {rfun : Ω → ℝ} (hrfun : Measurable rfun)
    (hor : Time) (horReal : ℝ) (hhor : (hor : ℝ) = horReal) (hhr0 : 0 ≤ horReal)
    (x y : ℤ) {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    WbMeas S (fun ω => PriceSample.pval (N ω) (B ω) (Real.toNNReal (rfun ω)) hor x y) := by
  let Dom : ℕ → Set Ω := fun k =>
    match k with
    | 0 => {ω | rfun ω ≤ 0}
    | 1 => {ω | 0 < rfun ω ∧ rfun ω < horReal}
    | 2 => {ω | horReal ≤ rfun ω}
    | _ + 3 => ∅
  have hDom : ∀ k, MeasurableSet (Dom k) := by
    intro k
    match k with
    | 0 => exact measurableSet_le hrfun measurable_const
    | 1 => exact (measurableSet_lt measurable_const hrfun).inter (measurableSet_lt hrfun measurable_const)
    | 2 => exact measurableSet_le measurable_const hrfun
    | _ + 3 => exact MeasurableSet.empty
  apply WbMeas.piecesW hS Dom hDom ?_ ?_
  · intro ω _
    by_cases h1 : rfun ω ≤ 0
    · exact ⟨0, h1⟩
    · by_cases h2 : rfun ω < horReal
      · exact ⟨1, lt_of_not_ge h1, h2⟩
      · exact ⟨2, le_of_not_gt h2⟩
  · intro k
    have hSk : MeasurableSet (S ∩ Dom k) := hS.inter (hDom k)
    have hgk : ∀ ω ∈ S ∩ Dom k, Graphical.good (N ω) := fun ω hω => hg ω hω.1
    match k with
    | 0 =>
        apply WbMeas.congr (WbMeas.pvalW_all hN hB 0 hor x y hSk hgk).some
        intro ω hω
        rw [Real.toNNReal_of_nonpos hω.2]
    | 1 =>
        have hgrid (m : ℕ) : WbMeas (S ∩ Dom 1)
            (fun ω => PriceSample.pval (N ω) (B ω) (gridTime m (rfun ω)) hor x y) := by
          have hci := WbMeas.compInt
            (S := S ∩ Dom 1) (fun ω => ⌈rfun ω * (2:ℝ) ^ m⌉)
            ((ceil_mul_meas m).comp hrfun)
            (fun k : ℤ => (WbMeas.pvalW_all hN hB
              (Real.toNNReal ((k : ℝ) / (2:ℝ) ^ m)) hor x y hSk hgk).some)
          apply WbMeas.congr hci
          intro ω _
          rfl
        apply WbMeas.limW hSk hgrid
        intro ω hω
        have hr0 : 0 < rfun ω := hω.2.1
        have hrT : rfun ω < (hor : ℝ) := by rw [hhor]; exact hω.2.2
        have hp := passage_left_grid_ev (n := N ω) (b := B ω) (r := rfun ω) hor x y
          (hg ω hω.1) hr0 hrT
        filter_upwards [hp] with m hm
        rw [WbMeas.pval_eq_wbmap, WbMeas.pval_eq_wbmap, ← hm]
    | 2 =>
        have hbase : WbMeas (S ∩ Dom 2)
            (fun _ : Ω => if x = y then (↑(0:ℝ) : WithBot ℝ) else ⊥) := by
          by_cases hxy : x = y
          · simp only [hxy, ite_true]
            exact WbMeas.constW 0
          · simp only [hxy, ite_false]
            exact WbMeas.botW
        apply WbMeas.congr hbase
        intro ω hω
        have hdom2 : horReal ≤ rfun ω := hω.2
        have hr0 : 0 ≤ rfun ω := le_trans hhr0 hdom2
        have hcast : (hor : ℝ) ≤ (Real.toNNReal (rfun ω) : ℝ) := by
          rw [Real.coe_toNNReal _ hr0, hhor]
          exact hdom2
        have hrle : hor ≤ Real.toNNReal (rfun ω) := by exact_mod_cast hcast
        rw [WbMeas.pval_eq_wbmap, passage_le hrle]
        by_cases hxy : x = y <;> simp [hxy]
    | _ + 3 =>
        apply WbMeas.congr (WbMeas.pvalW_all hN hB 0 hor x y hSk hgk).some
        intro ω hω
        have hh := hω.2
        simp [Dom] at hh

/-- Window `(0, Real.toNNReal (rfun ω)]` moving right clock cut. -/
def pvalLWindowJ {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) {rfun : Ω → ℝ} (hrfun : Measurable rfun)
    (x y : ℤ) {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    WbMeas S (fun ω => PriceSample.pval (N ω) (B ω) 0 (Real.toNNReal (rfun ω)) x y) := by
  let Dom : ℕ → Set Ω := fun k =>
    match k with
    | 0 => {ω | rfun ω ≤ 0}
    | n + 1 => {ω | 0 < rfun ω ∧ rfun ω < (n : ℝ) + 2}
  have hDom : ∀ k, MeasurableSet (Dom k) := by
    intro k
    match k with
    | 0 => exact measurableSet_le hrfun measurable_const
    | n + 1 => exact (measurableSet_lt measurable_const hrfun).inter (measurableSet_lt hrfun measurable_const)
  apply WbMeas.piecesW hS Dom hDom ?_ ?_
  · intro ω _
    by_cases h1 : rfun ω ≤ 0
    · exact ⟨0, h1⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (rfun ω)
      refine ⟨n + 1, lt_of_not_ge h1, ?_⟩
      show rfun ω < (n : ℝ) + 2
      linarith
  · intro k
    have hSk : MeasurableSet (S ∩ Dom k) := hS.inter (hDom k)
    have hgk : ∀ ω ∈ S ∩ Dom k, Graphical.good (N ω) := fun ω hω => hg ω hω.1
    match k with
    | 0 =>
        apply WbMeas.congr (WbMeas.pvalW_all hN hB 0 0 x y hSk hgk).some
        intro ω hω
        rw [Real.toNNReal_of_nonpos hω.2]
    | n + 1 =>
        have hgrid (m : ℕ) : WbMeas (S ∩ Dom (n + 1))
            (fun ω => PriceSample.pval (N ω) (B ω) 0 (gridTime m (rfun ω)) x y) := by
          have hci := WbMeas.compInt
            (S := S ∩ Dom (n + 1)) (fun ω => ⌈rfun ω * (2:ℝ) ^ m⌉)
            ((ceil_mul_meas m).comp hrfun)
            (fun k : ℤ => (WbMeas.pvalW_all hN hB 0
              (Real.toNNReal ((k : ℝ) / (2:ℝ) ^ m)) x y hSk hgk).some)
          apply WbMeas.congr hci
          intro ω _
          rfl
        apply WbMeas.limW hSk hgrid
        intro ω hω
        have hr0 : 0 ≤ rfun ω := le_of_lt hω.2.1
        let sB : Time := Real.toNNReal ((n : ℝ) + 2)
        have hsB : (sB : ℝ) = (n : ℝ) + 2 := Real.coe_toNNReal _ (by positivity)
        have hrS : rfun ω < (sB : ℝ) := by rw [hsB]; exact hω.2.2
        have hp := passage_right_grid_ev (n := N ω) (b := B ω) (r := rfun ω) (0 : Time) sB x y
          (hg ω hω.1) hr0 (bot_le : (0 : Time) ≤ Real.toNNReal (rfun ω)) hrS
        filter_upwards [hp] with m hm
        rw [WbMeas.pval_eq_wbmap, WbMeas.pval_eq_wbmap]
        exact congrArg (WithBot.map (fun w : ℤ => (w : ℝ))) hm

end TetrominoDeposition.Exchange.PriceTable
