/-
Le Chen. T:sh-order. A ring lifts an anchor above the earlier envelope. Book,
Chapter 20. The columns enter through the confirmed U2.
-/
module

public import TetrominoDeposition.Sh.AnchorGrowthTarget
public import TetrominoDeposition.Sh.PathProof

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Function
open scoped Topology

namespace TetrominoDeposition.Sh

open Graphical Cell

variable {n : Counts} {h : Profile ℝ} {a s t : Time} {i : ℤ} {u : ℝ}

lemma one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

lemma run_semi (hn : good n) (hsa : s ≤ a) (hat : a ≤ t) :
    run 1 n full s h t = run 1 n full a (run 1 n full s h a) t :=
  ((pathMaxima 1 one_mem).2 n hn full).1.2.1 s a t hsa hat h

lemma run_ge (hn : good n) (hst : s ≤ t) (h : Profile ℝ) (y : ℤ) :
    h y ≤ run 1 n full s h t y := by
  obtain ⟨-, h0, hb, hm⟩ := ((pathMaxima 1 one_mem).2 n hn full).2 s t hst y
  obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe (0 : ℝ)).trans_le h0))
  obtain ⟨cs, hc⟩ := (((hb y).2.1 v).mp hv.symm).1
  rw [← hv, ← WithBot.coe_zero, WithBot.coe_le_coe] at h0
  exact (le_add_of_nonneg_right h0).trans ((hm h).2 ⟨y, v, cs, hc, rfl⟩)

/-- A ring at i in (a,t] leaves the anchor at i at least one above both anchors of column i. -/
lemma ring_rise (hn : good n) (h : Profile ℝ) (hc : n i a < n i t) :
    1 + max (h (i-1)) (h i) ≤ run 1 n full a h t i := by
  let r := arrival n i t (n i a)
  have har : a < r := before_arrival hn.1 hc le_rfl
  have hrt : r ≤ t := arrival_horizon n i t (n i a)
  let H := run 1 n full a h
  have sol := (((pathMaxima 1 one_mem).2 n hn full).1.1 a h).1
  have jump := sol.2.2.2 r har i (cell true) ⟨(arrival_spec hn.1 hc).1, rfl⟩ 0
    (by simp [(cell_data true).1])
  have low (c : ℤ) : h (i+c) ≤ leftLim (fun q => H q (i+c)) r := by
    have hb := nhdsLT_neBot_of_exists_lt ⟨a, har⟩
    refine ge_of_tendsto (tendsto_leftLim_of_tendsto ((sol.2.1 (i+c)).tendsto_nhdsLT r)) ?_
    filter_upwards [Ioo_mem_nhdsLT har] with q hq using run_ge hn hq.1.le h _
  have e := ((wordLaw 1 one_mem).1 true (fun c => leftLim (fun q => H q (i+c)) r))
  simp only [ite_true] at e
  have l0 := low 0
  have l1 := low (-1)
  have k : 1 + max (h (i-1)) (h i) ≤ H r i := by
    have q : H r i = step 1 (cell true) 0 (fun c => leftLim (fun q => H q (i+c)) r) := by
      rw [add_zero] at jump
      exact jump
    rw [q, e]
    rw [add_zero] at l0
    rw [← sub_eq_add_neg] at l1
    rw [add_comm, ← max_add_add_right]
    refine max_le (le_max_of_le_right (le_max_of_le_left ?_)) (le_max_of_le_left ?_)
    · rw [← sub_eq_add_neg]; gcongr
    · rw [add_zero]; gcongr
  refine k.trans ?_
  have q := run_ge hn hrt (H r) i
  rwa [← run_semi hn har.le hrt] at q

/-- The physical column of the supported square from the line of slope 2u, less its slope. -/
def columnScore (n : Counts) (t : Time) (u : ℝ) (i : ℤ) : ℝ :=
  lineScore n (fun _ => (10, false)) i (initialWindow t) .output (2*u)

lemma column_eq (hn : good n) (t : Time) (u : ℝ) (i : ℤ) :
    columnScore n t u i = 2 * (max (score 1 n full (i-1) (initialWindow t) .output u - u)
      (score 1 n full i (initialWindow t) .output u) - max (-u) 0) :=
  ((squareConversion n hn).2 t u i).2

lemma run_score (hn : good n) (t : Time) (u : ℝ) (i : ℤ) :
    run 1 n full 0 (fun x => u * x) t i =
      score 1 n full i (initialWindow t) .output u + u * i := by
  have k := incoming (ρ := 1) hn full i (initialWindow t) u
  simp only [initialWindow] at k ⊢
  linarith

lemma score_le_column (hn : good n) (t : Time) (u : ℝ) (i : ℤ) :
    score 1 n full i (initialWindow t) .output u ≤ columnScore n t u i / 2 + |u| := by
  rw [column_eq hn]
  have q := le_max_right (score 1 n full (i-1) (initialWindow t) .output u - u)
    (score 1 n full i (initialWindow t) .output u)
  have p : max (-u) 0 ≤ |u| := max_le (neg_le_abs u) (abs_nonneg u)
  linarith

/-- With a ring in (a,t] the anchor at t is above half the column at a (for P:sh-equilibrium). -/
lemma column_le_score (hn : good n) (hat : a ≤ t) (hc : n i a < n i t) (u : ℝ) :
    1 + columnScore n a u i / 2 ≤ score 1 n full i (initialWindow t) .output u := by
  have q := ring_rise hn (run 1 n full 0 (fun x => u * x) a) hc
  rw [← run_semi hn (zero_le (a := a)) hat, run_score hn, run_score hn, run_score hn] at q
  rw [column_eq hn]
  have p : 0 ≤ max (-u) 0 := le_max_right _ _
  have e : max (score 1 n full (i-1) (initialWindow a) .output u + u * ((i-1 : ℤ) : ℝ))
      (score 1 n full i (initialWindow a) .output u + u * i) =
      max (score 1 n full (i-1) (initialWindow a) .output u - u)
        (score 1 n full i (initialWindow a) .output u) + u * i := by
    rw [← max_add_add_right]; push_cast; ring_nf
  rw [e] at q
  linarith

lemma score_nonneg (hn : good n) (he : exactDepth n) (t : Time) (u : ℝ) (i : ℤ) :
    0 ≤ score 1 n full i (initialWindow t) .output u :=
  ((scoreMaxima 1 one_mem n hn full i (initialWindow t) u).2 he .output).2.1

lemma column_ge (hn : good n) (he : exactDepth n) (t : Time) (u : ℝ) (i : ℤ) :
    0 ≤ columnScore n t u i := by
  rw [column_eq hn]
  refine mul_nonneg zero_le_two (sub_nonneg.mpr (max_le_max ?_ (score_nonneg hn he t u i)))
  linarith [score_nonneg hn he t u (i-1)]

end TetrominoDeposition.Sh
