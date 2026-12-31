/- Le Chen. T:width-limit. Local ring observations on separate sets of anchor rows. Book, Chapter
6. -/
module

public import TetrominoDeposition.FiniteRing.WidthLimit.Basic
public import TetrominoDeposition.LineVariance.CenteredLaw
public import TetrominoDeposition.LineVariance.LineModelProof
public import TetrominoDeposition.Ring.Observe
public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.FarRows

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.FiniteRing.Limit

open Graphical LineVariance TetrominoDeposition.Ring Sh.ChordEdge.TwoOutputs

def proxy (K : ℕ) [NeZero K] (q : ℕ) (t : Time) (x : ℤ) (n : Counts) (b : Marks) : ℝ :=
  (coupledHeight K (shift x n) (shiftMarks x b) t)^q

private lemma coupled_meas (K : ℕ) [NeZero K] (t : Time) :
    Measurable fun p : Counts × Marks => coupledHeight K p.1 p.2 t := by
  have mc : Measurable (fun p : Counts × Marks => centeredClocks K p.1) :=
    Measurable.of_eval fun i => (measurable_pi_apply (centerRep K i)).comp measurable_fst
  have ma := (anchor_meas K).comp mc
  have mr : Measurable (fun p : Counts × Marks => fun k =>
      centerRep K (anchor (centeredClocks K p.1) k)) :=
    Measurable.of_eval fun _ => (measurable_of_countable (centerRep K)).comp ma.eval
  have mb : Measurable (fun p : Counts × Marks =>
      readRow (fun k => centerRep K (anchor (centeredClocks K p.1) k)) p.2) :=
    (readRow_meas (D := ℤ) (E := Mark)).comp (mr.prodMk measurable_snd)
  have mz : Measurable (fun p : Counts × Marks => centeredStream K p.1 p.2) :=
    Measurable.of_eval fun _ => ma.eval.prodMk mb.eval
  have mk : Measurable (fun p : Counts × Marks => total (centeredClocks K p.1) t) :=
    ((total_meas K).comp mc).eval
  exact (measurable_pi_apply (0 : ZMod K)).comp
    ((TetrominoDeposition.Ring.height_meas K).comp (mk.prodMk mz))

private lemma proxy_meas (K : ℕ) [NeZero K] (q : ℕ) (t : Time) (x : ℤ) :
    Measurable fun p : Counts × Marks => proxy K q t x p.1 p.2 := by
  have mn : Measurable (shift x : Counts → Counts) :=
    Measurable.of_eval fun i => measurable_pi_apply (i+x)
  have mb : Measurable (shiftMarks x) :=
    Measurable.of_eval fun p => measurable_pi_apply (p.1+x,p.2)
  have m : Measurable (fun p : Counts × Marks => (shift x p.1, shiftMarks x p.2)) :=
    (mn.comp measurable_fst).prodMk (mb.comp measurable_snd)
  exact ((coupled_meas K t).comp m).pow_const q

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} {N : Ω → Counts} {B : Ω → Marks}

/-- Shifting both observations together preserves the error law. -/
lemma proxy_law (h : Inputs μ P N B) (K : ℕ) [NeZero K] (q : ℕ) (t : Time) (x : ℤ) :
    IdentDistrib (fun ω => (proxy K q t x (N ω) (B ω), site q t x (N ω) (B ω)))
      (fun ω => ((coupledHeight K (N ω) (B ω) t)^q, site q t 0 (N ω) (B ω))) P P := by
  have hm : Measurable (fun p : Counts × Marks =>
      ((coupledHeight K p.1 p.2 t)^q, site q t 0 p.1 p.2)) :=
    ((coupled_meas K t).pow_const q).prodMk
      ((measurable_of_countable (fun y : ℕ => (y : ℝ)^q)).comp (LineVariance.height_meas t 0))
  have hl := (Cell.catalogue_input_shift h x).comp hm
  refine (IdentDistrib.of_ae_eq hl.aemeasurable_fst ?_).symm.trans hl
  filter_upwards [(depth_and_good h.1).2] with ω hω
  simp only [Function.comp_apply, proxy, site, LineVariance.height_shift hω, zero_add]

private def zone (K : ℕ) (x : ℤ) : Set ℤ := Icc (x - K) (x + K)

private lemma proxy_restrict (K : ℕ) [NeZero K] (q : ℕ) (t : Time) (x : ℤ)
    (n : Counts) (b : Marks) :
    proxy K q t x (restrictRows (zone K x) n b).1 (restrictRows (zone K x) n b).2 =
      proxy K q t x n b := by
  classical
  let W := restrictRows (zone K x) n b
  have near (i : ZMod K) : centerRep K i + x ∈ zone K x := by
    have hv := ZMod.val_lt (i + (((K - 1) / 2 : ℕ) : ZMod K))
    rw [zone, Set.mem_Icc]
    dsimp only [centerRep]
    omega
  have hn : centeredClocks K (shift x W.1) = centeredClocks K (shift x n) := by
    funext i
    change W.1 (centerRep K i + x) = n (centerRep K i + x)
    simp [W, restrictRows_counts, near i]
  have hb (i : ZMod K) (k : ℕ) : shiftMarks x W.2 (centerRep K i,k) =
      shiftMarks x b (centerRep K i,k) := by
    simp [W, shiftMarks, restrictRows, clearOutside, near i]
  have hz : centeredStream K (shift x W.1) (shiftMarks x W.2) =
      centeredStream K (shift x n) (shiftMarks x b) := by
    funext k
    simp only [centeredStream, hn, readRow, hb]
  change proxy K q t x W.1 W.2 = _
  simp only [proxy, coupledHeight, hz, hn]

private lemma spot_gap (K : ℕ) {i j : ℕ} (h : i < j) :
    spot K i + K < spot K j - K := by
  have hil : (i : ℤ) + 1 ≤ j := by omega
  have hj := mul_le_mul_of_nonneg_right hil (show 0 ≤ 2 * (K : ℤ) + 1 by omega)
  rw [add_mul, one_mul] at hj
  unfold spot
  omega

private lemma separate (K : ℕ) {i j : ℕ} (hne : i ≠ j) :
    Disjoint (zone K (spot K i)) (zone K (spot K j)) := by
  refine Set.disjoint_left.mpr ?_
  intro x hi hj
  rw [zone, Set.mem_Icc] at hi hj
  rcases lt_or_gt_of_ne hne with h|h
  · exact (spot_gap K h).not_ge (hj.1.trans hi.2)
  · exact (spot_gap K h).not_ge (hi.1.trans hj.2)

/-- The full time and mark rows used by different spaced observations are disjoint. -/
lemma proxy_indep (h : Inputs μ P N B) (K : ℕ) [NeZero K] (q : ℕ) (t : Time)
    {i j : ℕ} (hne : i ≠ j) :
    IndepFun (fun ω => proxy K q t (spot K i) (N ω) (B ω))
      (fun ω => proxy K q t (spot K j) (N ω) (B ω)) P := by
  have hp := (restrictRows_indep h (separate K hne)).comp
    (proxy_meas K q t (spot K i)) (proxy_meas K q t (spot K j))
  simpa only [Function.comp_def, proxy_restrict] using hp

end TetrominoDeposition.FiniteRing.Limit
