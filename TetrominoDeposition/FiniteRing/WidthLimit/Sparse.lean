/- Le Chen. T:width-limit. A finite line sample of arbitrarily small mean square error. Book,
Chapter 6. -/
module

public import TetrominoDeposition.FiniteRing.WidthLimit.Observation
public import TetrominoDeposition.FiniteRing.WidthLimit.Local
public import TetrominoDeposition.FiniteRing.WidthLimit.Independent
public import TetrominoDeposition.FiniteRing.WidthLimit.SampleError

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory Function Set
open scoped Topology

namespace TetrominoDeposition.FiniteRing.Limit

open Graphical LineVariance TetrominoDeposition.Ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}

private lemma select_proxy (h : Inputs μ P N B) (t : Time) (q : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, mse P (fun ω => (coupledHeight (k+9) (N ω) (B ω) t)^q -
      site q t 0 (N ω) (B ω)) 0 < δ := by
  have ha (i : ℕ) : Admissible (i+9) μ := Transfer.fits_width (Nat.le_add_left 9 _) μ
  have hh := observe h (L := fun i => i+9) (tendsto_add_atTop_nat 9) ha
    (s := fun _ => t) tendsto_const_nhds q 0
  obtain ⟨k,hk⟩ := (hh.eventually (gt_mem_nhds hδ)).exists
  refine ⟨k, ?_⟩
  simpa only [board, coupledHeight, Int.cast_zero] using hk

private lemma sample_size (v : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, v / (Fintype.card (Fin (n+1)) : ℝ) < δ := by
  have lim : Tendsto (fun n : ℕ => v / (↑(n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  simpa only [Fintype.card_fin] using (lim.eventually (gt_mem_nhds hδ)).exists

/-- Choose the width of each auxiliary ring first, then the number of disjoint windows.
The relevant error is that of the paired observations on the same catalogue. -/
lemma sparse (h : Inputs μ P N B) (t : Time) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (z : Fin (n+1) → ℤ), mse P
      (fun ω => sample (fun i => site q t (z i) (N ω) (B ω))) (moment P N B t q) < ε := by
  have hδ : 0 < ε / 8 := by positivity
  obtain ⟨k,hk⟩ := select_proxy h t q hδ
  let K := k+9
  let Y (ω : Ω) := (coupledHeight K (N ω) (B ω) t)^q
  let H (ω : Ω) := site q t 0 (N ω) (B ω)
  have hy : MemLp Y 2 P :=
    column_mem h (Transfer.fits_width (L := K) (Nat.le_add_left 9 _) μ) t q 0
  have hb : ((∫ ω, Y ω ∂P) - moment P N B t q)^2 < ε/8 :=
    (bias_sq hy (site_mem h t 0 q)).trans_lt hk
  obtain ⟨n,hn⟩ := sample_size (variance Y P) hδ
  let z := fun i : Fin (n+1) => spot K i.val
  let X := fun (i : Fin (n+1)) ω => site q t (z i) (N ω) (B ω)
  let A := fun (i : Fin (n+1)) ω => proxy K q t (z i) (N ω) (B ω)
  have hd (i) : IdentDistrib (A i) Y P P := (proxy_law h K q t (z i)).comp measurable_fst
  have hi : ∀ i j, i ≠ j → IndepFun (A i) (A j) P :=
    fun _ _ hij => proxy_indep h K q t (Fin.val_injective.ne hij)
  have he (i) : mse P (fun ω => X i ω - A i ω) 0 ≤ ε/8 := by
    have eq := ((proxy_law h K q t (z i)).comp
      ((measurable_fst.sub measurable_snd).pow_const 2)).integral_eq
    change (∫ ω, (A i ω - X i ω)^2 ∂P) = ∫ ω, (Y ω - H ω)^2 ∂P at eq
    unfold mse at hk ⊢
    simp only [sub_zero] at hk ⊢
    have flip (ω : Ω) : (X i ω - A i ω)^2 = (A i ω - X i ω)^2 := by ring
    simp_rw [flip]
    exact eq.trans_le hk.le
  refine ⟨n,z,(replace_sample (X := X) (Y := A) (fun i => site_mem h t (z i) q)
    (fun i => (hd i).memLp_iff.mpr hy) he _).trans_lt ?_⟩
  rw [independent_mse A hy hd hi]
  linarith only [hb,hn,hε]

end TetrominoDeposition.FiniteRing.Limit
