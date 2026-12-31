/- Le Chen. Finite lists of values from independent increments. -/
module

public import TetrominoDeposition.Goe.GeoWalk.Blocks
public import TetrominoDeposition.Goe.GeoWalk.Increment

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.Goe.Geo.Tilt

def index (n : ℕ) (x : ℝ) : ℤ := ⌊width n * x⌋

lemma index_mono (n : ℕ) : Monotone (index n) := by
  have h : 0 ≤ width n := by unfold width; have := ell_pos; positivity
  exact fun _ _ hxy => Int.floor_mono (mul_le_mul_of_nonneg_left hxy h)

lemma index_limit (x : ℝ) : Tendsto (fun n => (index n x : ℝ) / width n) atTop (𝓝 x) := by
  have h := (tendsto_const_nhds (x := x)).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop width_top)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp := width_pos hn
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    unfold index
    linarith [Int.lt_floor_add_one (width n * x)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (width_pos hn), mul_comm x]
    exact Int.floor_le _

def sampled (n : ℕ) (ω : Sample) (x : ℝ) := scaledH n ω (index n x)

lemma sampled_indep (p : ℝ) (n : ℕ) :
    HasIndepIncrements (fun x ω => sampled n ω x) (law p) := by
  intro k t ht
  let f := index n ∘ t
  have hf : Monotone f := (index_mono n).comp ht
  let A := fun j : Fin k => Finset.Ico (f j.castSucc) (f j.succ)
  have aux : ∀ i j : Fin k, i < j → Disjoint (A i) (A j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro r hr hs
    exact ((Finset.mem_Ico.mp hr).2.not_ge
      ((hf (Fin.succ_le_castSucc_iff.mpr hij)).trans (Finset.mem_Ico.mp hs).1))
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) :=
    fun i j hij => hij.lt_or_gt.elim (aux i j) fun h => (aux j i h).symm
  have hI := H_indep p n
  simp only [H_diff] at hI
  have hi := block_sums (fun i (ω : Sample) => ω (n,i) - 1) (fun _ => by fun_prop)
    (hI.comp (fun _ x => x-1) (fun _ => by fun_prop)) A hd
  refine iIndepFun.congr ?_ (hi.comp (fun _ x => (height n)⁻¹ * x) (fun _ => by fun_prop))
  intro i
  exact .of_forall fun ω => (increment n _ _ (hf (Fin.castSucc_le_succ i)) ω).symm

def deltaList {k : ℕ} (t : Fin (k+1) → ℝ) (D : ℝ → ℝ) (i : Fin k) :=
  D (t i.succ) - D (t i.castSucc)

def partialSum {k : ℕ} (x : Fin k → ℝ) : Fin (k+1) → ℝ :=
  Fin.cons 0 (fun j => ∑ i ∈ Finset.Iic j, x i)

lemma partial_cont {k : ℕ} (i : Fin (k+1)) :
    Continuous (fun x : Fin k → ℝ => partialSum x i) := by
  cases i using Fin.cases with
  | zero => simp only [partialSum, Fin.cons_zero]; exact continuous_const
  | succ i => simp only [partialSum, Fin.cons_succ]; fun_prop

lemma partial_delta {k : ℕ} (t : Fin (k+1) → ℝ) (D : ℝ → ℝ) (i : Fin (k+1)) :
    partialSum (deltaList t D) i = D (t i) - D (t 0) := by
  cases i using Fin.cases with
  | zero => simp [partialSum]
  | succ i =>
    rw [partialSum, Fin.cons_succ]
    exact Fin.sum_Iic_sub i (fun j => D (t j))

variable {S : Type} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q] {B : S → ℝ → ℝ}

def motion (B : S → ℝ → ℝ) (p : ℝ) (s : S) (x : ℝ) := B s x + p*x

lemma list_limit (hb : LineBrownian Q 2 B) (p : ℝ) {k : ℕ}
    {t : Fin (k+1) → ℝ} (ht : Monotone t) :
    TendstoInDistribution (fun n ω => deltaList t (sampled n ω)) atTop
      (fun s => deltaList t (motion B p s)) (fun _ => law p) Q := by
  refine finite_limit ?_ (fun n => sampled_indep p n k t ht) ?_
  · intro i
    have h := ht (Fin.castSucc_le_succ i)
    refine increment_limit hb p h _ _ (fun n => index_mono n h) ?_
    simp_rw [sub_div]
    exact (index_limit _).sub (index_limit _)
  · have h := (hb.independent k t ht).comp
      (fun i r => r + p*(t i.succ - t i.castSucc)) fun _ => by fun_prop
    refine iIndepFun.congr ?_ h
    intro i
    exact .of_forall fun s => by simp [deltaList, motion]; ring

lemma values_limit (hb : LineBrownian Q 2 B) (p : ℝ) (I : Finset ℝ) :
    TendstoInDistribution (fun n ω => I.restrict (sampled n ω)) atTop
      (fun s => I.restrict (motion B p s)) (fun _ => law p) Q := by
  classical
  let J := insert (0 : ℝ) I
  have h0 : (0 : ℝ) ∈ J := Finset.mem_insert_self _ _
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_ne_zero.mpr (show J.Nonempty from ⟨0,h0⟩))
  let e := J.orderIsoOfFin hk
  let t : Fin (k+1) → ℝ := fun i => (e i).val
  have ht : Monotone t := fun _ _ h => e.monotone h
  let ix : I → Fin (k+1) := fun i => e.symm ⟨i,Finset.mem_insert_of_mem i.property⟩
  let pin := e.symm ⟨0,h0⟩
  let read := fun (d : Fin k → ℝ) (i : I) => partialSum d (ix i) - partialSum d pin
  have mr : Continuous read := continuous_pi fun i =>
    (partial_cont (ix i)).sub (partial_cont pin)
  have recov (D : ℝ → ℝ) (h : D 0 = 0) : read (deltaList t D) = I.restrict D := by
    funext i
    simp only [read, partial_delta, sub_sub_sub_cancel_right, t, ix, pin,
      OrderIso.apply_symm_apply, h, sub_zero, Finset.restrict]
  have a (n : ℕ) : read ∘ (fun ω => deltaList t (sampled n ω)) =
      fun ω => I.restrict (sampled n ω) := by
    funext ω
    exact recov _ (by simp [sampled, index, scaledH])
  have b : read ∘ (fun s => deltaList t (motion B p s)) =
      fun s => I.restrict (motion B p s) := by
    funext s
    exact recov _ (by simp [motion,hb.pinned])
  have h := (list_limit hb p ht).continuous_comp mr
  simp only [a,b] at h
  exact h

end TetrominoDeposition.Goe.Geo.Tilt
