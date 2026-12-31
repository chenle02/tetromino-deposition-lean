/-
Le Chen. Unit A3 AffineCombination: reverse bridge from a slab route with
position and reward bounds (`SlabStripProp`) to membership in the measurable
staircase test `stairU` on the `region`-based block fields. Block routes come
from `split_blocks_exact`; arbitrary `tracedSites` positions are cut by
`trace_cut_cat` and lifted to full-slab decompositions by `block_cut_decomp`
to apply the slab position clause. `word_iff` then supplies `word` witnesses.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.SplitBlocks
public import TetrominoDeposition.Speed.AffineCombination.GapCutCat
public import TetrominoDeposition.Speed.AffineCombination.StairProb
public import TetrominoDeposition.Speed.AffineCombination.MeshGeom

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages
open TetrominoDeposition.Ages.Diagram

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

lemma getD_vecOf {α : Type*} (default : α) (f : ℕ → α) {N k : ℕ} (hk : k < N) :
    ((List.range N).map f).getD k default = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

lemma lstZ_vecZ (f : ℕ → ℤ) {N k : ℕ} (hk : k < N) :
    lstZ ((List.range N).map f) k = f k :=
  getD_vecOf 0 f hk

lemma lstLL_vecL (f : ℕ → List ℤ) {N k : ℕ} (hk : k < N) :
    lstLL ((List.range N).map f) k = f k :=
  getD_vecOf [] f hk

lemma meshCuts_s_bounds {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)
    {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 1 ≤ N)
    (a_base : Time) {j : ℕ} {s : ℝ} (hs : s ∈ Icc 0 T)
    (h1 : meshCuts X T N a_base j ≤ a_base + X.physical s)
    (h2 : a_base + X.physical s ≤ meshCuts X T N a_base (j + 1)) :
    (j : ℝ) * meshD T N ≤ s ∧ s ≤ (j : ℝ) * meshD T N + meshD T N := by
  have hdS := meshD_pos hT hN
  have hα := X.pos
  have e1 : ((meshCuts X T N a_base j : Time) : ℝ) =
      (a_base : ℝ) + ((j : ℝ) * meshD T N) / (X.α : ℝ) := by
    simp only [meshCuts, NNReal.coe_add,
      physical_coe_real X (mul_nonneg (Nat.cast_nonneg j) hdS.le)]
  have e2 : ((meshCuts X T N a_base (j + 1) : Time) : ℝ) =
      (a_base : ℝ) + ((j : ℝ) * meshD T N + meshD T N) / (X.α : ℝ) := by
    simp only [meshCuts, NNReal.coe_add,
      physical_coe_real X (mul_nonneg (Nat.cast_nonneg (j + 1)) hdS.le)]
    congr 2
    push_cast
    ring
  have es : ((a_base + X.physical s : Time) : ℝ) =
      (a_base : ℝ) + s / (X.α : ℝ) := by
    simp only [NNReal.coe_add, physical_coe_real X hs.1]
  have hr1 : (a_base : ℝ) + ((j : ℝ) * meshD T N) / (X.α : ℝ) ≤
      (a_base : ℝ) + s / (X.α : ℝ) := by
    rw [← e1, ← es]
    exact_mod_cast h1
  have hr2 : (a_base : ℝ) + s / (X.α : ℝ) ≤
      (a_base : ℝ) + ((j : ℝ) * meshD T N + meshD T N) / (X.α : ℝ) := by
    rw [← e2, ← es]
    exact_mod_cast h2
  constructor
  · exact (div_le_div_iff_of_pos_right hα).mp (by linarith only [hr1])
  · exact (div_le_div_iff_of_pos_right hα).mp (by linarith only [hr2])

set_option maxHeartbeats 800000 in
lemma tupleGood_of_slab {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
    {ω : Ω} {T ν v Rad_slab loss_slab W loss0 : ℝ} {z_off : ℤ}
    {a_s : ℝ} {N : ℕ} {i : ℕ}
    (hn : regular (X.N ω)) (hT : 0 < T) (hN : 1 ≤ N)
    (hνdS : |ν| * meshD T N ≤ 1)
    (hW : Rad_slab + 2 ≤ W) (hloss : loss_slab ≤ loss0)
    (hsp : SlabStripProp X (X.N ω) (marks (X.B ω)) (X.physical a_s)
      v ν T Rad_slab loss_slab z_off) :
    blockFs X (fun m => X.physical a_s + X.physical ((m : ℝ) * meshD T N))
        (meshDP X T N) (fun _ : ℕ => fun m => z_off + relFrozen ν T (meshD T N) m)
        W N i ω ∈
      stairU (meshDP X T N) (relFrozen ν T (meshD T N)) W N
        (stairRewOK X v T loss0 N) := by
  let dS := meshD T N
  let dP := meshDP X T N
  let rc : ℕ → ℤ := relFrozen ν T dS
  let dt : ℕ → ℤ := fun m => z_off + rc m
  let a_base := X.physical a_s
  let cuts : ℕ → Time := fun m => a_base + X.physical ((m : ℝ) * dS)
  have hstep : ∀ k, cuts (k + 1) = cuts k + dP := fun k =>
    meshCuts_step X hT hN a_base k
  have hcuts : Monotone cuts := meshCuts_mono X hT hN a_base
  have hc0 : cuts 0 = a_base := meshCuts_zero X T N a_base
  have hcN : cuts N = a_base + X.physical T := meshCuts_last X hN a_base
  obtain ⟨cs, x, y, q, hr, hrew, hpos⟩ := hsp
  have hr_c : Route (X.N ω) (marks (X.B ω)) (cuts 0) y (Ioc (cuts 0) (cuts N))
      cs x q := by
    rw [hc0, hcN]
    exact hr
  obtain ⟨pos, wts, lists, hp0, hpN, hwN, hlN, hblk⟩ :=
    split_blocks_exact hcuts N hr_c
  have hTr : ∀ k : Fin N, Confined.Tracks
      (blockFs X cuts dP (fun _ m => dt m) W N i ω k) (X.N ω) (X.B ω)
      (cuts k.val) dP (dt k.val) W :=
    fun k => blockFs_tracks X cuts dP (fun _ m => dt m) W N i k ω
  let y_rel : ℕ → ℤ := fun m => pos (m + 1) - z_off - rc m
  let x_rel : ℕ → ℤ := fun m => pos m - z_off - rc m
  have hy_pos (m : ℕ) : y_rel m + dt m = pos (m + 1) := by
    have hdt : dt m = z_off + rc m := rfl
    simp only [y_rel]
    omega
  have hx_pos (m : ℕ) : x_rel m + dt m = pos m := by
    have hdt : dt m = z_off + rc m := rfl
    simp only [x_rel]
    omega
  have hconf_blk (m : Fin N) : Diagram.confined W (lists m.val) (y_rel m.val) := by
    intro j_idx
    obtain ⟨r, hr_ic, l_c, e_c, a_c, d_c, hl, he, hcat, hw⟩ :=
      trace_cut_cat (hblk m.val m.isLt) (hcuts (by omega : m.val ≤ m.val + 1)) j_idx
    obtain ⟨L, E, wE, wL, hL, hE, hLE, hWL⟩ :=
      block_cut_decomp hcuts pos wts lists m.val N m.isLt hblk a_c d_c hl he
        hcat hw hr_ic.1 hr_ic.2
    rw [hlN] at hLE
    rw [hwN] at hWL
    have hr_lo : a_base ≤ r := by
      have hle : a_base ≤ cuts m.val := by
        rw [← hc0]
        exact hcuts (Nat.zero_le m.val)
      exact hle.trans hr_ic.1
    have hr_hi : r ≤ a_base + X.physical T := by
      have hle : cuts (m.val + 1) ≤ cuts N := hcuts (by omega)
      rw [hcN] at hle
      exact hr_ic.2.trans hle
    let f : ℝ → Time := fun s => a_base + X.physical s
    have hf_cont : Continuous f := by
      have hcp : Continuous (fun s : ℝ => X.physical s) := X.continuous_physical
      exact continuous_const.add hcp
    have hf0 : f 0 = a_base := by simp [f, physical_zero_a3]
    have hfT : f T = a_base + X.physical T := rfl
    have hsub := intermediate_value_Icc (show (0 : ℝ) ≤ T from hT.le)
      hf_cont.continuousOn
    rw [hf0, hfT] at hsub
    have hmem_r : r ∈ Icc a_base (a_base + X.physical T) := ⟨hr_lo, hr_hi⟩
    obtain ⟨s_c, hs_mem, hfs⟩ := hsub hmem_r
    have hfs' : a_base + X.physical s_c = r := hfs
    subst r
    have h1m : meshCuts X T N a_base m.val ≤ a_base + X.physical s_c := hr_ic.1
    have h2m : a_base + X.physical s_c ≤ meshCuts X T N a_base (m.val + 1) := hr_ic.2
    obtain ⟨hsl, hru⟩ := meshCuts_s_bounds X hT hN a_base hs_mem h1m h2m
    rw [hcN] at hL
    rw [hc0, hp0] at hE
    rw [hpN] at hL
    let zt : ℤ := tracedSites (lists m.val) (pos (m.val + 1)) j_idx
    have hL2 : Route (X.N ω) (marks (X.B ω)) (a_base + X.physical s_c) y
        (Ioc (a_base + X.physical s_c) (a_base + X.physical T)) L zt wL := hL
    have hE2 : Route (X.N ω) (marks (X.B ω)) a_base zt
        (Ioc a_base (a_base + X.physical s_c)) E x wE := hE
    have hbound : |(zt : ℝ) - (z_off : ℝ) - ν * (T - s_c)| ≤ Rad_slab :=
      hpos s_c hs_mem zt L E wE wL hL2 hE2 hLE hWL
    have hfrozen : |(relFrozen ν T dS m.val : ℝ) - ν * (T - s_c)| ≤ 2 :=
      frozen_line_bound hνdS hsl hru
    have hdtc : ((dt m.val : ℤ) : ℝ) = (z_off : ℝ) + (rc m.val : ℝ) := by
      simp [dt, rc]
    have hz_dt : |(zt : ℝ) - ((dt m.val : ℤ) : ℝ)| ≤ W := by
      rw [abs_le] at hbound hfrozen ⊢
      constructor <;> linarith only [hbound.1, hbound.2, hfrozen.1, hfrozen.2,
        hW, hdtc]
    have ht_add := tracedSites_add_const (lists m.val) (y_rel m.val) (dt m.val) j_idx
    rw [hy_pos m.val] at ht_add
    have hcast_t : (zt : ℝ) =
        (tracedSites (lists m.val) (y_rel m.val) j_idx : ℝ) + ((dt m.val : ℤ) : ℝ) := by
      exact_mod_cast ht_add
    rw [abs_le] at hz_dt ⊢
    rw [hcast_t] at hz_dt
    constructor <;> linarith only [hz_dt.1, hz_dt.2]
  have hword_blk (m : Fin N) :
      Confined.word (blockFs X cuts dP (fun _ mm => dt mm) W N i ω m) dP
        (lists m.val) (y_rel m.val) (Ioc 0 dP) (x_rel m.val) (wts m.val) := by
    have hr_w : Route (X.N ω) (marks (X.B ω)) (cuts m.val + 0)
        (y_rel m.val + dt m.val)
        (Ioc (cuts m.val + 0) (cuts m.val + dP)) (lists m.val)
        (x_rel m.val + dt m.val) (wts m.val) := by
      rw [add_zero, hy_pos m.val, hx_pos m.val, ← hstep m.val]
      exact hblk m.val m.isLt
    exact (Confined.word_iff hn (hTr m) (hconf_blk m) Subset.rfl
      (moved_closed (cuts m.val) 0 dP)).mpr hr_w
  let posL : List ℤ := (List.range (N + 1)).map (fun k => pos k - z_off)
  let wtsL : List ℤ := (List.range N).map wts
  let listsL : List (List ℤ) := (List.range N).map lists
  have hposL1 (k : ℕ) (hk : k < N + 1) : lstZ posL k = pos k - z_off :=
    lstZ_vecZ (fun k => pos k - z_off) hk
  have hposL2 (k : ℕ) (hk : k < N) : lstZ posL k = pos k - z_off :=
    lstZ_vecZ (fun k => pos k - z_off) (by omega)
  have hwtsL (k : ℕ) (hk : k < N) : lstZ wtsL k = wts k := lstZ_vecZ wts hk
  have hlistsL (k : ℕ) (hk : k < N) : lstLL listsL k = lists k :=
    lstLL_vecL lists hk
  change TupleGood dP rc W N (stairRewOK X v T loss0 N)
    (blockFs X cuts dP (fun _ m => dt m) W N i ω)
  refine ⟨posL, wtsL, listsL, ?_, ?_, ?_⟩
  · have hblkW : blkWts (lstZ wtsL) N = blkWts wts N :=
      blkWts_congr (fun j hj => hwtsL j hj)
    have hp0L : lstZ posL 0 = pos 0 - z_off := hposL2 0 (by omega)
    have hpNL : lstZ posL N = pos N - z_off := hposL1 N (by omega)
    unfold stairRewOK
    rw [hp0L, hpNL, hblkW, hp0, hpN]
    push_cast
    have he : (x : ℝ) - (z_off : ℝ) - ((y : ℝ) - (z_off : ℝ)) = (x : ℝ) - (y : ℝ) := by
      ring
    rw [he]
    rw [← hwN] at hrew
    linarith only [hrew, hloss]
  · intro k
    rw [hlistsL k.val k.isLt, hposL1 (k.val + 1) (by omega : k.val + 1 < N + 1)]
    exact hconf_blk k
  · intro k
    rw [hlistsL k.val k.isLt, hposL1 (k.val + 1) (by omega : k.val + 1 < N + 1),
      hposL2 k.val k.isLt, hwtsL k.val k.isLt]
    exact hword_blk k

end A3
end Rays
end TetrominoDeposition.Speed
