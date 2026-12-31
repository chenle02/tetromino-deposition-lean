/-
Le Chen. Unit (iii) AffineTails: converts a `PC` decomposition with per-piece
`maxScore` bound `Bsc` and a path inner lower bound `z * D < innerW` into list
facts for `l_prob` (`map Piece.i ps = l_prob ++ e`): nonemptiness, head label in
an explicit 9-element interval `headLabels`, and the natural adjacent-jump sum
bounded by `labelVfun Cj m` with model-independent `Cj`. Also proves
`labelVfun Cj m ≤ c0 * m` for `m` bounded below by 1.
-/

module

public import TetrominoDeposition.Speed.AffineTails.PathCover
public import TetrominoDeposition.Speed.AffineTails.ShiftBox

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

lemma list_eq_cons_of_ne_nil {α : Type*} {l : List α} (hl : l ≠ []) :
    ∃ (a : α) (t : List α), l = a :: t := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons a t => exact ⟨a, t, rfl⟩

def headLabels (L : ℕ) (sh : ℤ) (mreal : ℝ) : Finset ℤ :=
  Finset.Icc (boxIdxAt L sh (Int.floor mreal) - 4) (boxIdxAt L sh (Int.floor mreal) + 4)

lemma headLabels_card (L : ℕ) (sh : ℤ) (mreal : ℝ) : (headLabels L sh mreal).card = 9 := by
  rw [headLabels, Int.card_Icc]
  omega

lemma mem_boxAt_div_eq {L : ℕ} (hL : 1 ≤ L) {sh i y : ℤ} (hy : y ∈ boxAt L sh i) :
    (y + sh) / (L : ℤ) = i := by
  have hLpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
  rw [mem_boxAt_iff] at hy
  have h1 : i ≤ (y + sh) / (L : ℤ) := (Int.le_ediv_iff_mul_le hLpos).mpr hy.1
  have h2 : (y + sh) / (L : ℤ) < i + 1 := (Int.ediv_lt_iff_lt_mul hLpos).mpr (by
    rw [add_mul, one_mul]
    linarith [hy.2])
  omega

lemma mem_headLabels_of_box {L : ℕ} (hL : 1 ≤ L) {mreal D : ℝ} {sh i y : ℤ}
    (hy1 : mreal ≤ (y : ℝ)) (hy2 : (y : ℝ) ≤ mreal + D) (hDL : D ≤ (L : ℝ))
    (hy : y ∈ boxAt L sh i) : i ∈ headLabels L sh mreal := by
  have hLpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
  have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hdiv := mem_boxAt_div_eq hL hy
  have hint := int_ediv_diff_mul_le (z1 := y + sh) (z2 := Int.floor mreal + sh) hLpos
  rw [hdiv] at hint
  have hfl1 : ((Int.floor mreal : ℤ) : ℝ) ≤ mreal := Int.floor_le mreal
  have hfl2 : mreal < ((Int.floor mreal : ℤ) : ℝ) + 1 := Int.lt_floor_add_one mreal
  have habsR : |(((y + sh) - (Int.floor mreal + sh) : ℤ) : ℝ)| ≤ (2 * (L : ℝ)) := by
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have habsZ : |(y + sh) - (Int.floor mreal + sh)| ≤ 2 * (L : ℤ) := by exact_mod_cast habsR
  have hi0eq : boxIdxAt L sh (Int.floor mreal) = (Int.floor mreal + sh) / (L : ℤ) := rfl
  rw [← hi0eq] at hint
  have hstep1 : |i - boxIdxAt L sh (Int.floor mreal)| * (L : ℤ) ≤ 3 * (L : ℤ) := by
    linarith
  have habs3 : |i - boxIdxAt L sh (Int.floor mreal)| ≤ 3 := by
    nlinarith
  have hb := abs_le.mp habs3
  rw [headLabels, Finset.mem_Icc]
  omega

def labelVfun (Cj : ℝ) (m : ℕ) : ℕ := ⌈Cj * ((m : ℝ) + 2) + 1⌉₊

lemma labelVfun_spec {Cj : ℝ} (hCj0 : 0 ≤ Cj) (m : ℕ) :
    Cj * ((m : ℝ) + 2) ≤ (labelVfun Cj m : ℝ) ∧
      (labelVfun Cj m : ℝ) < Cj * ((m : ℝ) + 2) + 2 := by
  have hnon : (0 : ℝ) ≤ Cj * ((m : ℝ) + 2) + 1 := by positivity
  have h1 := Nat.le_ceil (Cj * ((m : ℝ) + 2) + 1)
  have h2 := Nat.ceil_lt_add_one hnon
  unfold labelVfun
  constructor
  · linarith
  · linarith

lemma labelVfun_le_c0_mul {Cj : ℝ} {c0 : ℕ} (hCj0 : 0 ≤ Cj)
    (hc0 : 4 * Cj + 4 ≤ (c0 : ℝ)) {m : ℕ} (hm1 : 1 ≤ m) :
    labelVfun Cj m ≤ c0 * m := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hspec := (labelVfun_spec hCj0 m).2
  have hmul := mul_le_mul_of_nonneg_right hc0 (by positivity : (0 : ℝ) ≤ (m : ℝ))
  have hbound : (labelVfun Cj m : ℝ) ≤ (c0 : ℝ) * (m : ℝ) := by
    nlinarith [mul_nonneg hCj0 (sub_nonneg.mpr hmR)]
  exact_mod_cast hbound

lemma path_label_bounds {S : Type v} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {N : S → Counts} {B : S → Bits}
    {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    {u ν hfrac g Bsc Cb : ℝ} (hfrac_pos : 0 < hfrac) (hBsc0 : 0 ≤ Bsc) (hBsc_pos : 0 < Bsc)
    (hCb0 : 0 < Cb) {D mreal z : ℝ} (hD : 1 ≤ D) (hz : 1 ≤ z)
    {a s : Time} {x y q : ℤ} {BoxAt : Time → ℤ → Finset ℤ} {shAt : Time → ℤ} {L : ℕ}
    (hL : 1 ≤ L) (hsh : ∀ t, |(shAt t : ℝ) - ν * (t : ℝ)| ≤ 1)
    (hBox_eq : ∀ t' i, BoxAt t' i = boxAt L (shAt t') i)
    (ω : S) (hgood : good (N ω)) (he : exactDepth (N ω))
    (hg : g = velocity P N (marks ∘ B) u)
    {ps : List Piece} {l_prob e : List ℤ}
    (hPC : PC (n := N ω) (b := marks (B ω)) BoxAt a s x y q ps)
    (hmap : List.map Piece.i ps = l_prob ++ e) (he_len : e.length ≤ 1)
    (hmax : ∀ p ∈ ps, maxScore P N B read u ν p.J (slopes2 hfrac) p.t1 (p.t0 : ℝ) ω ≤ Bsc)
    (hinner : z * D < innerW u ν g hfrac a s x y q)
    (hBscCb : Bsc ≤ Cb * (L : ℝ)) (hzDBsc : Bsc < z * D)
    (hy1 : mreal ≤ (y : ℝ)) (hy2 : (y : ℝ) ≤ mreal + D) (hDL : D ≤ (L : ℝ)) :
    l_prob.headD 0 ∈ headLabels L (shAt s) mreal ∧
      1 ≤ l_prob.length ∧
      (D / Bsc) * z - 2 ≤ ((l_prob.length - 1 : ℕ) : ℝ) ∧
      (List.sum (List.map Int.natAbs (jumpsOf l_prob))) ≤
        labelVfun ((2 * Cb / hfrac) + 4) (l_prob.length - 1) := by
  have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le one_pos hLr
  have hBsc_nn := hBsc0
  have hh0 : 0 ≤ hfrac := le_of_lt hfrac_pos
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le one_pos hD
  have hz0 : (0 : ℝ) < z := lt_of_lt_of_le one_pos hz
  have hper := PC.piece_inner_bounds (P := P) N B hread_eq u ν hfrac g Bsc hfrac_pos ω
    hgood he hg hPC hmax
  have hinner_sum := PC.inner_le_sum (u := u) (ν := ν) (g := g) hh0 hPC
  have hsum_bound := sum_innerP_le (u := u) (ν := ν) (g := g) (hfrac := hfrac) (Bsc := Bsc) hper
  have hchain : z * D < (ps.length : ℝ) * Bsc - hfrac / 2 *
      List.sum (List.map (fun p => |wP ν p|) ps) := by
    linarith
  have hpen0 : (0 : ℝ) ≤ hfrac / 2 * List.sum (List.map (fun p => |wP ν p|) ps) :=
    mul_nonneg (by positivity) (sum_abs_wP_nonneg ν ps)
  have hmap_len := congrArg List.length hmap
  simp only [List.length_map, List.length_append] at hmap_len
  have hps_le : ps.length ≤ l_prob.length + 1 := by omega
  have hl_ne : l_prob ≠ [] := by
    intro hnil
    have hl0 : l_prob.length = 0 := by simp [hnil]
    have hps1 : ps.length ≤ 1 := by omega
    have hps1R : (ps.length : ℝ) ≤ 1 := by exact_mod_cast hps1
    have hmul1 : (ps.length : ℝ) * Bsc ≤ 1 * Bsc :=
      mul_le_mul_of_nonneg_right hps1R hBsc_nn
    nlinarith
  have hl1 : 1 ≤ l_prob.length := by cases l_prob <;> simp_all
  set m : ℕ := l_prob.length - 1 with hm_def
  have hl_eq : l_prob.length = m + 1 := by omega
  have hps_m2 : (ps.length : ℝ) ≤ (m : ℝ) + 2 := by
    have hnat : ps.length ≤ m + 2 := by omega
    exact_mod_cast hnat
  have hhalf : (hfrac / 2) * List.sum (List.map (fun p => |wP ν p|) ps) ≤
      (ps.length : ℝ) * Bsc := by linarith
  have hsumW_le : List.sum (List.map (fun p => |wP ν p|) ps) ≤
      (2 * Bsc / hfrac) * ((m : ℝ) + 2) := by
    have hmul_le : (ps.length : ℝ) * Bsc ≤ ((m : ℝ) + 2) * Bsc :=
      mul_le_mul_of_nonneg_right hps_m2 hBsc_nn
    rw [div_mul_eq_mul_div, le_div_iff₀ hfrac_pos]
    nlinarith [hhalf, hmul_le]
  have hF_all : List.Forall₂ (fun i u : ℤ => |i * (L : ℤ) - u| ≤ (L : ℤ))
      (List.map Piece.i ps) (List.map (uInt shAt) ps) := by
    apply forall₂_map_of_forall_mem
    intro p hp
    obtain ⟨-, hyJ, -⟩ := hPC.piece_spec p hp
    obtain ⟨-, -, hJeq, -⟩ := hPC.piece_bounds p hp
    have hyJ' : p.y ∈ BoxAt p.t1 p.i := by rw [← hJeq]; exact hyJ
    have hybox : p.y ∈ boxAt L (shAt p.t1) p.i := by
      rw [← hBox_eq p.t1 p.i]
      exact hyJ'
    exact boxAt_label_diff_le L (shAt p.t1) p.i p.y hybox
  have hLposZ : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
  have hFpre := forall₂_of_map_eq_append hmap hF_all
  have hj_le := jRealSum_le_of_forall2 (L := (L : ℤ)) hLposZ hFpre
  push_cast at hj_le
  have hj_take := jRealSum_take_le (List.map (uInt shAt) ps) l_prob.length
  have hju := PC.jRealSum_uInt_le (ν := ν) hsh hPC
  have hlenR : ((l_prob.length : ℕ) : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hl_eq
  rw [hlenR] at hj_le
  have hA : jRealSum l_prob * (L : ℝ) ≤
      List.sum (List.map (fun p => |wP ν p|) ps) + 2 * ((m : ℝ) + 2) +
        2 * (L : ℝ) * ((m : ℝ) + 1) := by
    linarith
  have h2B : 2 * Bsc / hfrac ≤ (2 * Cb / hfrac) * (L : ℝ) := by
    have hnum : 2 * Bsc ≤ 2 * Cb * (L : ℝ) := by nlinarith [hBscCb]
    have h := div_le_div_of_nonneg_right hnum hfrac_pos.le
    have heq : (2 * Cb * (L : ℝ)) / hfrac = (2 * Cb / hfrac) * (L : ℝ) := by ring
    rwa [heq] at h
  have h2B_m := mul_le_mul_of_nonneg_right h2B (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2)
  have hLmul := mul_nonneg (sub_nonneg.mpr hLr) (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2)
  have hj_bound : jRealSum l_prob ≤ (2 * Cb / hfrac + 4) * ((m : ℝ) + 2) := by
    have hmul_le2 : jRealSum l_prob * (L : ℝ) ≤
        ((2 * Cb / hfrac + 4) * ((m : ℝ) + 2)) * (L : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_right hmul_le2 hLpos
  have hCj0 : (0 : ℝ) ≤ 2 * Cb / hfrac + 4 := by
    have h1 : 0 ≤ 2 * Cb / hfrac := by positivity
    linarith
  have hv_le : (((List.sum (List.map Int.natAbs (jumpsOf l_prob))) : ℕ) : ℝ) ≤
      (labelVfun (2 * Cb / hfrac + 4) m : ℝ) := by
    have hspec := (labelVfun_spec hCj0 m).1
    rw [← jRealSum_eq_natCast]
    linarith
  have hv_nat : List.sum (List.map Int.natAbs (jumpsOf l_prob)) ≤
      labelVfun (2 * Cb / hfrac + 4) m := by exact_mod_cast hv_le
  have hhead_mem : l_prob.headD 0 ∈ headLabels L (shAt s) mreal := by
    obtain ⟨i₁, tail, hl_cons⟩ := list_eq_cons_of_ne_nil hl_ne
    have hmap' := hmap
    rw [hl_cons] at hmap'
    obtain ⟨p, tl, hps_cons⟩ := list_eq_cons_of_ne_nil (PC.ne_nil_list hPC)
    have hPC' := hPC
    rw [hps_cons] at hPC'
    have hhead := PC.head_spec hPC'
    rw [hps_cons] at hmap'
    have hp_i : p.i = i₁ := congrArg (fun l : List ℤ => l.headD 0) hmap'
    have hp_mem : p ∈ ps := by rw [hps_cons]; simp
    obtain ⟨-, hyJ, -⟩ := hPC.piece_spec p hp_mem
    obtain ⟨-, -, hJeq, -⟩ := hPC.piece_bounds p hp_mem
    have hyJ' : p.y ∈ BoxAt p.t1 p.i := by rw [← hJeq]; exact hyJ
    rw [hhead.1, hhead.2] at hyJ'
    have hybox : y ∈ boxAt L (shAt s) p.i := by
      rw [← hBox_eq s p.i]
      exact hyJ'
    have hboxlbl : i₁ ∈ headLabels L (shAt s) mreal := by
      rw [← hp_i]
      exact mem_headLabels_of_box hL hy1 hy2 hDL hybox
    rw [hl_cons]
    exact hboxlbl
  have hαb : (D / Bsc) * Bsc = D := div_mul_cancel₀ D (ne_of_gt hBsc_pos)
  have hpsB : (ps.length : ℝ) * Bsc ≤ ((m : ℝ) + 2) * Bsc :=
    mul_le_mul_of_nonneg_right hps_m2 hBsc_nn
  have hzD_m : z * D < ((m : ℝ) + 2) * Bsc := by linarith
  have hmul_le : ((D / Bsc) * z - 2) * Bsc ≤ (m : ℝ) * Bsc := by
    have hkey : ((D / Bsc) * z - 2) * Bsc = z * D - 2 * Bsc := by
      calc ((D / Bsc) * z - 2) * Bsc = ((D / Bsc) * Bsc) * z - 2 * Bsc := by ring
        _ = z * D - 2 * Bsc := by rw [hαb]; ring
    rw [hkey]
    nlinarith [hzD_m]
  have hm_lower : (D / Bsc) * z - 2 ≤ (m : ℝ) :=
    le_of_mul_le_mul_right hmul_le hBsc_pos
  exact ⟨hhead_mem, hl1, hm_lower, hv_nat⟩

end AffineTails
end TetrominoDeposition.Speed
