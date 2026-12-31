/-
Le Chen. B09 range bound on one good slab level for a modCutPos junction, obtained by summing
piece bounds on the two ordinary cut windows and absorbing the logarithm into half the
displacement sum.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusSubChain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalModulus

def pathKd (eps : ℝ) : ℝ := 4 * eps + (-1 - Real.log eps)

def rangeEps (K : ℝ) : ℝ := 1 / (8 * K)

lemma rangeEps_pos {K : ℝ} (hK : 0 < K) : 0 < rangeEps K :=
  div_pos (by norm_num : (0 : ℝ) < 1) (mul_pos (by norm_num) hK)

lemma rangeEps_cond {K : ℝ} (hK : 0 < K) : K * rangeEps K * 2 ≤ 1 / 4 := by
  unfold rangeEps
  field_simp [ne_of_gt hK]
  norm_num

lemma abs_sub_chain3 {u v w A B : ℝ} (h1 : |u - v| ≤ A) (h2 : |v - w| ≤ B) :
    |u - w| ≤ A + B := by
  rw [abs_le] at h1 h2 ⊢
  exact ⟨by linarith, by linarith⟩

lemma abs_sub_chain4 {u v w z A B C : ℝ}
    (h1 : |u - v| ≤ A) (h2 : |v - w| ≤ B) (h3 : |w - z| ≤ C) :
    |u - z| ≤ A + B + C := by
  rw [abs_le] at h1 h2 h3 ⊢
  exact ⟨by linarith, by linarith⟩

lemma pieceDispVal_nonneg (p : PieceData) : 0 ≤ pieceDispVal p := by
  unfold pieceDispVal
  exact abs_nonneg _

lemma pieceDfun_nonneg {B : ℝ → ℝ} {D : Time} (hpos : ∀ t : ℝ, 0 < t → 0 < B t)
    (hD_pos : 0 < (D : ℝ)) (p : PieceData) : 0 ≤ pieceDfun B D p := by
  unfold pieceDfun
  have hL : 0 < (dyLen D p.j : ℝ) := by
    rw [dyLen_coe]
    exact div_pos hD_pos (pow_pos (by norm_num : (0 : ℝ) < 2) p.j)
  exact div_nonneg (pieceDispVal_nonneg p)
    (mul_pos (by norm_num : (0 : ℝ) < 2) (hpos _ hL)).le

def modKrange (C₀ c_low t₀ v0 a : ℝ) (B : ℝ → ℝ) : ℝ :=
  2 * ceUniBound C₀ c_low t₀ v0 a B

def modKR (C₀ c_low t₀ v0 a : ℝ) (B : ℝ → ℝ) : ℝ :=
  absKZ (modKrange C₀ c_low t₀ v0 a B)
    (pathKd (rangeEps (modKrange C₀ c_low t₀ v0 a B)))

lemma modKrange_pos {C₀ c_low t₀ v0 a : ℝ} {B : ℝ → ℝ}
    (hC₀ : 0 < C₀) (hc_low : 0 < c_low) (ha : 0 < a) (ht₀ : 0 < t₀)
    (hBt : 0 < B t₀) : 0 < modKrange C₀ c_low t₀ v0 a B := by
  unfold modKrange
  exact mul_pos (by norm_num : (0 : ℝ) < 2)
    (ceUniBound_pos hC₀ hc_low ha ht₀ hBt)

lemma range_cut_bound {n : Counts} (hn : good n) (b : Marks) (w D : Time)
    {v0 t₀ : ℝ} {B : ℝ → ℝ}
    (hpos : ∀ t : ℝ, 0 < t → 0 < B t) (hmono : MonotoneOn B (Ioi 0))
    (C₀ : ℝ) (hC₀ : 0 < C₀) (k : ℕ) (z : ℝ) (J : ℕ)
    (hgood : modSlab n b w (w + D) ∈ goodLevelSet C₀ v0 B z D J (k + 1))
    (ht₀ : 0 < t₀) (htD : t₀ ≤ (D : ℝ)) (htLJ : t₀ ≤ (dyLen D J : ℝ))
    (hLJhi : (dyLen D J : ℝ) ≤ 2 * t₀) (hD_pos : 0 < (D : ℝ))
    {c_low a_low a t₀_low : ℝ}
    (hc_low : 0 < c_low) (ha : 0 < a) (haa : a ≤ a_low)
    (ht0_low : t₀_low ≤ t₀)
    (hLow : ∀ s t : ℝ, t₀_low ≤ s → s ≤ t →
      c_low * (t / s) ^ a_low ≤ B t / B s)
    {cs : List ℤ} {x y q : ℤ}
    (hyz : |(y : ℝ) - z| ≤ (B (D : ℝ)) ^ 2)
    {r : Time} {eb : Bool} {p : ℤ}
    (hr_in : r ∈ Icc w (w + D))
    (hmc : modCutPos n b w (w + D) cs x y q r eb p) :
    ((q : ℝ) - (D : ℝ) * v0) / B (D : ℝ) +
        absC 2 * (|(p : ℝ) - (y : ℝ)| / (B (D : ℝ)) ^ 2) ≤
      modKR C₀ c_low t₀ v0 a B * ((k + 1 : ℕ) : ℝ) := by
  obtain ⟨r', hr'Icc, hOrd⟩ := modCutPos_ordCut hmc hr_in
  have hr'_le_D : r' ≤ w + D := le_trans hr'Icc.2 hr_in.2
  obtain ⟨l, es, dB, dA, hl, he, _, hq⟩ := hOrd
  obtain ⟨psA, hchainA, hpsA, hcjA, hcpA, _⟩ :=
    interval_piece_chain (w := w) (D := D) (a := w) (e := r') ht₀ htLJ le_rfl hr'Icc.1 hr'_le_D he
  obtain ⟨psB, hchainB, hpsB, hcjB, hcpB, _⟩ :=
    interval_piece_chain (w := w) (D := D) (a := r') (e := w + D) ht₀ htLJ hr'Icc.1 hr'_le_D le_rfl hl
  have hWpos : 0 < modW B D := modW_pos hpos D hD_pos
  have hWeq : modW B D = (B (D : ℝ)) ^ 2 := rfl
  have hBDpos : 0 < B (D : ℝ) := hpos _ hD_pos
  set DA := (psA.map pieceDispVal).sum
  set DB := (psB.map pieceDispVal).sum
  set SA := (psA.map (pieceDfun B D)).sum
  set SB := (psB.map (pieceDfun B D)).sum
  have hDA0 : 0 ≤ DA := list_map_sum_nonneg psA pieceDispVal
    (fun p _ => pieceDispVal_nonneg p)
  have hDB0 : 0 ≤ DB := list_map_sum_nonneg psB pieceDispVal
    (fun p _ => pieceDispVal_nonneg p)
  have hSA0 : 0 ≤ SA := list_map_sum_nonneg psA (pieceDfun B D)
    (fun p _ => pieceDfun_nonneg hpos hD_pos p)
  have hSB0 : 0 ≤ SB := list_map_sum_nonneg psB (pieceDfun B D)
    (fun p _ => pieceDfun_nonneg hpos hD_pos p)
  set Ry := DA + DB + modW B D with hRydef
  set Llog := Real.log (3 + Ry / modW B D) with hLlogdef
  have hRy0 : 0 ≤ Ry := by rw [hRydef]; linarith
  have hyzW : |(y : ℝ) - z| ≤ modW B D := by rw [hWeq]; exact hyz
  have hpyB : |(p : ℝ) - (y : ℝ)| ≤ DB := by
    rw [abs_sub_comm]
    exact pieceChain_abs_disp hchainB
  have hRyA : ∀ q' ∈ psA, |(q'.yout : ℝ) - z| ≤ Ry := by
    intro q' hq'
    have h1 : |(q'.yout : ℝ) - (p : ℝ)| ≤ DA := pieceChain_yout_le_total hchainA hq'
    rw [hRydef]
    exact abs_sub_chain4 h1 hpyB hyzW
  have hRyB : ∀ q' ∈ psB, |(q'.yout : ℝ) - z| ≤ Ry := by
    intro q' hq'
    have h1 : |(q'.yout : ℝ) - (y : ℝ)| ≤ DB := pieceChain_yout_le_total hchainB hq'
    have h12 := abs_sub_chain3 h1 hyzW
    rw [hRydef]
    linarith
  have hLlog0 : 0 ≤ Llog := by
    rw [hLlogdef]
    apply Real.log_nonneg
    have hdiv0 : 0 ≤ Ry / modW B D := div_nonneg hRy0 hWpos.le
    linarith
  obtain ⟨hA1, hA2⟩ := chain_sum_bounds (B := B) (v0 := v0) (t₀ := t₀)
    hn b w D hpos hmono C₀ hC₀.le k z J hgood ht₀ htLJ hD_pos hc_low ha haa
    ht0_low hLow psA hchainA hpsA hcjA hcpA Ry Llog hRyA hRy0 hLlogdef
  obtain ⟨hB1, hB2⟩ := chain_sum_bounds (B := B) (v0 := v0) (t₀ := t₀)
    hn b w D hpos hmono C₀ hC₀.le k z J hgood ht₀ htLJ hD_pos hc_low ha haa
    ht0_low hLow psB hchainB hpsB hcjB hcpB Ry Llog hRyB hRy0 hLlogdef
  set CE := errLevelConst 4 C₀ (kBScale B D c_low) a ((dyLen D J : ℝ) * |v0|)
  set S := SA + SB with hSdef
  have hA1' : ((dA : ℝ) - ((r' : ℝ) - (w : ℝ)) * v0) + SA ≤
      CE * (((k + 1 : ℕ) : ℝ) + Llog + 1) := hA1
  have hB1' : ((dB : ℝ) - (((w + D : Time) : ℝ) - (r' : ℝ)) * v0) + SB ≤
      CE * (((k + 1 : ℕ) : ℝ) + Llog + 1) := hB1
  have hA2' : DA / (2 * B (D : ℝ)) ≤ SA := hA2
  have hB2' : DB / (2 * B (D : ℝ)) ≤ SB := hB2
  have hqR : (q : ℝ) = (dA : ℝ) + (dB : ℝ) := by rw [hq]; push_cast; ring
  have hWD : ((w + D : Time) : ℝ) = (w : ℝ) + (D : ℝ) := by push_cast; ring
  have hU_eq : (((dA : ℝ) - ((r' : ℝ) - (w : ℝ)) * v0) + SA) +
      (((dB : ℝ) - (((w + D : Time) : ℝ) - (r' : ℝ)) * v0) + SB) =
      ((q : ℝ) - (D : ℝ) * v0) + S := by
    rw [hqR, hWD, hSdef]
    ring
  have hSum1 : ((q : ℝ) - (D : ℝ) * v0) + S ≤
      (2 * CE) * (((k + 1 : ℕ) : ℝ) + Llog + 1) := by
    have hadd := add_le_add hA1' hB1'
    rw [hU_eq] at hadd
    linarith
  have hS_div : ((q : ℝ) - (D : ℝ) * v0) / B (D : ℝ) + S / B (D : ℝ) ≤
      ((2 * CE) * (((k + 1 : ℕ) : ℝ) + Llog + 1)) / B (D : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_le_num hBDpos hSum1
  have hS0 : 0 ≤ S := by rw [hSdef]; linarith
  have hx0 : 0 ≤ (DA + DB) / modW B D := div_nonneg (by linarith) hWpos.le
  have hx2 : (DA + DB) / modW B D ≤ 2 * (S / B (D : ℝ)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hWpos hBDpos).mpr
    have hD2sum : (DA + DB) / (2 * B (D : ℝ)) ≤ S := by
      rw [add_div]
      exact add_le_add hA2' hB2'
    have hD2' : DA + DB ≤ S * (2 * B (D : ℝ)) :=
      (div_le_iff₀ (mul_pos (by norm_num) hBDpos)).mp hD2sum
    have hmul := mul_le_mul_of_nonneg_right hD2' hBDpos.le
    rw [hWeq]
    linarith
  have hBtBD : B t₀ ≤ B (D : ℝ) :=
    hmono (Set.mem_Ioi.mpr ht₀) (Set.mem_Ioi.mpr hD_pos) htD
  have hCE_le : CE / B (D : ℝ) ≤ ceUniBound C₀ c_low t₀ v0 a B :=
    errCE_div_le hBDpos (hpos t₀ ht₀) hBtBD hC₀ hc_low ha ht₀ hLJhi
  have hKpos : 0 < modKrange C₀ c_low t₀ v0 a B :=
    modKrange_pos hC₀ hc_low ha ht₀ (hpos t₀ ht₀)
  have hAL0 : 0 ≤ (((k + 1 : ℕ) : ℝ) + Llog + 1) := by
    have hA1nat : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      have h : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      linarith
    linarith
  have hE : ((q : ℝ) - (D : ℝ) * v0) / B (D : ℝ) + S / B (D : ℝ) ≤
      modKrange C₀ c_low t₀ v0 a B * (((k + 1 : ℕ) : ℝ) + Llog + 1) := by
    have hmul := mul_le_mul_of_nonneg_right hCE_le
      (show (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + Llog + 1) by linarith)
    have hdiv_eq : (2 * CE) * (((k + 1 : ℕ) : ℝ) + Llog + 1) / B (D : ℝ) =
        2 * ((CE / B (D : ℝ)) * (((k + 1 : ℕ) : ℝ) + Llog + 1)) := by ring
    rw [hdiv_eq] at hS_div
    have hK_eq : modKrange C₀ c_low t₀ v0 a B =
      2 * ceUniBound C₀ c_low t₀ v0 a B := rfl
    rw [hK_eq]
    linarith
  have hu_eq : 3 + Ry / modW B D = (DA + DB) / modW B D + 4 := by
    rw [hRydef, add_div (DA + DB) (modW B D) (modW B D),
      div_self (ne_of_gt hWpos)]
    ring
  have hL_eq : Llog = Real.log ((DA + DB) / modW B D + 4) := by
    rw [hLlogdef]
    exact congrArg Real.log hu_eq
  have hll := log_linear_bound (u := (DA + DB) / modW B D + 4)
    (by linarith) (rangeEps_pos hKpos)
  have hlog : Llog ≤ rangeEps (modKrange C₀ c_low t₀ v0 a B) *
      ((DA + DB) / modW B D) + pathKd (rangeEps (modKrange C₀ c_low t₀ v0 a B)) := by
    rw [hL_eq, pathKd]
    linarith
  have hXx : |(p : ℝ) - (y : ℝ)| / modW B D ≤ (DA + DB) / modW B D :=
    div_le_div_of_le_num hWpos (by linarith)
  have hAbs := absorb_bound
    (U := ((q : ℝ) - (D : ℝ) * v0) / B (D : ℝ)) (S := S / B (D : ℝ))
    (x := (DA + DB) / modW B D) (X := |(p : ℝ) - (y : ℝ)| / modW B D)
    (Llog := Llog) (A := ((k + 1 : ℕ) : ℝ))
    (K := modKrange C₀ c_low t₀ v0 a B) (cS := 2) (Kx := 2)
    (eps := rangeEps (modKrange C₀ c_low t₀ v0 a B))
    (Kd := pathKd (rangeEps (modKrange C₀ c_low t₀ v0 a B)))
    (by
      have h : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      linarith)
    (div_nonneg hS0 hBDpos.le) hE hKpos hx2 (by linarith [hXx]) (by norm_num)
    hlog (rangeEps_pos hKpos) (rangeEps_cond hKpos)
  rw [hWeq] at hAbs
  exact hAbs

end PhysicalModulus

end TetrominoDeposition.Cell
