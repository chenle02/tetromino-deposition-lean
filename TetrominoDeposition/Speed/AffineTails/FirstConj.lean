/-
Le Chen. Unit (iii) AffineTails: proof of the first conjunct of `AffineTails`
from `hn : NearbySlopes` (used only through `NearbySpec` in the box and chain
probability bounds). Uses shifted boxes with integer floor shift, finite-mesh
greedy cut chains, uniform per-piece `maxScore` bounds from the one-ring jump
allowance, and `prob_le_of_ae_eventually` with mesh probability bounds uniform
in the mesh index. No strips and no continuum `sSup` limit are used.
-/

module

public import TetrominoDeposition.Speed.AffineTails.EnFamily
public import TetrominoDeposition.Speed.AffineTails.FirstT0
public import TetrominoDeposition.Speed.AffineTails.PathCounts
public import TetrominoDeposition.Speed.AffineTails.RingFamily
public import TetrominoDeposition.Speed.AffineTails.LimitProb
public import TetrominoDeposition.Speed.AffineTails.Bridge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

def meshStep (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

def meshTime (n : ℕ) : Time := Real.toNNReal (meshStep n)

def meshGrid (s : Time) (n : ℕ) : Finset Time :=
  GridOf (meshTime n) (Nat.ceil ((s : ℝ) / meshStep n))

lemma meshStep_pos (n : ℕ) : 0 < meshStep n := by
  unfold meshStep
  positivity

lemma meshStep_le_one (n : ℕ) : meshStep n ≤ 1 := by
  unfold meshStep
  have hne : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact (div_le_iff₀ hne).mpr (by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith)

lemma meshTime_coe (n : ℕ) : ((meshTime n : Time) : ℝ) = meshStep n := by
  unfold meshTime
  exact Real.coe_toNNReal _ (le_of_lt (meshStep_pos n))

lemma meshStep_lt_of_gt {δsep : ℝ} (hδ : 0 < δsep) {N : ℕ} (hN : 1 / δsep < (N : ℝ)) {n : ℕ}
    (hn : N ≤ n) : meshStep n < δsep := by
  have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 1 / δsep < (n : ℝ) := lt_of_lt_of_le hN hnR
  have hm := mul_lt_mul_of_pos_right h1 hδ
  rw [div_mul_cancel₀ 1 (ne_of_gt hδ)] at hm
  unfold meshStep
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  nlinarith

lemma nat_floor_le_of_le {x : ℝ} {m : ℕ} (hx : x ≤ (m : ℝ)) : ⌊x⌋₊ ≤ m := by
  by_cases hx0 : 0 ≤ x
  · have h1 := Nat.floor_le hx0
    have h2 : (⌊x⌋₊ : ℝ) ≤ (m : ℝ) := le_trans h1 hx
    exact_mod_cast h2
  · rw [Nat.floor_of_nonpos (le_of_not_ge hx0)]
    exact Nat.zero_le m

set_option maxHeartbeats 1600000 in
lemma first_conj_of_hn (hn : NearbySlopes.{v}) :
    ∀ α : unitInterval, 0 < (α : ℝ) → ∀ u ν h : ℝ, 0 < h → h ≤ 1 →
    ∃ C c T₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ T₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
      (∀ θ : ℝ, |θ| ≤ h → velocity P N (marks ∘ B) (u + θ) = velocity P N (marks ∘ B) u + ν * θ) →
    ∀ T : ℝ, T₀ ≤ T → ∀ s : Time, (s : ℝ) ≤ T →
      let D := horizonScale (affineMean P N B u) T
      let g := velocity P N (marks ∘ B) u
      ∀ (m z : ℝ), 1 ≤ z →
        P.real {ω | ∃ (a : Time) (x y q : ℤ), a ≤ s ∧ m ≤ y ∧ (y : ℝ) ≤ m + D ∧
          passage (N ω) (marks (B ω)) a s x y = q ∧
          z * D < (q : ℝ) + u * ((x : ℝ) - y) - ((s : ℝ) - a) * g +
            h / 2 * |(x : ℝ) - y - ν * ((s : ℝ) - a)|} ≤ C * Real.exp (-(c * z)) := by
  intro α hα u ν h hh _hh1
  obtain ⟨C_N, hC_N, hd_spec⟩ := nearbySpec_of_hn hn
  obtain ⟨κ, C_b, C_thr, hκ1, hCb, hCthr, hchain_spec⟩ :=
    chainSetJ_real_le hα C_N hC_N u ν h hh
  obtain ⟨A, hA1, hA_spec⟩ := size_bound_const hα u
  have hκR : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ1
  have hCnum : 0 < 2 * C_b + C_N := by linarith
  set J0 : ℝ := 4 + 4 * (|u| + h) with hJ0_def
  set G0 : ℝ := 96 * Real.exp 1 * (1 + |u|) + |ν| * h with hG0_def
  have hJ0_pos : 0 < J0 := by rw [hJ0_def]; positivity
  have hG0_pos : 0 < G0 := by rw [hG0_def]; positivity
  have hJ0b : ∀ θ ∈ slopes2 h, 4 + 4 * |u + θ| ≤ J0 := by
    intro θ hθ
    rw [hJ0_def]
    exact four_add_le_jumpAllow hh hθ
  set Cb : ℝ := C_thr + 2 with hCb_def
  have hCb_pos : 0 < Cb := by rw [hCb_def]; linarith only [hCthr]
  set Cj : ℝ := 2 * Cb / h + 4 with hCj_def
  have hCj_pos : 0 < Cj := by
    rw [hCj_def]
    have h1 : 0 < 2 * Cb / h := div_pos (by linarith only [hCb_pos]) hh
    linarith only [h1]
  have hCj0 : 0 ≤ Cj := le_of_lt hCj_pos
  set c0 : ℕ := ⌈4 * Cj + 4⌉₊ with hc0_def
  have hc0 : 4 * Cj + 4 ≤ (c0 : ℝ) := by rw [hc0_def]; exact Nat.le_ceil _
  set B0 : ℝ := listBase c0 * (2 * C_b + C_N) with hB0_def
  have hB0_pos : 0 < B0 := mul_pos (listBase_pos c0) hCnum
  set M : ℝ := max 1 (max (J0 + 1 * G0) (4 * B0 + 1)) with hM_def
  have hM1 : (1 : ℝ) ≤ M := by rw [hM_def]; exact le_max_left _ _
  have hM_J0 : J0 + 1 * G0 ≤ M := by
    rw [hM_def]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hM_B0 : 4 * B0 + 1 ≤ M := by
    rw [hM_def]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
  set p : ℝ := (2 * C_b + C_N) / M with hp_def
  have hp_pos : 0 < p := by rw [hp_def]; exact div_pos hCnum hM0
  set q : ℝ := listBase c0 * p with hq_def
  have hq0 : 0 < q := by rw [hq_def]; exact mul_pos (listBase_pos c0) hp_pos
  have hq_half : q < 1 / 2 := by
    have hqe : q = B0 / M := by rw [hq_def, hp_def, hB0_def]; ring
    rw [hqe]
    apply (div_lt_iff₀ hM0).mpr
    linarith only [hM_B0, hB0_pos]
  have hq1 : q < 1 := by linarith only [hq_half]
  set alpha0 : ℝ := 1 / (Cb * (M + 1)) with halpha0_def
  have hden_pos : 0 < Cb * (M + 1) := mul_pos hCb_pos (by linarith)
  have halpha0_pos : 0 < alpha0 := by rw [halpha0_def]; exact div_pos one_pos hden_pos
  set K : ℝ := Cb * (M + 1) with hK_def
  have hK0 : 0 < K := by rw [hK_def]; exact hden_pos
  set Z₁ : ℝ := max 1 (max (K + 2) (4 / alpha0)) with hZ1_def
  have hZ1_one : (1 : ℝ) ≤ Z₁ := by rw [hZ1_def]; exact le_max_left _ _
  have hZ1_K : K + 2 ≤ Z₁ := by
    rw [hZ1_def]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hZ1_alpha : 4 / alpha0 ≤ Z₁ := by
    rw [hZ1_def]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  set T₀ : ℝ := firstT0 A M κ with hT₀_def
  have hT₀1 : 1 ≤ T₀ := by rw [hT₀_def]; exact firstT0_ge_one A M κ
  set C : ℝ := max (constOfQ 9 p q) (Real.exp (rateOfQ alpha0 q * Z₁)) with hC_def
  have hC1_pos : 0 < constOfQ 9 p q := constOfQ_pos (by norm_num) hp_pos hq0 hq1
  have hC_pos : 0 < C := lt_of_lt_of_le hC1_pos (by rw [hC_def]; exact le_max_left _ _)
  set c : ℝ := rateOfQ alpha0 q with hc_def
  have hc_pos : 0 < c := by rw [hc_def]; exact rateOfQ_pos halpha0_pos hq0 hq1
  refine ⟨C, c, T₀, hC_pos, hc_pos, hT₀1, ?_⟩
  intro S _ P _ N B hM hvel T hT s hs
  dsimp only
  have hT1 : (1 : ℝ) ≤ T := le_trans hT₀1 hT
  set D : ℝ := horizonScale (affineMean P N B u) T with hD_eq
  set g : ℝ := velocity P N (marks ∘ B) u with hg_eq
  have hD : 1 ≤ D := by rw [hD_eq]; exact horizonScale_ge_one hα hM u hT1
  have hg : g = velocity P N (marks ∘ B) u := hg_eq
  intro m z hz
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le one_pos hD
  have hz0 : (0 : ℝ) < z := lt_of_lt_of_le one_pos hz
  change P.real (firstEvent N B u ν h g D m z s) ≤ C * Real.exp (-(c * z))
  by_cases hs0 : s = 0
  · exact firstEvent_zero_bound hM u ν h g hD hz hC_pos s hs0
  set L : ℕ := ⌈M * D⌉₊ with hL_def
  have hL : M * D ≤ (L : ℝ) := by rw [hL_def]; exact Nat.le_ceil _
  have hLub : (L : ℝ) < M * D + 1 := by
    rw [hL_def]
    exact Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ M * D)
  have hL1r : (1 : ℝ) ≤ (L : ℝ) := by
    have hMD1 : (1 : ℝ) ≤ M * D := by
      have h1 := mul_le_mul_of_nonneg_left hD (le_of_lt hM0)
      linarith only [h1, hM1]
    linarith only [hMD1, hL]
  have hLnat : 1 ≤ L := by exact_mod_cast hL1r
  have hDL : D ≤ (L : ℝ) := by
    have hMDge : D ≤ M * D := by
      have h1 := mul_le_mul_of_nonneg_left hM1 (le_of_lt hD0)
      linarith only [h1]
    linarith only [hMDge, hL]
  have hsh : ∀ t, |(shAtFloor ν t : ℝ) - ν * (t : ℝ)| ≤ 1 := shAtFloor_abs ν
  have hG0b : ∀ θ ∈ slopes2 h, |velocity P N (marks ∘ B) u + ν * θ| ≤ G0 := by
    intro θ hθ
    rw [hG0_def]
    exact abs_drift_le hα hM u ν h θ (slopes2_abs_le hh hθ)
  have hG0nn : (0 : ℝ) ≤ G0 := le_of_lt hG0_pos
  have hDpow : D ≤ A * T ^ ((5 : ℝ) / 8) := by
    rw [hD_eq]
    exact (hA_spec S P N B hM).2.2.2 T hT1
  have hT_first : firstT0 A M κ ≤ T := by rw [← hT₀_def]; exact hT
  have hshor_s : (s : ℝ) ≤ T ∧ (s : ℝ) + (κ : ℝ) * (L : ℝ) ≤ 2 * T :=
    ⟨hs, firstT0_hor hA1 hM1 hκR hT_first hDpow hLub (s : ℝ) hs⟩
  have hydefAt : ∀ t' i, i * (L : ℤ) - shAtFloor ν t' ∈ boxAt L (shAtFloor ν t') i := by
    intro t' i
    rw [mem_boxAt_iff]
    have hLpos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hLnat
    constructor <;> nlinarith
  have hJne : ∀ t' i, (boxAt L (shAtFloor ν t') i).Nonempty :=
    fun t' i => ⟨i * (L : ℤ) - shAtFloor ν t', hydefAt t' i⟩
  have hBcard : ∀ t' i, ((boxAt L (shAtFloor ν t') i).card : ℝ) ≤ (L : ℝ) + 1 :=
    fun t' i => boxAt_card_real hLnat (shAtFloor ν t') i
  have hBdist : ∀ t' i, ∀ y' ∈ boxAt L (shAtFloor ν t') i,
      |((y' : ℝ)) - ((i * (L : ℤ) - shAtFloor ν t' : ℤ) : ℝ)| ≤ (L : ℝ) :=
    fun t' i y' hy' => boxAt_dist hLnat (shAtFloor ν t') i hy'
  have hCand_le_c : ∀ (Gf : Finset Time) (t' c' : Time), c' ∈ candOn T κ L Gf t' → c' ≤ t' :=
    fun Gf t' c' hc => mem_candOn_le hc
  have hCand_hor_c : ∀ (Gf : Finset Time) (t' : Time), (∃ c', c' ∈ candOn T κ L Gf t') →
      (t' : ℝ) ≤ T ∧ (t' : ℝ) + (κ : ℝ) * (L : ℝ) ≤ 2 * T := by
    intro Gf t' ⟨c', hc⟩
    exact candOn_hor_of_mem hc
  by_cases hzZ : Z₁ ≤ z
  · have hzZ1 : 1 ≤ z := le_trans hZ1_one hzZ
    set k0 : ℕ := ⌊alpha0 * z - 2⌋₊ with hk0_def
    have hk0lt := Nat.lt_floor_add_one (alpha0 * z - 2)
    rw [← hk0_def] at hk0lt
    have hk0lo : alpha0 * z - 3 ≤ (k0 : ℝ) := by linarith only [hk0lt]
    have halpha_z4 : 4 ≤ alpha0 * z := by
      have h4z : 4 / alpha0 ≤ z := le_trans hZ1_alpha hzZ
      have hdiv := (div_le_iff₀ halpha0_pos).mp h4z
      linarith only [hdiv]
    have hk0ge1 : 1 ≤ k0 := by
      rw [hk0_def]
      apply Nat.le_floor
      rw [Nat.cast_one]
      linarith only [halpha_z4]
    have hIh_card : (headLabels L (shAtFloor ν s) m).card = 9 := headLabels_card L (shAtFloor ν s) m
    have hIh_pos : (0 : ℝ) < ((headLabels L (shAtFloor ν s) m).card : ℝ) := by
      rw [hIh_card]
      norm_num
    have hBsc_pos : (0 : ℝ) < ((C_thr + 1) * (L : ℝ) + (J0 + 1 * G0)) := by
      have hRpos : (0 : ℝ) < (C_thr + 1) * (L : ℝ) := mul_pos (by linarith) (by linarith)
      have hJpos : (0 : ℝ) < J0 + 1 * G0 := by linarith only [hJ0_pos, hG0_pos]
      linarith only [hRpos, hJpos]
    have hBsc0 : (0 : ℝ) ≤ ((C_thr + 1) * (L : ℝ) + (J0 + 1 * G0)) := le_of_lt hBsc_pos
    have hBscCb : ((C_thr + 1) * (L : ℝ) + (J0 + 1 * G0)) ≤ Cb * (L : ℝ) := by
      have hJ0_leL : J0 + 1 * G0 ≤ (L : ℝ) := by
        have hMDge : M ≤ M * D := by
          have h1 := mul_le_mul_of_nonneg_left hD (le_of_lt hM0)
          linarith only [h1]
        linarith only [hL, hMDge, hM_J0]
      calc ((C_thr + 1) * (L : ℝ) + (J0 + 1 * G0)) ≤ (C_thr + 1) * (L : ℝ) + (L : ℝ) := by linarith only [hJ0_leL]
        _ = (C_thr + 2) * (L : ℝ) := by ring
        _ = Cb * (L : ℝ) := by rw [hCb_def]
    have hL_bound : (L : ℝ) ≤ (M + 1) * D := by nlinarith only [hLub, hD]
    have hBscK : ((C_thr + 1) * (L : ℝ) + (J0 + 1 * G0)) ≤ K * D := by
      calc ((C_thr + 1) * (L : ℝ) + (J0 + 1 * G0)) ≤ Cb * (L : ℝ) := hBscCb
        _ ≤ Cb * ((M + 1) * D) := mul_le_mul_of_nonneg_left hL_bound (le_of_lt hCb_pos)
        _ = K * D := by rw [hK_def]; ring
    have hαK : alpha0 * K = 1 := by
      rw [halpha0_def]
      exact div_mul_cancel₀ 1 (ne_of_gt hK0)
    have hα0_le : alpha0 ≤ D / ((C_thr + 1) * (L : ℝ) + (J0 + 1 * G0)) := by
      apply (le_div_iff₀ hBsc_pos).mpr
      have hmul := mul_le_mul_of_nonneg_left hBscK (le_of_lt halpha0_pos)
      have heq : alpha0 * (K * D) = D := by rw [← mul_assoc, hαK, one_mul]
      rwa [heq] at hmul
    have hzDBsc : ((C_thr + 1) * (L : ℝ) + (J0 + 1 * G0)) < z * D := by
      apply lt_of_le_of_lt hBscK
      apply mul_lt_mul_of_pos_right _ hD0
      linarith only [hZ1_K, hzZ]
    have hEB : ∀ n : ℕ, P.real ((enSet (candOn T κ L (meshGrid s n)) (fun t' i c => fstopJ P N B readScores u ν h ((C_thr + 1) * (L : ℝ)) (boxAt L (shAtFloor ν t') i) (candOn T κ L (meshGrid s n)) t' c) s k0 ((meshGrid s n).card) (labelVfun Cj) (headLabels L (shAtFloor ν s) m))) ≤ C * Real.exp (-(c * z)) := by
      intro n
      have hchain_p_local : ∀ l : List ℤ,
          P.real (chainSet (candOn T κ L (meshGrid s n)) (fun t' i c =>
            fstopJ P N B readScores u ν h ((C_thr + 1) * (L : ℝ)) (boxAt L (shAtFloor ν t') i) (candOn T κ L (meshGrid s n)) t' c) s l) ≤ p ^ l.length := by
        intro l
        exact hchain_spec S P N B hM hd_spec readScores scores_meas
          (fun n' hn' he' b => scores_eq hn' he' b) hvel hM1 hT1 hD hD_eq hL hLub hLnat
          (candOn T κ L (meshGrid s n)) (hCand_le_c (meshGrid s n)) (hCand_hor_c (meshGrid s n))
          (fun t' i => boxAt L (shAtFloor ν t') i) (fun t' i => i * (L : ℤ) - shAtFloor ν t')
          (fun t' i => i * (L : ℤ) - shAtFloor ν t') hBcard hBdist hydefAt s l
      have hVfun : ∀ m' ∈ Finset.Icc k0 ((meshGrid s n).card),
          (labelVfun Cj) m' ≤ c0 * m' := by
        intro m' hm'
        apply labelVfun_le_c0_mul hCj0 hc0
        exact le_trans hk0ge1 (Finset.mem_Icc.mp hm').1
      have hprob := enSet_prob_le_exp P (candOn T κ L (meshGrid s n)) (fun t' i c => fstopJ P N B readScores u ν h ((C_thr + 1) * (L : ℝ)) (boxAt L (shAtFloor ν t') i) (candOn T κ L (meshGrid s n)) t' c) s k0 ((meshGrid s n).card) c0
        (labelVfun Cj) (headLabels L (shAtFloor ν s) m) p q hp_pos hq0 hq1 hq_def hIh_pos alpha0 z halpha0_pos hk0lo
        hchain_p_local hVfun
      rw [hIh_card] at hprob
      have hC1_le : constOfQ 9 p q * Real.exp (-(rateOfQ alpha0 q * z)) ≤
          C * Real.exp (-(c * z)) := by
        have hC_le : constOfQ 9 p q ≤ C := by rw [hC_def]; exact le_max_left _ _
        rw [hc_def]
        exact mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
      exact le_trans hprob hC1_le
    have hEm : ∀ n : ℕ, MeasurableSet ((enSet (candOn T κ L (meshGrid s n)) (fun t' i c => fstopJ P N B readScores u ν h ((C_thr + 1) * (L : ℝ)) (boxAt L (shAtFloor ν t') i) (candOn T κ L (meshGrid s n)) t' c) s k0 ((meshGrid s n).card) (labelVfun Cj) (headLabels L (shAtFloor ν s) m))) := by
      intro n
      apply enSet_measurable
      intro t' i c'
      exact fstopJ_amb_meas scores_meas hM u ν h ((C_thr + 1) * (L : ℝ))
        (boxAt L (shAtFloor ν t') i) (hJne t' i) (candOn T κ L (meshGrid s n)) t' c'
    have hae : ∀ᵐ ω ∂P, ω ∈ firstEvent N B u ν h g D m z s →
        ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ω ∈ ((enSet (candOn T κ L (meshGrid s n)) (fun t' i c => fstopJ P N B readScores u ν h ((C_thr + 1) * (L : ℝ)) (boxAt L (shAtFloor ν t') i) (candOn T κ L (meshGrid s n)) t' c) s k0 ((meshGrid s n).card) (labelVfun Cj) (headLabels L (shAtFloor ν s) m))) := by
      filter_upwards [search_event (cell_inputs hM).1] with ω hω hE
      simp only [firstEvent, Set.mem_ofPred_eq] at hE
      obtain ⟨a, x, y, q0, has, hy1, hy2, hpass, hinner⟩ := hE
      have hinnerW : z * D < innerW u ν g h a s x y q0 := hinner
      obtain ⟨I_fin, Yp_fin, δsep, hδsep, hYp_spec, hBox_sp, hshort_sp⟩ :=
        exists_label_fin_and_ring_sep (P := P) (N := N) (B := B) hLnat has (ν := ν) ω hpass hω.1 hω.2 h
      obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / δsep)
      refine ⟨N0, fun n hn => ?_⟩
      have hδn0 : 0 < meshStep n := meshStep_pos n
      have hδn_lt : meshStep n < δsep := meshStep_lt_of_gt hδsep hN0 hn
      have hδn_le1 : meshStep n ≤ 1 := meshStep_le_one n
      have hgrid_next_all : ∀ t', t' ≤ s → ∀ x0 : ℝ, 0 ≤ x0 → x0 + meshStep n ≤ (t' : ℝ) →
          ∃ g0 : Time, g0 ∈ candOn T κ L (meshGrid s n) t' ∧ x0 < (g0 : ℝ) ∧ (g0 : ℝ) ≤ x0 + meshStep n := by
        intro t' hts' x0 hx0 hxδ
        have htor := horizon_safe_of_le hts' hshor_s
        have htsR : (t' : ℝ) ≤ (s : ℝ) := by exact_mod_cast hts'
        have hG_t' : (t' : ℝ) / meshStep n ≤ ((Nat.ceil ((s : ℝ) / meshStep n)) : ℝ) := by
          have h1 : (t' : ℝ) / meshStep n ≤ (s : ℝ) / meshStep n :=
            div_le_div_of_nonneg_right htsR (le_of_lt hδn0)
          have h2 := Nat.le_ceil ((s : ℝ) / meshStep n)
          linarith only [h1, h2]
        exact hgrid_next_candOn (st := meshTime n) (G := Nat.ceil ((s : ℝ) / meshStep n))
          (meshTime_coe n) hδn0 htor.1 htor.2 hG_t' x0 hx0 hxδ
      have hR0 : (0 : ℝ) < (C_thr + 1) * (L : ℝ) := mul_pos (by linarith only [hCthr]) (by linarith only [hL1r])
      obtain ⟨i_0, hi_0P, hi_0y⟩ := hBox_sp s (le_refl s) y (hYp_spec s (le_refl s) has y q0 hpass)
      obtain ⟨ps, l_prob, cs, e, hPC, htr, hmap, he_len, hl_le_K, hmax⟩ :=
        greedy_path_cover (P := P) (N := N) (B := B) (read := readScores) (Grid := meshGrid s n)
          (fun n' hn' he' b => scores_eq hn' he' b)
          u ν h ((C_thr + 1) * (L : ℝ)) J0 G0 1 (meshStep n)
          hR0 hG0nn hδn_le1 hJ0b hG0b
          (candOn T κ L (meshGrid s n)) (hCand_le_c (meshGrid s n)) (fun t' c' hc => mem_candOn_grid (Grid := meshGrid s n) hc)
          (s_top := s) ω (fun t' i => boxAt L (shAtFloor ν t') i) (fun i => i ∈ I_fin) (fun z' => z' ∈ Yp_fin)
          (a_fix := a) (x_fix := x)
          (fun t' ht's hat' z' qz hpz => hYp_spec t' ht's hat' z' qz hpz)
          (fun t' ht's y' hyP => hBox_sp t' ht's y' hyP)
          hω.1 hω.2 hgrid_next_all
          (fun t' i ht's hiI => hshort_sp (meshStep n) hδn_lt t' i ht's hiI)
          ((meshGrid s n).card) s i_0 y q0 has (le_refl s) hi_0y hi_0P
          hpass
          (by apply Finset.card_le_card; intro gg hgg; exact (Finset.mem_filter.mp hgg).1)
      have hcm : ω ∈ chainSet (candOn T κ L (meshGrid s n)) (fun t' i c => fstopJ P N B readScores u ν h ((C_thr + 1) * (L : ℝ)) (boxAt L (shAtFloor ν t') i) (candOn T κ L (meshGrid s n)) t' c) s l_prob := chainSet_of_chainTrace htr
      obtain ⟨hhead_m, hl1, hm_low, hVnat⟩ :=
        path_label_bounds (P := P) (N := N) (B := B) (read := readScores)
          (fun n' hn' he' b => scores_eq hn' he' b) hh hBsc0 hBsc_pos hCb_pos hD hzZ1
          hLnat hsh (fun t' i => rfl) ω hω.1 hω.2 hg hPC hmap he_len hmax hinnerW
          hBscCb hzDBsc hy1 hy2 hDL
      have hmem_lists : l_prob ∈ S_lists (l_prob.length - 1)
          ((labelVfun Cj) (l_prob.length - 1)) (headLabels L (shAtFloor ν s) m) := by
        apply mem_S_lists_of_spec
        · omega
        · exact hhead_m
        · exact hVnat
      apply (mem_enSet_iff).mpr
      refine ⟨l_prob.length - 1, ?_, l_prob, hmem_lists, hcm⟩
      apply Finset.mem_Icc.mpr
      have hαz : alpha0 * z ≤ (D / ((C_thr + 1) * (L : ℝ) + (J0 + 1 * G0))) * z :=
        mul_le_mul_of_nonneg_right hα0_le (le_of_lt hz0)
      have hxle : alpha0 * z - 2 ≤ ((l_prob.length - 1 : ℕ) : ℝ) := by linarith only [hαz, hm_low]
      have hk0m_nat : k0 ≤ l_prob.length - 1 := by
        rw [hk0_def]
        exact nat_floor_le_of_le hxle
      constructor
      · exact hk0m_nat
      · omega
    exact prob_le_of_ae_eventually P hEm hEB hae
  · have hz_lt : z < Z₁ := lt_of_not_ge hzZ
    have hprob1 : P.real (firstEvent N B u ν h g D m z s) ≤ 1 := measureReal_le_one
    have hCexp : Real.exp (c * Z₁) ≤ C := by
      rw [hC_def, hc_def]
      exact le_max_right _ _
    have hmul : Real.exp (c * Z₁) * Real.exp (-(c * z)) ≤ C * Real.exp (-(c * z)) :=
      mul_le_mul_of_nonneg_right hCexp (Real.exp_pos _).le
    have hprod_eq : Real.exp (c * Z₁) * Real.exp (-(c * z)) = Real.exp (c * Z₁ - c * z) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    have harg : 0 ≤ c * Z₁ - c * z := by
      have h1 := mul_le_mul_of_nonneg_left (le_of_lt hz_lt) (le_of_lt hc_pos)
      linarith only [h1]
    have h1exp : (1 : ℝ) ≤ Real.exp (c * Z₁) * Real.exp (-(c * z)) := by
      rw [hprod_eq]
      exact Real.one_le_exp_iff.mpr harg
    linarith only [hprob1, hmul, h1exp]

end AffineTails
end TetrominoDeposition.Speed
