/-
Le Chen. Unit (iii) AffineTails lower tail: uniform fine grid on `[0, s]`,
lower bound on the suffix window score at a first stop, and induction giving
`(1/4)^n` for the low window score at threshold `n * (2 * K)` from the one-stop
`1/4` bound and `low_iter_prefix_reads`.
-/

module

public import TetrominoDeposition.Speed.AffineTails.LTLowIterP
public import TetrominoDeposition.Speed.AffineTails.PieceBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

def ugrid (s : ℝ) (m : ℕ) : Finset ℝ :=
  (Finset.range (m + 2)).image (fun k : ℕ => (k : ℝ) * s / ((m : ℝ) + 1))

lemma exists_ugrid_mesh {s K : ℝ} (hs : 0 < s) (hK : 0 < K) (v : ℝ) :
    ∃ m : ℕ, 0 ∈ ugrid s m ∧ s ∈ ugrid s m ∧ (∀ p ∈ ugrid s m, p ∈ Set.Icc 0 s) ∧
      ∀ p ∈ ugrid s m, 0 < p → ∃ q ∈ ugrid s m, q < p ∧ (p - q) * v ≤ K := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt (s * |v| / K)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hδpos : (0 : ℝ) < s / ((m : ℝ) + 1) := div_pos hs hm1
  have hmem_iff : ∀ p : ℝ, p ∈ ugrid s m ↔ ∃ k : ℕ, k < m + 2 ∧ (k : ℝ) * s / ((m : ℝ) + 1) = p := by
    intro p
    simp [ugrid, Finset.mem_image, Finset.mem_range]
  have hval : ∀ k : ℕ, (k : ℝ) * s / ((m : ℝ) + 1) = (k : ℝ) * (s / ((m : ℝ) + 1)) := by
    intro k
    ring
  have h0mem : (0 : ℝ) ∈ ugrid s m := by
    rw [hmem_iff]
    exact ⟨0, by omega, by simp⟩
  have hsmem : s ∈ ugrid s m := by
    rw [hmem_iff]
    refine ⟨m + 1, by omega, ?_⟩
    push_cast
    exact mul_div_cancel_left₀ s (ne_of_gt hm1)
  have hbounds : ∀ p ∈ ugrid s m, p ∈ Set.Icc 0 s := by
    intro p hp
    obtain ⟨k, hk, hkp⟩ := (hmem_iff p).mp hp
    have hkle : (k : ℝ) ≤ (m : ℝ) + 1 := by
      have hk1 : k ≤ m + 1 := by omega
      exact_mod_cast hk1
    constructor
    · rw [← hkp]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hs.le) hm1.le
    · rw [← hkp]
      apply (div_le_iff₀ hm1).mpr
      have hmul := mul_le_mul_of_nonneg_right hkle hs.le
      calc (k : ℝ) * s ≤ ((m : ℝ) + 1) * s := hmul
        _ = s * ((m : ℝ) + 1) := by ring
  have hmesh : ∀ p ∈ ugrid s m, 0 < p →
      ∃ q ∈ ugrid s m, q < p ∧ (p - q) * v ≤ K := by
    intro p hp hp0
    let F : Finset ℝ := (ugrid s m).filter (fun r => r < p)
    have h0F : (0 : ℝ) ∈ F := Finset.mem_filter.mpr ⟨h0mem, hp0⟩
    have hFne : F.Nonempty := ⟨0, h0F⟩
    set q : ℝ := F.max' hFne with hq_def
    have hqF : q ∈ F := F.max'_mem hFne
    have hqG : q ∈ ugrid s m := (Finset.mem_filter.mp hqF).1
    have hqp : q < p := (Finset.mem_filter.mp hqF).2
    obtain ⟨kp, hkp_mem, hpeq⟩ := (hmem_iff p).mp hp
    obtain ⟨kq, hkq_mem, hqeq⟩ := (hmem_iff q).mp hqG
    have hkp_lt : kp < m + 2 := hkp_mem
    rw [hval kp] at hpeq
    rw [hval kq] at hqeq
    have hkr_mul : (kq : ℝ) * (s / ((m : ℝ) + 1)) < (kp : ℝ) * (s / ((m : ℝ) + 1)) := by
      rw [hqeq, hpeq]
      exact hqp
    have hkr_lt : (kq : ℝ) < (kp : ℝ) := by
      by_contra hnot
      have hle0 : (kp : ℝ) ≤ (kq : ℝ) := le_of_not_gt hnot
      have hm2 := mul_le_mul_of_nonneg_right hle0 hδpos.le
      linarith only [hm2, hkr_mul]
    have hkq_lt_nat : kq < kp := by exact_mod_cast hkr_lt
    have hkq1_le : kq + 1 ≤ kp := Nat.succ_le_of_lt hkq_lt_nat
    have hk1_range : kq + 1 < m + 2 := by omega
    have hcast : (kq : ℝ) + 1 ≤ (kp : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hkq1_le
      push_cast at h
      exact h
    have hmulz := mul_le_mul_of_nonneg_right hcast hδpos.le
    have hz1_le_p : ((kq : ℝ) + 1) * (s / ((m : ℝ) + 1)) ≤ p := by
      rw [← hpeq]
      nlinarith only [hmulz]
    have hz1_mem_u : ((kq : ℝ) + 1) * (s / ((m : ℝ) + 1)) ∈ ugrid s m := by
      have hraw : ((kq + 1 : ℕ) : ℝ) * s / ((m : ℝ) + 1) ∈ ugrid s m := by
        rw [hmem_iff]
        exact ⟨kq + 1, hk1_range, rfl⟩
      have heq1 : ((kq + 1 : ℕ) : ℝ) * s / ((m : ℝ) + 1) =
          ((kq : ℝ) + 1) * (s / ((m : ℝ) + 1)) := by
        push_cast
        ring
      rwa [heq1] at hraw
    have hp_le_z1 : p ≤ ((kq : ℝ) + 1) * (s / ((m : ℝ) + 1)) := by
      by_contra hnot
      have hnot' : ((kq : ℝ) + 1) * (s / ((m : ℝ) + 1)) < p := lt_of_not_ge hnot
      have hz1_F : ((kq : ℝ) + 1) * (s / ((m : ℝ) + 1)) ∈ F :=
        Finset.mem_filter.mpr ⟨hz1_mem_u, hnot'⟩
      have hle0 := F.le_max' _ hz1_F
      have hle : ((kq : ℝ) + 1) * (s / ((m : ℝ) + 1)) ≤ q := hle0
      rw [← hqeq] at hle
      nlinarith only [hle, hδpos]
    have heq_p : p = ((kq : ℝ) + 1) * (s / ((m : ℝ) + 1)) := le_antisymm hp_le_z1 hz1_le_p
    have hpq_eq : p - q = s / ((m : ℝ) + 1) := by
      rw [heq_p, ← hqeq]
      ring
    refine ⟨q, hqG, hqp, ?_⟩
    rw [hpq_eq]
    have hmeshK : s * |v| ≤ K * ((m : ℝ) + 1) := by
      have h1 : s * |v| < (m : ℝ) * K := (div_lt_iff₀ hK).mp hm
      have h2 : (m : ℝ) * K ≤ K * ((m : ℝ) + 1) := by
        nlinarith only [hK.le]
      linarith only [h1, h2]
    rcases le_total 0 v with hv | hv
    · have hstep : (s / ((m : ℝ) + 1)) * v ≤ (s / ((m : ℝ) + 1)) * |v| :=
        mul_le_mul_of_nonneg_left (le_abs_self v) hδpos.le
      have hform : (s / ((m : ℝ) + 1)) * |v| = (s * |v|) / ((m : ℝ) + 1) := by ring
      rw [hform] at hstep
      exact hstep.trans ((div_le_iff₀ hm1).mpr hmeshK)
    · have hle : (s / ((m : ℝ) + 1)) * v ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hδpos.le hv
      exact hle.trans hK.le
  exact ⟨m, h0mem, hsmem, hbounds, hmesh⟩

section LowIter

variable {α : unitInterval} {S : Type v} [MeasurableSpace S] {P : Measure S}
  [IsProbabilityMeasure P] {N : S → Counts} {B : S → Bits} {read : Counts × Marks → ScoreField}

lemma low_first_lower_w (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν : ℝ) (y : ℤ) {K s_d : ℝ} (hK : 0 < K) {e0 : Time} (hse : s_d ≤ (e0 : ℝ))
    {G : Finset ℝ} (hG : ∀ q ∈ G, q ∈ Set.Icc 0 s_d)
    (hprev : ∀ p ∈ G, 0 < p → ∃ q ∈ G, q < p ∧ (p - q) * velocity P N (marks ∘ B) u ≤ K)
    {p : ℝ} (hpG : p ∈ G) {ω : S} (hω : good (N ω) ∧ exactDepth (N ω))
    (hstop : ω ∈ gFirst (fun q : ↥G => {ω' : S |
      wScoreR P N B read u ν 0 y (wCT (Real.toNNReal ((e0 : ℝ) - q.val)) e0) ω' < -K}) ⟨p, hpG⟩) :
    -(2 * K) ≤ wScoreR P N B read u ν 0 y
      (wCT (Real.toNNReal ((e0 : ℝ) - p)) e0) ω := by
  have hpI := hG p hpG
  by_cases hpz : p = 0
  · subst hpz
    have hw : Real.toNNReal ((e0 : ℝ) - 0) = e0 := by
      rw [sub_zero, Real.toNNReal_coe]
    rw [hw, wScoreR_eq_zero_of_wCT_right (P := P) (N := N) (B := B) hread_eq u ν 0 y e0 ω hω.1 hω.2]
    linarith only [hK]
  · have hp_pos : 0 < p := lt_of_le_of_ne hpI.1 (Ne.symm hpz)
    obtain ⟨q, hqG, hqp, hmesh⟩ := hprev p hpG hp_pos
    have hqI := hG q hqG
    have hlt_sub : (⟨q, hqG⟩ : ↥G) < (⟨p, hpG⟩ : ↥G) := hqp
    have hnotmem := hstop.2 ⟨q, hqG⟩ hlt_sub
    have hnonstop : -K ≤ wScoreR P N B read u ν 0 y
        (wCT (Real.toNNReal ((e0 : ℝ) - q)) e0) ω := le_of_not_gt hnotmem
    have hqe : Real.toNNReal ((e0 : ℝ) - q) ≤ e0 := cs_le_end e0 hqI.1
    have hqp_time : Real.toNNReal ((e0 : ℝ) - p) ≤ Real.toNNReal ((e0 : ℝ) - q) :=
      Real.toNNReal_mono (by linarith only [hqp])
    have hstep := wScoreR_low_step_le (P := P) (N := N) (B := B) hread_eq u ν y hqp_time hqe hω
    have hq_coe := cs_coe_real e0 (le_trans hqI.2 hse)
    have hp_coe := cs_coe_real e0 (le_trans hpI.2 hse)
    rw [hq_coe, hp_coe] at hstep
    have hdiff : ((e0 : ℝ) - q) - ((e0 : ℝ) - p) = p - q := by ring
    rw [hdiff] at hstep
    linarith only [hnonstop, hstep, hmesh]

lemma lowD_zero_prob_le (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hM : MarkedClocks α P N B) (u ν : ℝ) (y : ℤ) (e0 : Time) {R : ℝ} (hR : 0 ≤ R) :
    P.real {ω : S | wScoreR P N B read u ν 0 y (wCT e0 e0) ω < -R} ≤ 0 := by
  have hae : ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω) := search_event (cell_inputs hM).1
  have hle : P.real {ω : S | wScoreR P N B read u ν 0 y (wCT e0 e0) ω < -R} ≤ P.real (∅ : Set S) := by
    apply real_le_of_ae_subset P
    filter_upwards [hae] with ω hω hmem
    rw [wScoreR_eq_zero_of_wCT_right (P := P) (N := N) (B := B) hread_eq u ν 0 y e0 ω hω.1 hω.2] at hmem
    change (0 : ℝ) < -R at hmem
    linarith only [hmem, hR]
  rw [measureReal_empty] at hle
  exact hle

set_option maxHeartbeats 800000 in
lemma low_iter_w (hα : 0 < (α : ℝ))
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hM : MarkedClocks α P N B) (u ν : ℝ) {r K T : ℝ} (hK : 0 < K)
    (hOne : ∀ (y0 : ℤ) (e0 : Time), (e0 : ℝ) ≤ T → ∀ (s' : ℝ), 0 ≤ s' → s' ≤ (e0 : ℝ) →
      ∀ (G : Finset ℝ), (∀ p ∈ G, p ∈ Set.Icc 0 s') →
        P.real (⋃ p : ↥G, {ω : S |
          wScoreR P N B read u ν 0 y0 (wCT (Real.toNNReal ((e0 : ℝ) - p.val)) e0) ω < -K}) ≤ 1 / 4)
    (n : ℕ) :
    ∀ (e0 : Time) (s_d : ℝ), s_d ∈ Set.Icc 0 r → s_d ≤ (e0 : ℝ) → (e0 : ℝ) ≤ T → ∀ (y : ℤ),
      P.real {ω : S |
        wScoreR P N B read u ν 0 y (wCT (Real.toNNReal ((e0 : ℝ) - s_d)) e0) ω <
          -((n : ℝ) * (2 * K))} ≤ (1 / 4 : ℝ) ^ n := by
  classical
  induction n with
  | zero =>
    intro e0 s_d hs_mem hse he0T y
    simp only [Nat.cast_zero, zero_mul, neg_zero, pow_zero]
    exact measureReal_le_one
  | succ n ih =>
    intro e0 s_d hs_mem hse he0T y
    have hM0 : (0 : ℝ) ≤ (n : ℝ) * (2 * K) := by positivity
    have hK0 : (0 : ℝ) ≤ K := hK.le
    by_cases hs0z : s_d = 0
    · subst hs0z
      rw [sub_zero, Real.toNNReal_coe]
      have hz := lowD_zero_prob_le (P := P) (N := N) (B := B) (read := read) hread_eq hM u ν y e0
        (R := ((n + 1 : ℕ) : ℝ) * (2 * K)) (by positivity)
      exact le_trans hz (by positivity)
    · have hspos : 0 < s_d := lt_of_le_of_ne hs_mem.1 (Ne.symm hs0z)
      obtain ⟨m, h0G, hsG, hG, hmesh⟩ :=
        exists_ugrid_mesh hspos hK (velocity P N (marks ∘ B) u)
      set G : Finset ℝ := ugrid s_d m with hG_def
      let X := ltDiagram α hα P N B hM
      let Afun : ↥G → Set S := fun p => {ω : S |
        wScoreR P N B read u ν 0 y (wCT (Real.toNNReal ((e0 : ℝ) - p.val)) e0) ω < -K}
      have hAeq (q : ↥G) : Afun q = {ω : S |
          wScoreR P N B read u ν 0 y (wCT (Real.toNNReal ((e0 : ℝ) - q.val)) e0) ω < -K} := rfl
      let Dfull : Set S := {ω : S |
        wScoreR P N B read u ν 0 y (wCT (Real.toNNReal ((e0 : ℝ) - s_d)) e0) ω <
          -((n : ℝ) * (2 * K) + 2 * K)}
      have hreads (p : ↥G) : X.Reads
          (X.future ((α : ℝ) * ((Real.toNNReal ((e0 : ℝ) - p.val) : Time) : ℝ))) (gFirst Afun p) := by
        apply gFirst_reads (A := Afun) p
        intro q hq
        have hqI := hG q.val q.property
        have hpI := hG p.val p.property
        have hqR : (q.val : ℝ) ≤ (p.val : ℝ) := hq
        have hq_le_end : Real.toNNReal ((e0 : ℝ) - q.val) ≤ e0 := cs_le_end e0 hqI.1
        have hcut0 : (0 : ℝ) ≤ ((Real.toNNReal ((e0 : ℝ) - p.val) : Time) : ℝ) := by
          positivity
        have hc_le : ((Real.toNNReal ((e0 : ℝ) - p.val) : Time) : ℝ) ≤
            ((Real.toNNReal ((e0 : ℝ) - q.val) : Time) : ℝ) := by
          rw [cs_coe_real e0 (le_trans hpI.2 hse), cs_coe_real e0 (le_trans hqI.2 hse)]
          linarith only [hqR]
        exact wCT_lt_reads_future hread_eq hM u ν (-K) y hq_le_end hcut0 hc_le
      have hsum : P.real Dfull ≤ (1 / 4 : ℝ) ^ n * P.real (⋃ p : ↥G, Afun p) := by
        apply gStop_sum (P := P) (A' := Afun) (D := Dfull) (C := (1 / 4 : ℝ) ^ n)
        · intro p
          exact (hreads p).nullSet (X.clock_cut lineInput.{v} _).2.1
        · refine Filter.Eventually.of_forall (fun ω hD => ?_)
          have hDA : ω ∈ Afun ⟨s_d, hsG⟩ := by
            rw [hAeq]
            change wScoreR P N B read u ν 0 y (wCT (Real.toNNReal ((e0 : ℝ) - s_d)) e0) ω < -K
            change wScoreR P N B read u ν 0 y (wCT (Real.toNNReal ((e0 : ℝ) - s_d)) e0) ω <
              -((n : ℝ) * (2 * K) + 2 * K) at hD
            linarith only [hD, hM0, hK]
          have hmemU : ω ∈ ⋃ p : ↥G, Afun p := Set.mem_iUnion.mpr ⟨⟨s_d, hsG⟩, hDA⟩
          have hmemF : ω ∈ ⋃ p : ↥G, gFirst Afun p := by
            rw [gFirst_cover Afun]
            exact hmemU
          obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hmemF
          exact ⟨p, hp⟩
        · intro p
          have hpI := hG p.val p.property
          have hce : Real.toNNReal ((e0 : ℝ) - p.val) ≤ e0 := cs_le_end e0 hpI.1
          set c_p : Time := Real.toNNReal ((e0 : ℝ) - p.val) with hcp_def
          have cpcoe : (c_p : ℝ) = (e0 : ℝ) - p.val := cs_coe_real e0 (le_trans hpI.2 hse)
          have ha : X.Reads (X.future ((α : ℝ) * (c_p : ℝ))) (gFirst Afun p) := hreads p
          have hs_ae : ∀ᵐ ω ∂P, ω ∈ gFirst Afun p →
              -(2 * K) ≤ wScoreR P N B read u ν 0 y (wCT c_p e0) ω := by
            filter_upwards [search_event (cell_inputs hM).1] with ω hω hg
            have hg' : ω ∈ gFirst (fun q : ↥G => {ω' : S |
                wScoreR P N B read u ν 0 y (wCT (Real.toNNReal ((e0 : ℝ) - q.val)) e0) ω' < -K})
                ⟨p.val, p.property⟩ := hg
            exact low_first_lower_w (P := P) (N := N) (B := B) (read := read)
              hread_eq u ν y hK hse hG hmesh p.property hω hg'
          have hi_pre : ∀ x : ℤ, P.real {ω : S |
              wScoreR P N B read u ν 0 x (wCT (Real.toNNReal ((e0 : ℝ) - s_d)) c_p) ω <
                -((n : ℝ) * (2 * K))} ≤ (1 / 4 : ℝ) ^ n := by
            intro x
            have hsr : s_d - p.val ∈ Set.Icc 0 r := by
              constructor
              · linarith only [hpI.2]
              · linarith only [hpI.1, hs_mem.2]
            have hsr_le : s_d - p.val ≤ (c_p : ℝ) := by
              rw [cpcoe]
              linarith only [hse]
            have hc_leT : (c_p : ℝ) ≤ T := by
              rw [cpcoe]
              linarith only [hpI.1, he0T]
            have hih := ih c_p (s_d - p.val) hsr hsr_le hc_leT x
            have hstart : Real.toNNReal ((c_p : ℝ) - (s_d - p.val)) =
                Real.toNNReal ((e0 : ℝ) - s_d) :=
              congrArg Real.toNNReal (by rw [cpcoe]; ring)
            rw [hstart] at hih
            exact hih
          have ha0c_arg : Real.toNNReal ((e0 : ℝ) - s_d) ≤ c_p := by
            rw [hcp_def]
            exact Real.toNNReal_mono (by linarith only [hpI.2])
          have hce_arg : c_p ≤ e0 := by
            rw [hcp_def]
            exact cs_le_end e0 hpI.1
          have hc0_arg : (0 : ℝ) ≤ (c_p : ℝ) := by positivity
          exact low_iter_prefix_reads hα hread_eq hM u ν (K := K) (M := (n : ℝ) * (2 * K))
            (a0 := Real.toNNReal ((e0 : ℝ) - s_d)) (c := c_p) (e0 := e0) (y := y)
            ha0c_arg hce_arg hc0_arg ha hs_ae hi_pre
      have hU_one : P.real (⋃ p : ↥G, Afun p) ≤ 1 / 4 :=
        hOne y e0 he0T s_d hs_mem.1 hse G hG
      have hfin : P.real Dfull ≤ (1 / 4 : ℝ) ^ n * (1 / 4) :=
        hsum.trans (mul_le_mul_of_nonneg_left hU_one (by positivity))
      have hthr : ((n + 1 : ℕ) : ℝ) * (2 * K) = (n : ℝ) * (2 * K) + 2 * K := by
        push_cast
        ring
      rw [hthr, pow_succ]
      change P.real Dfull ≤ (1 / 4 : ℝ) ^ n * (1 / 4)
      exact hfin

end LowIter

end AffineTails
end TetrominoDeposition.Speed
