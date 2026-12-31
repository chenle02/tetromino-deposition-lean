/-
Le Chen. T:goe-flat, step 2: an optimal path with both ends near a centre stays
within a polynomial multiple of the width of the slab, and two environments that agree on the
sites in use have the same reward. One realization, no probability. Book, Chapter 18,
L:goe-coupling.
-/
module

public import TetrominoDeposition.Goe.CompactPath
public import TetrominoDeposition.Shells.Intervals.Confine
public import TetrominoDeposition.Shells.Events
import TetrominoDeposition.Shells.Interior.CylConfined
import TetrominoDeposition.Shells.Repeat.Choice

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace TetrominoDeposition.Goe

open Cell (AxisZ)
open Shells
open Shells.Variables
open Shells.Intervals (pieces confine_all)

variable {X Y : AxisZ} {S : Scales} {v : ℝ → ℝ} {i j : ℤ}

/-- A least cost path exists as soon as there is one path. -/
lemma optimal_exists (hX : FiniteSearch X) {c s t : ℝ}
    (h : ∃ p, Endpoints X none (before (-t)) (before (-s)) j i p) : ∃ p, Optimal X c s t i j p := by
  have f : {p | Endpoints X none (before (-t)) (before (-s)) j i p}.Finite :=
    (hX none (before (-t)) (before (-s)) j).subset fun p hp => ⟨hp.1, hp.2.1⟩
  obtain ⟨p, hp, h1⟩ := Set.exists_min_image _ (fun p : History => p.cost c) f h
  exact ⟨p, hp, h1⟩

/-- A path that stays in J is a path of every environment with the same launches in J. -/
lemma endpoints_move {J : Set ℤ} {s t : ℝ} {p : History}
    (he : ∀ r : ℝ, ∀ z : Cell.Tag, z.1 ∈ J → (Launch X r z ↔ Launch Y r z))
    (hp : Endpoints X none (before (-t)) (before (-s)) j i p) (hc : p.Confined none J) :
    Endpoints Y none (before (-t)) (before (-s)) j i p :=
  ⟨Interior.cyl_persist hp.1 hc fun r _ z hz => he r z hz, hp.2⟩

/-- Two environments with the same launches in J, and with optimal paths in J, have one reward. -/
lemma reward_agree {J : Set ℤ} {c s t : ℝ}
    (he : ∀ r : ℝ, ∀ z : Cell.Tag, z.1 ∈ J → (Launch X r z ↔ Launch Y r z))
    (hX : ∃ p, Optimal X c s t i j p ∧ p.Confined none J)
    (hY : ∃ p, Optimal Y c s t i j p ∧ p.Confined none J) :
    cutReward X s t i j = cutReward Y s t i j := by
  obtain ⟨p, hp, cp⟩ := hX
  obtain ⟨q, hq, cq⟩ := hY
  rw [hp.value, hq.value]
  exact le_antisymm (hq.greatest.2 ⟨p, endpoints_move he hp.1 cp, rfl⟩)
    (hp.greatest.2 ⟨q, endpoints_move (fun r z hz => (he r z hz).symm) hq.1 cq, rfl⟩)

/-- **Confinement.** On one event of the cost comparison, every pair of sites within K widths of
the centre has an optimal path, and this path stays within A (K u)^q widths of the centre. -/
theorem optimal_confined {F : Shape} {B₀ ε C : ℝ} {k : ℕ} (f : S.Physical v)
    (g : F.Valid S v B₀) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (hC : 1 ≤ C) :
    ∃ (A : ℝ) (q : ℕ), 1 ≤ A ∧ ∀ K u : ℝ, 1 ≤ K → 1 ≤ u → ∀ᶠ T : ℝ in atTop,
      ∀ (y i j : ℤ) (X : AxisZ), Cutting X → FiniteSearch X →
        Interior.CostComparison S (v 0) F ε C k (-T) T y u X →
        |(i : ℝ) - y| ≤ K * S.W T → |(j : ℝ) - y| ≤ K * S.W T →
        ∃ p, Optimal X (v 0) 0 T i j p ∧
          p.Confined none (siteWindow y (A * (K * u) ^ q * S.W T)) := by
  obtain ⟨E, hE, key⟩ := pieces (k := k) f g hε hC (le_refl (0 : ℝ))
  have hFC := g.C_ge
  have hFC0 : 0 < F.C := one_pos.trans_le hFC
  let A₀ : ℝ := 1 + F.C * (2 * (2 * F.C * 3 ^ F.m + 1 + 2))
  have hA₀ : 1 ≤ A₀ := le_add_of_nonneg_right (by positivity)
  refine ⟨A₀ * (E * 7 ^ k) + 1, F.m + k, le_add_of_nonneg_left (by positivity),
    fun K u hK hu => ?_⟩
  have hK0 : 0 < K := one_pos.trans_le hK
  have hu0 : 0 < u := one_pos.trans_le hu
  let L := u + Real.log (2 + 1) + Real.log (2 + K)
  have L0 : 1 ≤ L := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + 1 by norm_num)
    have := Real.log_nonneg (show 1 ≤ 2 + K by linarith)
    simp only [L]; linarith
  have L1 : L ≤ 7 * (K * u) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + 1 by norm_num)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 + K by linarith)
    simp only [L]
    nlinarith [mul_nonneg (sub_nonneg.2 hK) (sub_nonneg.2 hu)]
  let e := E * L ^ k
  have he : 1 ≤ e := one_le_mul_of_one_le_of_one_le hE (one_le_pow₀ L0)
  have hKu : 1 ≤ K * u := one_le_mul_of_one_le_of_one_le hK hu
  have small : ∀ᶠ T : ℝ in atTop, S.W T / T ≤ F.q / (2 * K) :=
    ((Repeat.width_small f).eventually_lt_const (div_pos g.q_pos (by positivity))).mono
      fun _ h => h.le
  filter_upwards [eventually_ge_atTop S.t₀, eventually_ge_atTop e, g.linear, g.polynomial, small]
    with T h0 h1 lin poly sm y i j X cut fin cost hi hj
  have T0 : 0 < T := f.t₀_pos.trans_le h0
  have hB := f.pos T T0
  have hW : 0 < S.W T := f.W_pos T0
  have eL : Intervals.size T K u T = L := by
    simp only [Intervals.size, div_self T0.ne', L]
  obtain ⟨low, up⟩ := key (-T) T K u T y X hu hK0.le h0 le_rfl (by rw [eL]; exact h1) cost
  rw [eL, zero_mul, add_zero] at low up
  have tl : time (before (-(0 : ℝ))) - time (before (-T)) = T := by
    rw [time_before, time_before]; ring
  have dij : |(i : ℝ) - j| ≤ 2 * K * S.W T := by
    have := abs_sub_le (i : ℝ) y j
    rw [abs_sub_comm (y : ℝ) j] at this
    linarith
  have cone : |(i : ℝ) - j| ≤ F.q * T := by
    rw [div_le_iff₀ T0] at sm
    have h2 : 2 * K * S.W T ≤ 2 * K * (F.q / (2 * K) * T) :=
      mul_le_mul_of_nonneg_left sm (by positivity)
    have h3 : 2 * K * (F.q / (2 * K) * T) = F.q * T := by field_simp
    linarith
  obtain ⟨r, hr, hrc⟩ := up (before (-T)) (before (-(0 : ℝ))) (.inl rfl) (.inl rfl)
    (by rw [time_before]) (by rw [time_before]; linarith) (by rw [tl]) j i hj
    (by rw [tl]; exact cone)
  rw [tl] at hrc
  obtain ⟨p, hp⟩ := optimal_exists (c := v 0) fin ⟨r, hr⟩
  refine ⟨p, hp, ?_⟩
  obtain ⟨⟨⟨hv, hf, hl⟩, hs, he'⟩, hmin⟩ := hp
  have hd : p.duration = T := by rw [History.duration, hf, hl, tl]
  let G := 2 * F.C * (1 + 2 * K) ^ F.m + 1
  have G0 : 0 ≤ G := by positivity
  have hcost : p.cost (v 0) ≤ G * e * S.B T := by
    have h2 := poly _ cone
    have h3 : (1 + |(i : ℝ) - j| / S.W T) ^ F.m ≤ (1 + 2 * K) ^ F.m := by
      have := (div_le_iff₀ hW).2 dij
      gcongr
    have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ F.C * S.B T))
    have h5 := g.nonneg T ((i : ℝ) - j) T0.le
    have h6 : (1 + ε) * F.Φ T ((i : ℝ) - j) ≤ 2 * F.C * (1 + 2 * K) ^ F.m * S.B T := by
      nlinarith
    have h7 : 2 * F.C * (1 + 2 * K) ^ F.m * S.B T ≤ 2 * F.C * (1 + 2 * K) ^ F.m * e * S.B T :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) he) hB.le
    calc p.cost (v 0) ≤ r.cost (v 0) := hmin r hr
      _ ≤ 2 * F.C * (1 + 2 * K) ^ F.m * e * S.B T + e * S.B T := by linarith
      _ = _ := by simp only [G]; ring
  intro b hb
  have h8 := confine_all (e := e) f g hε hε' he h0 cut low hv (by rw [hf, time_before])
    (by rw [hl, time_before]; linarith) hd.ge (by rw [hd]; exact lin) (by rw [hs]; exact hj)
    (by rw [he']; exact hi) G0 (by rw [hd]; exact hcost) hb
  rw [hd, hs] at h8
  have h9 : (1 + F.C * (2 * (G + 2))) * e ≤ A₀ * (E * 7 ^ k) * (K * u) ^ (F.m + k) := by
    have a1 : (1 + 2 * K) ^ F.m ≤ 3 ^ F.m * (K * u) ^ F.m := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      nlinarith [le_mul_of_one_le_right hK0.le hu]
    have a2 : 1 ≤ (K * u) ^ F.m := one_le_pow₀ hKu
    have a3 : 1 + F.C * (2 * (G + 2)) ≤ A₀ * (K * u) ^ F.m := by
      have b1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ F.C * (2 * (2 * F.C)) by positivity)
      have b2 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 1 + F.C * (2 * 3) by positivity)
      simp only [G, A₀]
      linarith
    have a4 : e ≤ E * 7 ^ k * (K * u) ^ k := by
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) L1 _) (by linarith)
    calc _ ≤ A₀ * (K * u) ^ F.m * (E * 7 ^ k * (K * u) ^ k) :=
          mul_le_mul a3 a4 (by linarith) (by positivity)
      _ = _ := by rw [pow_add]; ring
  have h10 : K ≤ (K * u) ^ (F.m + k) := by
    refine (le_mul_of_one_le_right hK0.le hu).trans (le_self_pow₀ hKu ?_)
    have := g.m_ge
    omega
  change |(p.site b : ℝ) - y| ≤ _
  have h11 := abs_sub_le (p.site b : ℝ) j y
  have h12 := mul_le_mul_of_nonneg_right h9 hW.le
  have h13 := mul_le_mul_of_nonneg_right h10 hW.le
  calc |(p.site b : ℝ) - y| ≤ (1 + F.C * (2 * (G + 2))) * e * S.W T + K * S.W T := by linarith
    _ ≤ _ := by linarith

end TetrominoDeposition.Goe
