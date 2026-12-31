/-
Le Chen. Proof of L:mix-meet, fourth part: from L:mix-a44, for each list
of starts in [-T^p, T^p], every contender at tolerance A_s, s = T^(1-κ), costs at most T^δ A_l
over a fixed piece of sticky length l ≥ s, except with probability C / T. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Meet.Move
public import TetrominoDeposition.Mix.Interior.Control
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Meet

open Ages (Diagram)
open Cell (AxisZ)
open Shells
open Shells.Diameter
open Interior (FilmData physical_real physical_zero slab_line piece_slab piece_control)

universe v

/-- A power of the logarithmic budget is below any power of T. -/
lemma budget {C p κ ε : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (hκ : κ ≤ 1) (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      C * (Real.log T + Real.log (2 + T / T ^ (1-κ)) + Real.log (2 + T ^ p)) ^ k ≤ T ^ ε := by
  have hq : 0 < C * (p + 6) ^ k + 1 := by positivity
  have ho := (isLittleO_log_rpow_rpow_atTop (k:ℝ) hε).bound (inv_pos.2 hq)
  filter_upwards [ho, eventually_ge_atTop (Real.exp 1)] with T h hT
  have hT1 : 1 ≤ T := (Real.one_le_exp zero_le_one).trans hT
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  have hl : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).2 hT
  have h3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hs : 1 ≤ T ^ (1-κ) := Real.one_le_rpow hT1 (by linarith)
  have hTp : 1 ≤ T ^ p := Real.one_le_rpow hT1 hp
  have h1 : Real.log (2 + T / T ^ (1-κ)) ≤ 2 + Real.log T := by
    have h4 : T / T ^ (1-κ) ≤ T := div_le_self hT0.le hs
    refine (Real.log_le_log (by positivity) (show _ ≤ 3 * T by linarith)).trans ?_
    rw [Real.log_mul (by norm_num) hT0.ne']
    linarith
  have h2 : Real.log (2 + T ^ p) ≤ 2 + p * Real.log T := by
    refine (Real.log_le_log (by positivity) (show _ ≤ 3 * T ^ p by linarith)).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hT0]
    linarith
  have h5 : 0 ≤ Real.log (2 + T / T ^ (1-κ)) :=
    Real.log_nonneg (by have : 0 ≤ T / T ^ (1-κ) := by positivity
                        linarith)
  have h6 : 0 ≤ Real.log (2 + T ^ p) := Real.log_nonneg (by linarith)
  have hsum : Real.log T + Real.log (2 + T / T ^ (1-κ)) + Real.log (2 + T ^ p) ≤
      (p + 6) * Real.log T := by nlinarith
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    inv_mul_eq_div, le_div_iff₀ hq] at h
  calc _ ≤ C * ((p + 6) * Real.log T) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum k) hC
    _ = Real.log T ^ k * (C * (p + 6) ^ k) := by rw [mul_pow]; ring
    _ ≤ Real.log T ^ k * (C * (p + 6) ^ k + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ T ^ ε := h

/-- A contender is a near maximizer among the paths from its own start, at any origin. -/
lemma contender_own {Y : AxisZ} {a t b : ℝ} {m : ℕ} {site : Fin m → ℤ} {offer : Fin m → ℝ}
    {p : History} (hp : Contender (slab a t Y) (Free site offer) b p) :
    slab a t Y p ∧ (∃ i, site i = p.start) ∧
      ∀ q, slab a t Y q → q.start = p.start → (q.reward:ℝ) ≤ p.reward + b := by
  obtain ⟨_, ⟨M, u, hm, hs, rfl⟩, hu⟩ := hp
  obtain ⟨hsl, i, hi, rfl⟩ := (scores_iff (l := Layout.free site)).mp hs
  refine ⟨hsl, ⟨i, hi⟩, fun q hq he => ?_⟩
  have h := (maximum_iff.mp hm).2 q (offer i + q.reward)
    ((scores_iff (l := Layout.free site)).mpr ⟨hq, i, hi.trans he.symm, rfl⟩)
  linarith

/-- One sample: a contender is near the best on the record, from the output at its start. -/
lemma contender_near {S : Type*} [MeasurableSpace S] {X : Diagram S} {w : S × S} {T A R W : ℝ}
    {m : ℕ} {site : Fin m → ℤ} {offer : Fin m → ℝ} {p : History} {ρ : ℝ}
    (hn : Graphical.good (X.N w.2)) (h0 : ∀ z, ¬ Launch (film X w) 0 z) (hT : 0 < T)
    (hsite : ∀ i, |(site i : ℝ)| ≤ W) (hW : W ≤ R)
    (hp : Contender (slab (-(T / X.α)) (T / X.α) (film X w)) (Free site offer) (A / X.d) p) :
    NearBest X 0 (Ioc 0 (X.physical T)) 0 R ρ (1 * A) p.start p.finish p.reward w.2 := by
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  obtain ⟨-, ⟨i, hi⟩, hbest⟩ := contender_own hp
  refine .inl ⟨?_, fun y' q' V hq => ?_⟩
  · rw [sub_zero, ← hi]
    exact (hsite i).trans hW
  · obtain ⟨g, hg, hx, -, rfl⟩ := piece_slab hn hT h0 hq
    have h1 := mul_le_mul_of_nonneg_left (hbest g hg hx) hd.le
    rw [mul_add, mul_div_cancel₀ _ hd.ne'] at h1
    rwa [one_mul]

/-- **The cost of a contender over a fixed piece.** -/
theorem dear_low (hs : UniformScale.{v}) (ho : UniformOrdinary.{v}) {p κ δ : ℝ} (hp : 1 ≤ p)
    (hκ : κ ∈ Ioo (0:ℝ) (1/2)) (hδ : 0 < δ) :
    ∃ C T₀ : ℝ, 1 ≤ C ∧ 1 ≤ T₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (_ : FilmData X) (T As l Al : ℝ),
        T₀ ≤ T → IsScale X (T ^ (1-κ)) As → T ^ (1-κ) ≤ l → IsScale X l Al →
          ∀ o : ℝ, 0 ≤ o → o + l ≤ T →
            ∀ (m : ℕ) (site : Fin m → ℤ) (offer : Fin m → ℝ), (∀ i, |(site i : ℝ)| ≤ T ^ p) →
              (X.law.prod X.law).real {ω | DearPiece (filmSpeed X) (T / X.α) (o / X.α) (l / X.α)
                (As / X.d) (T ^ δ * (Al / X.d)) site offer (film X ω)} ≤ C * T ^ (-1:ℝ) := by
  obtain ⟨_, _, s₀, -, -, hs₀, hs⟩ := hs
  obtain ⟨t₀, B, k, n, g, ht₀, hB, ho⟩ := ho
  have ho := ho 1 le_rfl
  obtain ⟨C, hC, ho⟩ : ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
      (∃ A, ScaleFrom X t₀ A) ∧ ∀ A : ℝ → ℝ, ScaleFrom X t₀ A →
        ∀ e T u z : ℝ, 0 ≤ e → t₀ ≤ T → 1 ≤ u →
          X.law.real (ordinaryHold X A t₀ 1 C k n e T u z)ᶜ ≤ C * Real.exp (-u) :=
    ⟨_, one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by norm_num)), ho⟩
  have hC0 := zero_le_one.trans hC
  have hp0 := zero_le_one.trans hp
  have hκ1 : 0 < 1-κ := by linarith [hκ.2]
  have hκ2 : κ ≤ 1 := by linarith
  obtain ⟨T₁, hT₁⟩ := ((budget hC0 hp0 hκ2 hκ1 n).and ((budget hC0 hp0 hκ2 hδ k).and
    (((tendsto_rpow_atTop hκ1).eventually_ge_atTop (max t₀ s₀)).and
      (eventually_ge_atTop (Real.exp 1))))).exists_forall_of_atTop
  refine ⟨C, max 1 T₁, hC, le_max_left _ _, ?_⟩
  intro S _ X D T As l Al hT hAs hl hAl o ho0 hol m site offer hsite
  obtain ⟨b1, b2, b3, hTe⟩ := hT₁ T ((le_max_right _ _).trans hT)
  obtain ⟨b3, b4⟩ := max_le_iff.1 b3
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  have hlog : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).2 hTe
  have hsT : T ^ (1-κ) ≤ T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hT1 (show 1-κ ≤ 1 by linarith [hκ.1])
  have hs1 : 0 < T ^ (1-κ) := Real.rpow_pos_of_pos hT0 _
  have := X.prob
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  obtain ⟨⟨F, hF⟩, ho⟩ := ho S X
  have eAs : F (T ^ (1-κ)) = As := (hs S X _ b4).1.unique (hF _ b3) hAs
  have eAl : F l = Al := (hs S X l (b4.trans hl)).1.unique (hF l (b3.trans hl)) hAl
  have hFT : 1 ≤ F T := (hF T (b3.trans hsT)).1
  have hold := ho F hF 0 T (Real.log T) 0 le_rfl (b3.trans hsT) hlog
  rw [dear_shift D]
  have hsnd : (X.law.prod X.law).real
      (univ ×ˢ (ordinaryHold X F t₀ 1 C k n 0 T (Real.log T) 0)ᶜ) =
      X.law.real (ordinaryHold X F t₀ 1 C k n 0 T (Real.log T) 0)ᶜ := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul, measureReal_def]
  have hexp : C * Real.exp (-Real.log T) = C * T ^ (-1:ℝ) := by
    rw [Real.exp_neg, Real.exp_log hT0, Real.rpow_neg_one]
  refine le_trans ?_ (hsnd.trans_le (hold.trans_eq hexp))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hsup := D.data.support
  have q0 := D.quiet 0
  have q1 := D.quiet (-((T - (o + l)) / X.α))
  rw [D.law, D.read] at hsup q0 q1
  have hg : ∀ᵐ w ∂X.law.prod X.law, Graphical.good (X.N w.2) :=
    (Measure.quasiMeasurePreserving_snd (μ := X.law)).ae
      ((Cell.search_event X.clocks.1).mono fun _ h => h.1)
  filter_upwards [hsup, q0, q1, hg] with w hw c0 c1 hn hbad
  refine ⟨mem_univ _, fun hold => ?_⟩
  obtain ⟨q, hq, hcost⟩ := hbad
  have hcut : Cutting (film X w) := D.data.cut _ hw.1
  have hsl := (contender_own hq).1
  have h1 := hold (T ^ p) (T ^ (1-κ)) (Real.one_le_rpow hT1 hp0) b3
  have h2 := (h1 b1 0 T le_rfl (by linarith) (by linarith) (Ioc 0 (X.physical T))
    ⟨by rw [physical_zero]; exact Ioo_subset_Ioc_self,
      by rw [physical_zero]; exact Ioc_subset_Icc_self⟩).2 _ _ _ _
    (slab_line hcut hn hT0.le c0 hsl)
  have hR : T ^ p ≤ T ^ p * F T ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hFT)
  have h3 := h2 (contender_near hn c0 hT0 hsite hR (by rw [eAs]; exact hq))
  have h4 := (piece_control hcut hn c0 hs1 hsl h3 (r := T - (o + l)) (f := T - o)
    (by linarith) (by linarith) (by linarith) c1).2
  rw [show T - o - (T - (o + l)) = l by ring, eAl] at h4
  rw [show -(T / X.α) + o / X.α = -((T - o) / X.α) by ring,
    show -((T - o) / X.α) + l / X.α = -((T - (o + l)) / X.α) by ring, ← mul_div_assoc,
    div_lt_iff₀' hd] at hcost
  have hAl0 : 0 ≤ Al := zero_le_one.trans hAl.1
  exact absurd (h4.trans (mul_le_mul_of_nonneg_right b2 hAl0)) (not_le.2 hcost)

end TetrominoDeposition.Mix.Meet
