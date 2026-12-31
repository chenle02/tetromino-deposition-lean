/-
Le Chen. Proof of L:mix-cost: on a common event all paths over a short
interval of ages with one end near z are short and have a bounded gain, whichever end is near
z and whichever layer is read at the ends. The estimate for one output is L:mix-redraw, as in
Mix/PathShort (unit C1). Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Costs.Paths
public import TetrominoDeposition.Mix.BridgeTarget
public import TetrominoDeposition.Mix.RedrawTarget
import TetrominoDeposition.Mix.Bridge
import TetrominoDeposition.Mix.RedrawClosure
import TetrominoDeposition.Mix.TouchWins
import TetrominoDeposition.Mix.PathCost.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Costs

open Ages Graphical PathMotion
open Cell hiding visits
open Ages (Diagram)
open Ordinary (physical_le physical_lt piece_iff)

/-- Each redraw that keeps its site has the reward r. Without it the path is one of reward zero. -/
lemma noise_zero {r : ℝ} (hr : 0 ≤ r) {n : Counts} {w : Noise} {a t : Time} {e : Bool} {x y : ℤ}
    {c : List ℤ} {q : ℝ} (h : NoiseRoute r n w a e t x c y q) :
    ∃ q₀, NoiseRoute 0 n w a e t x c y q₀ ∧ q ≤ q₀ + r * c.length := by
  induction h with
  | stop none => exact ⟨_, .stop none, by simp⟩
  | @step e t x u c rest y q hu hit last hc _ ih =>
    obtain ⟨q₀, h₀, hq⟩ := ih
    refine ⟨_, .step hu hit last hc h₀, ?_⟩
    have : (if c = 0 then r else 0) ≤ r := by split <;> simp [hr]
    rw [ite_self, List.length_cons]
    push_cast
    linarith

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The best path between the two ends of a path has a score, and at least its reward. -/
lemma runs_score {ω : S} (hn : good (X.N ω)) {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    {cs : List ℤ} {x y q : ℤ} (hq : runs X ω a (a+p) cs x y q) :
    ∃ k : ℤ, q ≤ k ∧ X.HasScore a p 0 x y ω (X.d * k - X.drift * p) := by
  have hw : q ∈ weightsAt (X.N ω) (marks (X.B ω)) (X.slab a p).val.1 (X.slab a p).val.2 x y := by
    refine ⟨cs, ?_⟩
    rw [X.slab_start, X.slab_finish ha hp]
    exact hq
  have hb := best_weight hn (X.slab a p).property hw
  obtain ⟨k, hk, -⟩ := optimal_weight hn (X.slab a p).property
    (ne_bot_of_le_ne_bot WithBot.coe_ne_bot hb)
  rw [hk] at hb
  exact ⟨k, WithBot.coe_le_coe.1 hb, k, hk, by ring⟩

/-- Some path that starts in Y inside the cell from a to b makes more than 30 R choices, moves
farther than that, or collects more noise than 20 R. -/
def wild (R : ℝ) (a b : Time) (Y : Finset ℤ) : Set S :=
  {ω | ¬ ∀ x ∈ Y, ∀ t ∈ Icc a b, ∀ s ∈ Icc a t, ∀ (e : Bool) (c : List ℤ) (y : ℤ) (q : ℝ),
    NoiseRoute 0 (eClocks X ω) (sNoise X ω) s e t x c y q →
      (c.length : ℝ) ≤ 30 * R ∧ |(y : ℝ) - x| ≤ 30 * R ∧ |q| ≤ 20 * R}

lemma wild_prob {R : ℝ} {a b : Time} (hR : 1 ≤ R) (hab : a ≤ b) (hb : (b:ℝ) - a ≤ 2 * R)
    (Y : Finset ℤ) : X.law.real (wild X R a b Y) ≤ 3 * Y.card * Real.exp (-3 * R) := by
  have := X.prob
  exact redrawBound S X.law _ _ (Bridge.stickyBridge S X).1.toStickyNoise R a b Y hR hab hb

/-- For almost every point: off the exceptional set, every path inside the cell has a gain of at
most 50 R and a displacement of at most 30 R. -/
theorem short_piece : ∀ᵐ ω ∂X.law, ∀ (R : ℝ) (a b : Time) (Y : Finset ℤ), ω ∉ wild X R a b Y →
    ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → ∀ (cs : List ℤ) (x y q : ℤ), y ∈ Y →
      runs X ω s t cs x y q → gain X (t-s) q ≤ 50 * R ∧ |(x:ℝ) - y| ≤ 30 * R := by
  filter_upwards [(Bridge.stickyBridge S X).2, search_event X.clocks.1] with ω h hω
  intro R a b Y hY s t has hst htb cs x y q hy hq
  have hs : 0 ≤ s := a.2.trans has
  have hp : 0 ≤ t - s := sub_nonneg.2 hst
  rw [← add_sub_cancel s t] at hq
  obtain ⟨k, hk, hS⟩ := runs_score X hω.1 hs hp hq
  lift s to Time using hs
  obtain ⟨p, hp'⟩ : ∃ p : Time, (p:ℝ) = t - s := ⟨⟨t-s, hp⟩, rfl⟩
  rw [← hp'] at hS
  obtain ⟨⟨c, x', v⟩, ⟨hc, hx⟩, hv⟩ := ((h.2 s p y 0).2 x _).1 hS |>.1
  simp only [zero_mul, add_zero] at hv hx
  subst hx
  obtain ⟨q₀, h₀, hle⟩ := noise_zero X.d_pos.le hc
  have hsp : ((s + p : Time) : ℝ) = t := by rw [NNReal.coe_add, hp']; ring
  have hY' := not_not.1 hY y hy (s+p)
    ⟨has.trans (hst.trans hsp.ge), NNReal.coe_le_coe.1 (hsp.le.trans htb)⟩ s
    ⟨has, le_self_add⟩ true c x' q₀ h₀
  refine ⟨?_, hY'.2.1⟩
  have hd : X.d ≤ 1 := Real.sqrt_le_one.mpr X.α.property.2
  have hl : X.d * c.length ≤ 1 * c.length := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)
  have hq' : X.d * q ≤ X.d * k := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) X.d_pos.le
  have hg : 0 ≤ (t - s) * X.speed 0 := mul_nonneg hp (speed_zero_nonneg X)
  have := le_abs_self q₀
  rw [hp'] at hv
  unfold PathMotion.gain
  linarith [hY'.1, hY'.2.2]

/-- All paths between two ages of [s, s + L] with an end within W of z have a displacement of at
most 30 R and a cost of at least -51 R. -/
def Near (s L z W R : ℝ) (ω : S) : Prop :=
  ∀ (r f : ℝ) (w : Set Time) (x y q : ℤ) (V : Set ℤ), s ≤ r → r ≤ f → f ≤ s + L →
    Between X r f w → pieceOn X r w x y q V ω → (|(x:ℝ) - z| ≤ W ∨ |(y:ℝ) - z| ≤ W) →
      |(x:ℝ) - y| ≤ 30 * R ∧ -(51 * R) ≤ pathCost X (f - r) q

/-- The sites within W + 60 R of z. -/
def shell (z W R : ℝ) : Finset ℤ := Finset.Icc ⌈z - (W + 60 * R)⌉ ⌊z + (W + 60 * R)⌋

lemma mem_shell {z W R : ℝ} {x : ℤ} : x ∈ shell z W R ↔ |(x:ℝ) - z| ≤ W + 60 * R := by
  rw [shell, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma shell_card {z W R : ℝ} (hR : 1 ≤ R) (hW : 0 ≤ W) (hWR : W ≤ R) :
    ((shell z W R).card : ℝ) ≤ 123 * R := by
  rw [shell, Int.card_Icc]
  have h1 := Int.floor_le (z + (W + 60 * R))
  have h2 := Int.le_ceil (z - (W + 60 * R))
  have h3 : (0:ℤ) ≤ ⌊z + (W + 60 * R)⌋ + 1 - ⌈z - (W + 60 * R)⌉ := by
    have h4 := Int.ceil_lt_add_one (z - (W + 60 * R))
    have h5 := Int.lt_floor_add_one (z + (W + 60 * R))
    have : ((⌈z - (W + 60 * R)⌉ : ℤ) : ℝ) < ((⌊z + (W + 60 * R)⌋ + 1 + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have := Int.cast_lt.1 this
    omega
  have h6 : (((⌊z + (W + 60 * R)⌋ + 1 - ⌈z - (W + 60 * R)⌉).toNat : ℕ) : ℝ) =
      ((⌊z + (W + 60 * R)⌋ + 1 - ⌈z - (W + 60 * R)⌉ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h3
  rw [h6]
  push_cast
  linarith

theorem near_prob {s L z W R : ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L) (hR : 1 ≤ R) (hW : 0 ≤ W)
    (hWR : W ≤ R) (hLR : L ≤ R) :
    X.law.real {ω | ¬ Near X s L z W R ω} ≤ 738 * Real.exp (-R) := by
  have := X.prob
  obtain ⟨a, ha⟩ : ∃ a : Time, (a:ℝ) = max 0 (s - 1) := ⟨⟨_, le_max_left _ _⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Time, (b:ℝ) = s + L := ⟨⟨s + L, by linarith⟩, rfl⟩
  have hab : a ≤ b := by
    rw [← NNReal.coe_le_coe, ha, hb]
    exact max_le (by linarith) (by linarith)
  have pow1 (k : ℕ) : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have Rk (k : ℕ) : R ≤ 2 ^ k * R := le_mul_of_one_le_left (by linarith) (pow1 k)
  let E : ℕ → Set S := fun k => wild X (2 ^ k * R) a b (shell z W (2 ^ k * R))
  have hE (k : ℕ) : X.law.real (E k) ≤ 738 * Real.exp (-R) / 2 / 2 ^ k := by
    have h1 := wild_prob X (R := 2 ^ k * R) (hR.trans (Rk k)) hab
      (by rw [ha, hb]; linarith [le_max_right 0 (s - 1), Rk k]) (shell z W (2 ^ k * R))
    have h2 := shell_card (z := z) (hR.trans (Rk k)) hW (hWR.trans (Rk k))
    refine h1.trans ?_
    have h3 : 2 ^ k * R * Real.exp (-(2 ^ k * R)) ≤ 1 := by
      have := Real.add_one_le_exp (2 ^ k * R)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith
    have h4 : Real.exp (-(2 * (2 ^ k * R))) ≤ Real.exp (-(R + 2 ^ k)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      nlinarith [pow1 k, Rk k]
    have h5 := PathCost.level_tail R k
    have e : Real.exp (-3 * (2 ^ k * R)) =
        Real.exp (-(2 ^ k * R)) * Real.exp (-(2 * (2 ^ k * R))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    calc 3 * ((shell z W (2 ^ k * R)).card : ℝ) *
          (Real.exp (-(2 ^ k * R)) * Real.exp (-(2 * (2 ^ k * R))))
        ≤ 3 * (123 * (2 ^ k * R)) *
          (Real.exp (-(2 ^ k * R)) * Real.exp (-(2 * (2 ^ k * R)))) := by gcongr
      _ = 369 * (2 ^ k * R * Real.exp (-(2 ^ k * R))) * Real.exp (-(2 * (2 ^ k * R))) := by ring
      _ ≤ 369 * 1 * (Real.exp (-R) / 2 / 2 ^ k) := by
        gcongr
        exact h4.trans h5
      _ ≤ _ := by
        have : 0 ≤ Real.exp (-R) / 2 / 2 ^ k := by positivity
        rw [show 738 * Real.exp (-R) / 2 / 2 ^ k = 738 * (Real.exp (-R) / 2 / 2 ^ k) by ring]
        linarith
  refine le_trans ?_ (PathCost.union_tail (P := X.law) (E := E) (by positivity) hE)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [short_piece X, search_event X.clocks.1] with ω hω hg hbad
  by_contra hno
  have ok (k : ℕ) : ω ∉ E k := fun h => hno (mem_iUnion.2 ⟨k, h⟩)
  refine hbad fun r f w x y q V hr hrf hf hw hp hend => ?_
  have hr0 : 0 ≤ r := hs.trans hr
  -- a path of the scores with a cost as close as needed
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * (|X.speed 0| + |X.drift|) ≤ 1 := by
    have h1 : 0 < 1 + (|X.speed 0| + |X.drift|) := by positivity
    refine ⟨(1 + (|X.speed 0| + |X.drift|))⁻¹, inv_pos.2 h1, inv_le_one_of_one_le₀
      (by linarith [abs_nonneg (X.speed 0), abs_nonneg X.drift]), ?_⟩
    rw [inv_mul_le_iff₀ h1]
    linarith
  obtain ⟨r', f', k0, k1, k2, k3, k4, k5, cs, hq⟩ := piece_runs hg.1.1 hr0 hrf hδ hw hp
  have ha' : (a:ℝ) ≤ r' := by rw [ha]; exact max_le k0 (by linarith)
  have hb' : f' ≤ b := by rw [hb]; linarith
  have at_shell (k : ℕ) (hx : x ∈ shell z W (2 ^ k * R)) :=
    hω (2 ^ k * R) a b _ (ok k) r' f' ha' k3 hb' cs y x q hx hq
  have h0 : x ∈ shell z W R := by
    rcases hend with h | h
    · exact mem_shell.2 (h.trans (by linarith))
    · by_contra hx
      have ex : ∃ k : ℕ, x ∈ shell z W (2 ^ k * R) := by
        obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt |(x:ℝ) - z| (one_lt_two (α := ℝ))
        refine ⟨k, mem_shell.2 ?_⟩
        nlinarith [pow1 k]
      classical
      let k := Nat.find ex
      have h1 : x ∈ shell z W (2 ^ k * R) := Nat.find_spec ex
      have k0 : k ≠ 0 := fun e => hx (by simpa [e] using h1)
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero k0
      have h2 : x ∉ shell z W (2 ^ j * R) := Nat.find_min ex (by omega)
      rw [mem_shell, not_le] at h2
      have h3 := (at_shell k h1).2
      have e : (2:ℝ) ^ k = 2 * 2 ^ j := by rw [hj, pow_succ]; ring
      rw [e] at h3
      have h4 : |(x:ℝ) - z| ≤ |(y:ℝ) - x| + |(y:ℝ) - z| := by
        have : (x:ℝ) - z = -((y:ℝ) - x) + (y - z) := by ring
        rw [this]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
      linarith
  have h1 := at_shell 0 (by simpa using h0)
  rw [pow_zero, one_mul] at h1
  refine ⟨abs_sub_comm (y:ℝ) x ▸ h1.2, ?_⟩
  have h2 : |(f - r) - (f' - r')| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
  have h3 : pathCost X (f - r) q = -PathMotion.gain X (f' - r') q +
      ((f - r) - (f' - r')) * (X.speed 0 + X.drift) := by
    unfold pathCost PathMotion.gain
    ring
  have h4 : |((f - r) - (f' - r')) * (X.speed 0 + X.drift)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul h2 (abs_add_le _ _) (abs_nonneg _) hδ.le).trans hδ2
  rw [h3]
  linarith [(abs_le.1 h4).1, h1.1]

end TetrominoDeposition.Mix.Costs
