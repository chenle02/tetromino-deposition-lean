/-
Le Chen. L:mix-rate: the best path of the flat start stays in a thin region.
Each segment is cut into M windows of ρ units. On a tame sample the path is within 24 ρ of its next
cut, and each cut is within the motion bound of the end of its segment.
-/
module

public import TetrominoDeposition.Mix.FastPathRate.Gains
public import TetrominoDeposition.Mix.CoverMotionTarget
public import TetrominoDeposition.Mix.Bridge
public import TetrominoDeposition.Ages.BoxOrder
public import TetrominoDeposition.Cell.PowerRateCalm
public import TetrominoDeposition.Cell.Stay
public import TetrominoDeposition.Cell.SplitPiece

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Mix.FastPathRate

open Graphical Cell Cell.Competition Cell.Traced Cell.Extra
open Ages (Diagram)
open Bridge (clock slab_val score_sites)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {ω : S}

/-- The fraction as a time. -/
def frac : Time := ⟨X.α, X.pos.le⟩

lemma clock_frac (u : Time) : clock X (frac X * u) = u := by
  apply NNReal.coe_injective
  rw [Bridge.clock_coe, NNReal.coe_mul]
  change (X.α : ℝ) * u / X.α = u
  exact mul_div_cancel_left₀ _ X.pos.ne'

lemma pass_score {a v : Time} (hav : a ≤ v) {x y q : ℤ}
    (h : passage (X.N ω) (marks (X.B ω)) (clock X a) (clock X v) x y = q) :
    X.HasScore a (v - a : Time) 0 x y ω (X.d * q - X.drift * (v - a : Time)) := by
  refine ⟨q, ?_, by simp⟩
  rw [slab_val X a (v - a), add_tsub_cancel_of_le hav]
  exact h

lemma flat_height (hn : good (X.N ω)) (s : Time) (y : ℤ) : X.score 0 s 0 y ω =
    X.d * flow realStep (X.N ω) (marks (X.B ω)) 0 (initialLine 0) (clock X s) y -
      X.drift * s := by
  have h := Diagram.score_affine (X := X) hn 0 s 0 y
  have e := slab_val X 0 s
  rw [zero_add] at e
  have c0 : clock X 0 = 0 := by
    apply NNReal.coe_injective
    rw [Bridge.clock_coe]
    simp
  rw [NNReal.coe_zero] at e
  rw [e, c0, zero_mul, add_zero, zero_div] at h
  exact h

/-- A passage that attains the height is a winner among the routes. -/
lemma winner (hn : good (X.N ω)) {a t : Time} (hat : a ≤ t) {x y q : ℤ}
    (h : passage (X.N ω) (marks (X.B ω)) (clock X a) (clock X t) x y = q)
    (hq : flow realStep (X.N ω) (marks (X.B ω)) 0 (initialLine 0) (clock X a) x + q =
      flow realStep (X.N ω) (marks (X.B ω)) 0 (initialLine 0) (clock X t) y) :
    ∃ p ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω) a t y, p.2.1 = x ∧
      p.2.2 + X.score 0 a 0 p.2.1 ω = X.score 0 t 0 y ω := by
  obtain ⟨⟨p, ⟨hp, hx⟩, hv⟩, -⟩ := (score_sites X hn a (t - a) x y 0 _).mp (pass_score X hat h)
  rw [add_tsub_cancel_of_le hat] at hp
  refine ⟨p, hp, hx, ?_⟩
  have hv' : p.2.2 = X.d * q - X.drift * (t - a : Time) := by simpa using hv
  rw [hv', hx, flat_height X hn, flat_height X hn, ← hq, NNReal.coe_sub hat]
  ring

/-- The sample is tame: no deep search, a bounded range, short steps of the windows, and the motion
bound at the ends of the segments. -/
structure Tame (K m M A : ℕ) (ρ : Time) (Y δ : ℝ) (ω : S) : Prop where
  deep : ∀ x : ℤ, |x| ≤ 4 * (A : ℤ) → ¬ chain (X.N ω) 0 A x (Ioc 0 (horizon K m))
  range : ∀ x q, X.HasScore (0 : Time) ((m * M : ℕ) * ρ : Time) 0 x 0 ω q → |(x : ℝ)| ≤ Y
  step : ∀ i < m * M, ∀ y : ℤ, |(y : ℝ)| ≤ Y → ∀ x q,
    X.HasScore ((i : Time) * ρ : Time) ρ 0 x y ω q → |(x : ℝ) - y| ≤ 24 * ρ
  move : ∀ j < m, ∀ i, 1 ≤ i → i ≤ M → ∀ y : ℤ, |(y : ℝ)| ≤ Y →
    ∀ p ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω)
      ((((j + 1) * M : ℕ) : Time) * ρ - (i : Time) * ρ) ((((j + 1) * M : ℕ) : Time) * ρ) y,
      p.2.2 + X.score 0 (((((j + 1) * M : ℕ) : Time) * ρ - (i : Time) * ρ : Time) : ℝ) 0 p.2.1 ω =
        X.score 0 ((((j + 1) * M : ℕ) : Time) * ρ : Time) 0 y ω →
      |(p.2.1 : ℝ) - y| ≤ δ * ((i : Time) * ρ : Time)

/-- **The path of the flat start on a tame sample.** -/
theorem tame_conf (d : ℤ) (L : ℕ) (hn : good (X.N ω)) {K m M A w₀ : ℕ} {ρ : Time} {Y δ c₀ : ℝ}
    (hK : 0 < K) (hm : 0 < m) (hM : 0 < M) (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    (hcut : clock X ((M : Time) * ρ) = K)
    (hbox : Finset.Icc (-(8 * A : ℤ)) (8 * A) ⊆ Finset.Ico d (d + L))
    (hw : 2 * (24 * (ρ : ℝ) + δ * (M * ρ)) ≤ w₀)
    (hc : Tame X K m M A ρ Y δ ω)
    (hscore : c₀ ≤
      flow realStep (X.N ω) (marks (X.B ω)) 0 (initialLine 0) (horizon K m) 0) :
    fieldOf (X.N ω) (X.B ω) ∈ confSet d L K m w₀ (initialLine 0) 0 c₀ := by
  set n := X.N ω
  set B := X.B ω
  have hreg := hn.1
  let T := horizon K m
  let s : Time → ℤ := site d L n B T (initialLine 0) 0
  have mono := (clock X).monotone
  -- physical cuts
  have cutN (j : ℕ) : clock X (((j * M : ℕ) : Time) * ρ) = ((j * K : ℕ) : Time) := by
    apply NNReal.coe_injective
    have h := congrArg (fun z : Time => (z : ℝ)) hcut
    simp only [Bridge.clock_coe, NNReal.coe_mul, NNReal.coe_natCast] at h
    rw [Bridge.clock_coe]
    push_cast
    rw [← h]
    ring
  have hTc : clock X (((m * M : ℕ) : Time) * ρ) = T := cutN m
  have c0 : clock X 0 = 0 := by
    apply NNReal.coe_injective
    rw [Bridge.clock_coe]
    simp
  have boxOf : ∀ x : ℤ, |x| ≤ 4 * (A : ℤ) →
      Finset.Icc (x - 4 * (A : ℤ)) (x + 4 * (A : ℤ)) ⊆ Finset.Ico d (d + L) := by
    intro x hx
    refine subset_trans (fun z hz => ?_) hbox
    rw [Finset.mem_Icc] at hz ⊢
    have ax := abs_le.mp hx
    constructor <;> omega
  have top : s T = 0 := site_self d L hreg B T _ 0
  have small : ∀ u : Time, u ≤ T → |s u| ≤ 4 * (A : ℤ) := by
    intro u hu
    have h0 := site_near d L (B := B) (K := A) hn (initialLine 0) 0 hu le_rfl
      (by rw [site_self d L hreg]; exact boxOf 0 (by simp))
      (by
        rw [site_self d L hreg]
        exact fun hc' => hc.deep 0 (by simp)
          (chain_mono (chain_base zero_le hc') (Ioc_subset_Ioc_left zero_le)))
    rwa [site_self d L hreg, sub_zero] at h0
  have pass : ∀ a v : Time, a ≤ v → v ≤ T → ∃ q : ℤ,
      passage n (marks B) a v (s a) (s v) = (q : WithBot ℤ) ∧
      flow realStep n (marks B) 0 (initialLine 0) a (s a) + q =
        flow realStep n (marks B) 0 (initialLine 0) v (s v) := by
    intro a v hav hv
    exact site_passage d L (B := B) (K := A) hn (initialLine 0) 0 hav hv
      (boxOf _ (small v hv)) (boxOf _ (small a (hav.trans hv)))
      (fun h => hc.deep _ (small v hv) (chain_mono h (Ioc_subset_Ioc_right hv)))
      (fun h => hc.deep _ (small a (hav.trans hv))
        (chain_mono h (Ioc_subset_Ioc_right (hav.trans hv))))
  -- a start at the site of an intermediate time
  have start : ∀ a v u : Time, clock X a ≤ u → u ≤ clock X v → clock X v ≤ T → a ≤ v →
      ∃ q, X.HasScore a (v - a : Time) 0 (s u) (s (clock X v)) ω q := by
    intro a v u hau huv hv hav
    obtain ⟨q, hq, -⟩ := pass u (clock X v) huv hv
    have h2 : q ∈ weightsAt n (marks B) u (clock X v) (s u) (s (clock X v)) :=
      ((passage_coe hn huv).mp hq).1
    have h1 := passage_stay (b := marks B) (y := s u) hn hau
    obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp
      (ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe (0 : ℤ)) h1))
    have h1' : e ∈ weightsAt n (marks B) (clock X a) u (s u) (s u) :=
      ((passage_coe hn hau).mp he.symm).1
    have h3 := best_weight hn (hau.trans huv) (Cell.Chord.weight_add hau huv h1' h2)
    obtain ⟨f, hf⟩ := WithBot.ne_bot_iff_exists.mp
      (ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe (e + q)) h3))
    exact ⟨_, pass_score X hav hf.symm⟩
  have inY : ∀ u ≤ T, |((s u : ℤ) : ℝ)| ≤ Y := by
    intro u hu
    obtain ⟨q, hq⟩ := start 0 (((m * M : ℕ) : Time) * ρ) u (by rw [c0]; exact zero_le)
      (by rw [hTc]; exact hu) hTc.le zero_le
    rw [hTc, top, tsub_zero] at hq
    exact hc.range _ _ hq
  -- the path near the end of its segment
  have claim : ∀ j < m, ∀ u : Time, ((j * K : ℕ) : Time) ≤ u → u ≤ (((j + 1) * K : ℕ) : Time) →
      |((s u : ℤ) : ℝ) - s (((j + 1) * K : ℕ) : Time)| ≤ 24 * ρ + δ * (M * ρ) := by
    intro j hj u hu1 hu2
    have hbT : (((j + 1) * K : ℕ) : Time) ≤ T := Nat.cast_le.mpr (Nat.mul_le_mul_right K hj)
    have ex : ∃ i, i ≤ M ∧ u ≤ clock X (((j * M + i : ℕ) : Time) * ρ) := by
      refine ⟨M, le_rfl, ?_⟩
      have e : j * M + M = (j + 1) * M := by ring
      rw [e, cutN]
      exact hu2
    classical
    let i := Nat.find ex
    obtain ⟨hiM, hui⟩ : i ≤ M ∧ u ≤ clock X (((j * M + i : ℕ) : Time) * ρ) := Nat.find_spec ex
    let c := clock X (((j * M + i : ℕ) : Time) * ρ)
    have hcb : c ≤ (((j + 1) * K : ℕ) : Time) := by
      rw [← cutN]
      refine mono (mul_le_mul_left (Nat.cast_le.mpr ?_) ρ)
      nlinarith
    have near1 : |((s u : ℤ) : ℝ) - s c| ≤ 24 * ρ := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · have hcu : c ≤ u := by
          simp only [c, h0, add_zero]
          rw [cutN]
          exact hu1
        have : u = c := le_antisymm hui hcu
        rw [this, sub_self, abs_zero]
        positivity
      · let a := ((j * M + (i - 1) : ℕ) : Time) * ρ
        have hau : clock X a ≤ u := by
          have := Nat.find_min ex (Nat.sub_lt h0 one_pos)
          rw [not_and, not_le] at this
          exact (this ((Nat.sub_le _ _).trans hiM)).le
        have hN : j * M + i = j * M + (i - 1) + 1 := by omega
        have e : ((j * M + i : ℕ) : Time) * ρ = a + ρ := by
          rw [hN, Nat.cast_succ, add_mul, one_mul]
        have hav : a ≤ ((j * M + i : ℕ) : Time) * ρ := by rw [e]; exact le_self_add
        obtain ⟨q, hq⟩ := start a _ u hau hui (hcb.trans hbT) hav
        rw [show ((j * M + i : ℕ) : Time) * ρ - a = ρ by rw [e, add_tsub_cancel_left]] at hq
        refine hc.step (j * M + (i - 1)) ?_ _ (inY c (hcb.trans hbT)) _ _ hq
        have : (j + 1) * M ≤ m * M := Nat.mul_le_mul_right M hj
        have e2 : (j + 1) * M = j * M + M := by ring
        omega
    have near2 : |((s c : ℤ) : ℝ) - s (((j + 1) * K : ℕ) : Time)| ≤ δ * (M * ρ) := by
      rcases hiM.eq_or_lt with h0 | h0
      · have : c = (((j + 1) * K : ℕ) : Time) := by
          rw [← cutN]
          simp only [c, h0]
          congr 3
          ring
        rw [this, sub_self, abs_zero]
        positivity
      · have e : ((j * M + i : ℕ) : Time) * ρ =
            (((j + 1) * M : ℕ) : Time) * ρ - ((M - i : ℕ) : Time) * ρ := by
          refine eq_tsub_of_add_eq ?_
          rw [← add_mul, ← Nat.cast_add]
          congr 2
          have : (j + 1) * M = j * M + M := by ring
          omega
        obtain ⟨q, hq, hv⟩ := pass c _ hcb hbT
        have hle : ((j * M + i : ℕ) : Time) * ρ ≤ (((j + 1) * M : ℕ) : Time) * ρ := by
          rw [e]
          exact tsub_le_self
        rw [← cutN (j + 1)] at hq hv
        obtain ⟨p, hp, hx, hpv⟩ := winner X hn hle hq hv
        rw [e] at hp hpv
        have h := hc.move j hj (M - i) (by omega) (Nat.sub_le _ _) _
          (by rw [cutN]; exact inY _ hbT) p hp hpv
        rw [hx, cutN] at h
        refine h.trans (mul_le_mul_of_nonneg_left ?_ hδ)
        rw [NNReal.coe_mul, NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) ρ.2
    calc |((s u : ℤ) : ℝ) - s (((j + 1) * K : ℕ) : Time)|
        ≤ |((s u : ℤ) : ℝ) - s c| + |((s c : ℤ) : ℝ) - s (((j + 1) * K : ℕ) : Time)| :=
          abs_sub_le _ _ _
      _ ≤ _ := add_le_add near1 near2
  have cx := clean_field hreg B
  change _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [wordAt_field d L hreg B]
    exact hscore.trans (le_of_eq (height_word d L (B := B) (K := A) hn
      (boxOf 0 (by simp)) (hc.deep 0 (by simp)) (initialLine 0)))
  · intro i hi
    rw [← wordSeg_fst d L (horizon K m) K] at hi
    obtain ⟨j, hj⟩ := pathSites_segs (wordSeg_sorted d L cx _ K) (initialLine 0) 0
      (wordSeg_le d L cx _ K) i hi
    obtain ⟨u, -, -, huT, -, hx⟩ := pair_time d L hreg hK hm (initialLine 0) 0 (i, j) hj
    have su := abs_le.mp (small u huT)
    have hx' : i = s u := hx
    rw [← hx'] at su
    exact hbox (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · intro p hp p' hp' hseg
    obtain ⟨u, hu1, hu2, -, hjm, hx⟩ := pair_time d L hreg hK hm (initialLine 0) 0 p hp
    obtain ⟨u', hu1', hu2', -, -, hx'⟩ := pair_time d L hreg hK hm (initialLine 0) 0 p' hp'
    rw [← hseg] at hu1' hu2'
    have c1 := abs_le.mp (claim p.2 (by omega) u hu1 hu2)
    have c2 := abs_le.mp (claim p.2 (by omega) u' hu1' hu2')
    have e1 : p.1 = s u := hx
    have e2 : p'.1 = s u' := hx'
    have : |((p.1 : ℤ) : ℝ) - ((p'.1 : ℤ) : ℝ)| ≤ (w₀ : ℝ) := by
      rw [e1, e2, abs_le]
      constructor <;> linarith only [c1.1, c1.2, c2.1, c2.2, hw]
    exact_mod_cast this

end TetrominoDeposition.Mix.FastPathRate
