/-
Le Chen. `CutGradients` from the motion bound. The ages are cut at the
integers. For each integer age and each site of the range three events are left out: a winner
moves more than w/8 in its first w units; the noise or the number of moves is large on these w
units; a site at most (w-1)/2 away is not reached. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutGradientsPath
public import TetrominoDeposition.Mix.CutWitnessTarget
public import TetrominoDeposition.Mix.RedrawClosure
public import TetrominoDeposition.Mix.SlabReach
public import TetrominoDeposition.Mix.FastPathRate.Likely

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.CutGradientsProof

open Graphical (Counts Time regular good)
open Ages (Diagram)
open FastPathRate (near mem_near card_near cover_le)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

lemma scored_all : ∀ᵐ ω ∂X.law, regular (eClocks X ω) ∧
    Scored X.d (eClocks X ω) (sNoise X ω) fun s x => X.score 0 (s : ℝ) 0 x ω := by
  obtain ⟨hl, hb⟩ := Bridge.stickyBridge S X
  filter_upwards [Cell.search_event hl.clocks, hb] with ω hg h
  have key (s : Time) (x : ℤ) := (h.2 0 s x 0).1
  simp only [zero_mul, add_zero, zero_add, NNReal.coe_zero] at key
  refine ⟨hg.1.1, fun s x c y q hr => (key s x).2 ⟨(c, y, q), hr, rfl⟩, fun s x => ?_⟩
  obtain ⟨⟨c, y, q⟩, hp, hq⟩ := (key s x).1
  exact ⟨c, y, route_cast hp hq⟩

/-- Some winner of the age k moves more than w/8 in its first w units. -/
def Moves (w k : ℕ) (x : ℤ) : Set S :=
  {ω | w ≤ k ∧ ∃ p ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω) ((k : Time) - w) k x,
    p.2.2 + X.score 0 (((k : Time) - w : Time) : ℝ) 0 p.2.1 ω = X.score 0 ((k : Time) : ℝ) 0 x ω ∧
      1 / 8 * (w : ℝ) < |(p.2.1 : ℝ) - x|}

/-- Some site at most (w-1)/2 away is not reached between the ages k-1 and k-w. -/
def Misses (w k : ℕ) (x : ℤ) : Set S :=
  {ω | w ≤ k ∧ ¬ ∀ z : ℤ, |(z : ℝ) - x| ≤ ((w - 1) / 2 : ℕ) → ∃ c q,
    NoiseRoute X.d (eClocks X ω) (sNoise X ω) ((k : Time) - w) true ((k : Time) - 1) x c z q}

/-- The redraw test of the last w units fails. -/
def Loud (w k : ℕ) (Y : Finset ℤ) : Set S :=
  {ω | ¬ RedrawTest w ((k : Time) - w) k Y (eClocks X ω) (sNoise X ω)}

lemma cut_val {i k : ℕ} (h : i ≤ k) : (((k : Time) - i : Time) : ℝ) = k - i := by
  rw [NNReal.coe_sub (by exact_mod_cast h)]
  simp

lemma misses_le {w : ℕ} (hw : 16 ≤ w) (k : ℕ) (x : ℤ) :
    X.law.real (Misses X w k x) ≤ 2 * Real.exp (-((w : ℝ) - 1) / 8) := by
  by_cases hk : w ≤ k
  · have hk1 : 1 ≤ k := by omega
    have e : (((k : Time) - 1 : Time) : ℝ) - ((k : Time) - w : Time) = w - 1 := by
      have := cut_val hk1
      rw [Nat.cast_one, Nat.cast_one] at this
      rw [cut_val hk, this]
      ring
    have hle : (k : Time) - w ≤ (k : Time) - 1 :=
      tsub_le_tsub_left (by exact_mod_cast (by omega : 1 ≤ w)) _
    obtain ⟨G, -, hG, h⟩ := reachTest S X x _ _ ((w - 1) / 2) hle (by
      rw [e]
      have : 2 * ((w - 1) / 2) + 1 ≤ w := by omega
      have : 2 * (((w - 1) / 2 : ℕ) : ℝ) + 1 ≤ w := by exact_mod_cast this
      linarith)
    rw [e] at hG
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono_ae ?_).trans hG)
    filter_upwards [h] with ω hω hb
    by_contra hn
    exact hb.2 (hω hn)
  · have : Misses X w k x = ∅ := by ext ω; simp [Misses, hk]
    rw [this, measureReal_empty]
    positivity

lemma loud_le {w : ℕ} (hw : 16 ≤ w) (k : ℕ) (Y : Finset ℤ) :
    X.law.real (Loud X w k Y) ≤ 3 * Y.card * Real.exp (-3 * w) := by
  have hw1 : (16 : ℝ) ≤ w := by exact_mod_cast hw
  refine redrawBound S X.law (eClocks X) (sNoise X) (Bridge.stickyBridge S X).1.toStickyNoise w _ _ Y
    (by linarith) tsub_le_self ?_
  rcases le_total w k with h | h
  · rw [cut_val h, NNReal.coe_natCast]
    linarith
  · rw [tsub_eq_zero_of_le (by exact_mod_cast h : (k : Time) ≤ w), NNReal.coe_natCast,
      NNReal.coe_zero]
    have : (k : ℝ) ≤ w := by exact_mod_cast h
    linarith

/-- Off the three events the scores of all ages are close. -/
lemma close_of {w : ℕ} (hw : 16 ≤ w) {T Z : ℝ} {ω : S} (hn : regular (eClocks X ω))
    (H : Scored X.d (eClocks X ω) (sNoise X ω) fun s x => X.score 0 (s : ℝ) 0 x ω)
    (h1 : ∀ k ∈ Finset.range (⌈T⌉₊ + 1), ∀ x ∈ near Z, ω ∉ Moves X w k x ∪ Misses X w k x)
    (h2 : ∀ k ∈ Finset.range (⌈T⌉₊ + 1), ω ∉ Loud X w k (near Z))
    {s : ℝ} (hs : s ∈ Icc 0 T) {x x' : ℤ} (hx : |(x : ℝ)| ≤ Z) (hx' : |(x' : ℝ)| ≤ Z)
    (hd : |x' - x| ≤ 3) : X.score 0 s 0 x ω - X.score 0 s 0 x' ω ≤ 90 * w := by
  lift s to Time using hs.1
  let k := ⌈(s : ℝ)⌉₊
  have hk : k ∈ Finset.range (⌈T⌉₊ + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_mono hs.2))
  have sk : (s : ℝ) ≤ k := Nat.le_ceil _
  have ks : (k : ℝ) < s + 1 := Nat.ceil_lt_add_one s.2
  have hw1 : (16 : ℝ) ≤ w := by exact_mod_cast hw
  have hR : RedrawTest w ((k : Time) - w) k (near Z) (eClocks X ω) (sNoise X ω) :=
    not_not.mp (h2 k hk)
  have low {i : ℕ} (hi : 1 ≤ i) : (k : Time) - i ≤ s := by
    rw [tsub_le_iff_right, ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_natCast]
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    linarith
  have d1 : X.d ≤ 1 := Real.sqrt_le_one.mpr X.α.2.2
  refine H.close hn (Real.sqrt_nonneg _) d1 (Nat.cast_nonneg w) hR (mem_near hx) (mem_near hx')
    ⟨low (by omega), by rw [← NNReal.coe_le_coe]; simpa using sk⟩ ?_
  rcases lt_or_ge k w with hkw | hkw
  · exact .inl (tsub_eq_zero_of_le (by exact_mod_cast hkw.le))
  refine .inr ⟨(k : Time) - 1, ⟨tsub_le_tsub_left (by exact_mod_cast (by omega : 1 ≤ w)) _,
    by simpa using low le_rfl⟩, fun c z q hr hq => ?_⟩
  have m1 := h1 k hk x (mem_near hx)
  have m2 := h1 k hk x' (mem_near hx')
  rw [mem_union, not_or] at m1 m2
  have hz : |(z : ℝ) - x| ≤ 1 / 8 * w := by
    by_contra hlt
    exact m1.1 ⟨hkw, (c, z, q), hr, hq, not_le.mp hlt⟩
  have hm : ∀ z : ℤ, |(z : ℝ) - x'| ≤ ((w - 1) / 2 : ℕ) → ∃ c q,
      NoiseRoute X.d (eClocks X ω) (sNoise X ω) ((k : Time) - w) true ((k : Time) - 1) x' c z q := by
    by_contra hlt
    exact m2.2 ⟨hkw, hlt⟩
  refine hm z ?_
  have hd' : |(x' : ℝ) - x| ≤ 3 := by exact_mod_cast hd
  have h3 : (w : ℝ) ≤ 2 * ((w - 1) / 2 : ℕ) + 2 := by
    have : w ≤ 2 * ((w - 1) / 2) + 2 := by omega
    exact_mod_cast this
  have h4 := abs_sub_le (z : ℝ) x x'
  rw [abs_sub_comm (x : ℝ)] at h4
  linarith

/-- **L:mix-a15 with E:mix-23**, from the motion bound of L:mix-a12. -/
theorem cutGradients_of (hM : UniformMotionPlain.{v}) : CutGradients.{v} := by
  obtain ⟨D, C, c, hD, hC, hc, H⟩ := hM
  let g := c * (1 / 8 : ℝ) ^ D / 2
  have hg : 0 < g := by positivity
  let c₀ := min g (1 / 8)
  have hc₀ : 0 < c₀ := lt_min hg (by norm_num)
  have g1 : c₀ ≤ g := min_le_left _ _
  have g2 : c₀ ≤ 1 / 8 := min_le_right _ _
  let K := C + 2 * Real.exp (1 / 8) + 3
  have hK : 0 < K := by positivity
  refine ⟨4 * K, c₀, by positivity, hc₀, fun S _ X T C₅ w hT hC₅ hw => ?_⟩
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hw1 : (16 : ℝ) ≤ w := by exact_mod_cast hw
  let Z := C₅ * T + 8
  have hCT : 0 ≤ C₅ * T := mul_nonneg (by linarith) hT
  have hZ : 0 ≤ Z := by simp only [Z]; linarith
  let I := Finset.range (⌈T⌉₊ + 1)
  let E := Real.exp (-c₀ * w)
  have moves (k : ℕ) (x : ℤ) : X.law.real (Moves X w k x) ≤ C * E := by
    by_cases hk : w ≤ k
    · refine (measureReal_mono fun ω hω => ?_).trans ((H X.α X.pos (1 / 8) (by norm_num)
        (by norm_num) k w x (by simpa using (by linarith : (1 : ℝ) ≤ w)) (by exact_mod_cast hk)
        S X rfl).trans ?_)
      · obtain ⟨-, p, hp, hq, hb⟩ := hω
        exact ⟨p, hp, hq, .inl (by simpa using hb)⟩
      · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
        rw [NNReal.coe_natCast]
        have := mul_le_mul_of_nonneg_right g1 hw0
        simp only [g] at this
        linarith
    · have : Moves X w k x = ∅ := by ext ω; simp [Moves, hk]
      rw [this, measureReal_empty]
      positivity
  have misses (k : ℕ) (x : ℤ) : X.law.real (Misses X w k x) ≤ 2 * Real.exp (1 / 8) * E := by
    refine (misses_le X hw k x).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) two_pos.le
    have := mul_le_mul_of_nonneg_right g2 hw0
    linarith
  have loud (k : ℕ) : X.law.real (Loud X w k (near Z)) ≤ 3 * (near Z).card * E := by
    refine (loud_le X hw k _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by positivity))
    have := mul_le_mul_of_nonneg_right g2 hw0
    linarith
  let F₁ : Set S := ⋃ p ∈ I ×ˢ near Z, Moves X w p.1 p.2 ∪ Misses X w p.1 p.2
  let F₂ : Set S := ⋃ k ∈ I, Loud X w k (near Z)
  have b1 : X.law.real F₁ ≤ (I ×ˢ near Z).card * (C * E + 2 * Real.exp (1 / 8) * E) :=
    cover_le _ _ fun p _ => (measureReal_union_le _ _).trans (add_le_add (moves _ _) (misses _ _))
  have b2 : X.law.real F₂ ≤ I.card * (3 * (near Z).card * E) := cover_le _ _ fun k _ => loud k
  have sub : X.law.real {ω | ¬ ∀ s ∈ Icc 0 T, ∀ x x' : ℤ, |(x : ℝ)| ≤ C₅ * T + 5 → |x' - x| ≤ 3 →
      |X.score 0 s 0 x' ω - X.score 0 s 0 x ω| ≤ 90 * w} ≤ X.law.real (F₁ ∪ F₂) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [scored_all X] with ω hω hbad
    by_contra hnot
    have hnot' : ω ∉ F₁ ∪ F₂ := hnot
    simp only [F₁, F₂, mem_union, mem_iUnion, not_or, not_exists] at hnot'
    refine hbad fun s hs x x' hx hd => ?_
    have h1 : ∀ k ∈ I, ∀ x ∈ near Z, ω ∉ Moves X w k x ∪ Misses X w k x := fun k hk x hx h =>
      h.elim (hnot'.1 (k, x) (Finset.mem_product.mpr ⟨hk, hx⟩)).1
        (hnot'.1 (k, x) (Finset.mem_product.mpr ⟨hk, hx⟩)).2
    have h2 : ∀ k ∈ I, ω ∉ Loud X w k (near Z) := fun k hk => hnot'.2 k hk
    have hd' : |(x' : ℝ) - x| ≤ 3 := by exact_mod_cast hd
    have hx1 : |(x : ℝ)| ≤ Z := by simp only [Z]; linarith
    have hx2 : |(x' : ℝ)| ≤ Z := by
      have := abs_sub_abs_le_abs_sub (x' : ℝ) x
      simp only [Z]
      linarith
    exact abs_le.mpr ⟨by linarith [close_of X hw hω.1 hω.2 h1 h2 hs hx1 hx2 hd],
      close_of X hw hω.1 hω.2 h1 h2 hs hx2 hx1 (by rwa [abs_sub_comm])⟩
  have cI : (I.card : ℝ) ≤ 2 * (T + 1) := by
    have := Nat.ceil_lt_add_one hT
    simp only [I, Finset.card_range, Nat.cast_add, Nat.cast_one]
    linarith
  have cY : ((near Z).card : ℝ) ≤ 2 * (C₅ * T + 9) := by
    refine (card_near hZ).trans ?_
    simp only [Z]
    linarith
  have hKE : 0 ≤ K * E := by positivity
  calc _ ≤ X.law.real F₁ + X.law.real F₂ := sub.trans (measureReal_union_le _ _)
    _ ≤ (I ×ˢ near Z).card * (C * E + 2 * Real.exp (1 / 8) * E) +
        I.card * (3 * (near Z).card * E) := add_le_add b1 b2
    _ = I.card * (near Z).card * (K * E) := by
      rw [Finset.card_product]
      simp only [K]
      push_cast
      ring
    _ ≤ 2 * (T + 1) * (2 * (C₅ * T + 9)) * (K * E) :=
      mul_le_mul_of_nonneg_right (mul_le_mul cI cY (Nat.cast_nonneg _) (by positivity)) hKE
    _ = _ := by ring

end TetrominoDeposition.Mix.CutGradientsProof
