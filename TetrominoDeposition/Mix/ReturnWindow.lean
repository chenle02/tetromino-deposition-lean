/-
Le Chen. Proof of `UniformReturnSupply`, fifth part: a window test is
moved out to integer ages, and the chance of one integer window. The path stays during the
added pieces. Book, Chapter 19, L:mix-n-f08, "One marginal".
-/
module

public import TetrominoDeposition.Mix.ReturnCert
public import TetrominoDeposition.Mix.ReturnDeficit
public import TetrominoDeposition.Mix.RedrawClosure
public import TetrominoDeposition.Mix.MedianLeaf
public import TetrominoDeposition.Ages.ScoreLaw
public import TetrominoDeposition.Speed.GradientSubadd
public import TetrominoDeposition.Cell.PowerReturnRate

@[expose] public section
noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

open Graphical Cell Cell.DisjCert Bridge
open Ages (Diagram)

/-- The steps of a path do not depend on the reward. -/
lemma NoiseRoute.unpaid {r : ℝ} {n : Counts} {w : Noise} {a t : Time} {e : Bool} {x y : ℤ}
    {c : List ℤ} {q : ℝ} (h : NoiseRoute r n w a e t x c y q) :
    ∃ q', NoiseRoute 0 n w a e t x c y q' := by
  induction h with
  | stop no => exact ⟨_,.stop no⟩
  | step hu hit last hc _ ih =>
    obtain ⟨q',h⟩ := ih
    exact ⟨_,.step hu hit last hc h⟩

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {ω : S}

/-- A path that stays earns at least the S noise. -/
lemma stay_earns (hn : regular (X.N ω)) {a t : Time} (hat : a ≤ t) (x : ℤ) :
    ∃ c q, NoiseRoute X.d (eClocks X ω) (sNoise X ω) a true t x c x q ∧
      sNoise X ω x t - sNoise X ω x a ≤ q := by
  obtain ⟨p,rfl⟩ := exists_add_of_le hat
  obtain ⟨k,hk,h⟩ := stay_plain (b := X.B ω) hn ((clock X).monotone hat) x (κ := slip X)
    (d_pos X).le
  obtain ⟨c,hc⟩ := (ends_iff X hn a p x x _).mpr ⟨k,hk,rfl⟩
  refine ⟨c,_,hc,?_⟩
  have e : slip X * ((clock X (a+p) : ℝ) - clock X a) = X.drift * p := by
    rw [mul_sub, slip_clock, slip_clock, NNReal.coe_add]; ring
  rw [e] at h
  rw [sNoise_eq]
  linarith

/-- A window test that is passed gives a path of the sticky layer. -/
lemma test_path (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) {u v : Time} (huv : u ≤ v) (y : ℤ)
    {z : ℝ} (h : z ≤ FlatScore (X.N ω) (X.B ω) (clock X u) (clock X v) y) :
    ∃ c x q, NoiseRoute X.d (eClocks X ω) (sNoise X ω) u true v y c x q ∧
      X.d * z - X.drift * ((v:ℝ) - u) ≤ q := by
  obtain ⟨p,rfl⟩ := exists_add_of_le huv
  obtain ⟨⟨⟨c,x,q⟩,hc,hq⟩,-⟩ := score_line X hn hd u p y 0
  refine ⟨c,x,q,hc,?_⟩
  have e : FlatScore (X.N ω) (X.B ω) (clock X u) (clock X (u+p)) y =
      lineScore (X.N ω) (marks (X.B ω)) y (X.slab u p) .output 0 := by
    rw [flatScore_eq_lineScore hn ((clock X).monotone huv)]
    congr 1
    exact Subtype.ext (slab_val X u p).symm
  have hq' : q = X.d * FlatScore (X.N ω) (X.B ω) (clock X u) (clock X (u+p)) y - X.drift * p := by
    have : q + 0 * ((x:ℝ) - y) = X.score u p 0 y ω := hq
    rw [zero_mul, add_zero] at this
    rw [this, e, Diagram.score, zero_div]
  rw [hq', NNReal.coe_add]
  have := mul_le_mul_of_nonneg_left h (d_pos X).le
  linarith

/-- The noise at x is not low by more than c on an end piece of a unit interval of the slab. -/
def SteadyEnds (ω : S) (s : Time) (l : ℕ) (c : ℝ) (x : ℤ) : Prop :=
  ∀ i < l, ∀ v ∈ Icc (s + (i:Time)) (s + ((i+1:ℕ):Time)),
    -c ≤ sNoise X ω x (s + ((i+1:ℕ):Time)) - sNoise X ω x v ∧
      -c ≤ sNoise X ω x v - sNoise X ω x (s + (i:Time))

/-- **Rounding.** A path in the slab becomes an integer window of the flat score. -/
theorem round_out (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) {s u v : Time} {l : ℕ}
    (hsu : s ≤ u) (huv : u ≤ v) (hv : v ≤ s + (l:Time)) {x y : ℤ} {c : List ℤ} {q δ g G : ℝ}
    (hg : 0 ≤ g) (hδ : 0 ≤ δ) (h : NoiseRoute X.d (eClocks X ω) (sNoise X ω) u true v y c x q)
    (hq : g * ((v:ℝ) - u) + G ≤ q) (hx : SteadyEnds X ω s l δ x) (hy : SteadyEnds X ω s l δ y) :
    ∃ i j : ℕ, i ≤ j ∧ j ≤ l ∧
      g * ((j - i : ℕ):ℝ) + (G - 2*g - 2*δ) ≤
        X.score (s + (i:Time) : Time) ((j-i:ℕ):Time) 0 y ω := by
  have hsu' : (s:ℝ) ≤ u := NNReal.coe_le_coe.mpr hsu
  have huv' : (u:ℝ) ≤ v := NNReal.coe_le_coe.mpr huv
  have hv' : (v:ℝ) ≤ s + l := by exact_mod_cast NNReal.coe_le_coe.mpr hv
  let i := ⌊(u:ℝ) - s⌋₊
  let j := ⌈(v:ℝ) - s⌉₊
  have i1 : (i:ℝ) ≤ u - s := Nat.floor_le (by linarith)
  have i2 : (u:ℝ) - s < i + 1 := Nat.lt_floor_add_one _
  have j1 : (v:ℝ) - s ≤ j := Nat.le_ceil _
  have j2 : (j:ℝ) < v - s + 1 := Nat.ceil_lt_add_one (by linarith)
  have hij : i ≤ j := by
    have : (i:ℝ) ≤ j := by linarith
    exact_mod_cast this
  have hjl : j ≤ l := Nat.ceil_le.mpr (by linarith)
  have hiu : s + (i:Time) ≤ u := NNReal.coe_le_coe.mp (by push_cast; linarith)
  have hvj : v ≤ s + (j:Time) := NNReal.coe_le_coe.mp (by push_cast; linarith)
  -- the lower piece
  have low : -δ ≤ sNoise X ω x u - sNoise X ω x (s + (i:Time)) := by
    by_cases hi : i < l
    · exact (hx i hi u ⟨hiu,NNReal.coe_le_coe.mp (by push_cast; linarith)⟩).2
    · have : u = s + (i:Time) := by
        refine le_antisymm (NNReal.coe_le_coe.mp ?_) hiu
        have : (l:ℝ) ≤ i := by exact_mod_cast not_lt.mp hi
        push_cast
        linarith
      rw [← this, sub_self]
      linarith
  have high : -δ ≤ sNoise X ω y (s + (j:Time)) - sNoise X ω y v := by
    rcases Nat.eq_zero_or_eq_succ_pred j with h0 | h0
    · have : v = s + (j:Time) := by
        refine le_antisymm hvj (NNReal.coe_le_coe.mp ?_)
        rw [h0]
        push_cast
        linarith
      rw [← this, sub_self]
      linarith
    · have k : j.pred < l := by omega
      have e : ((j.pred + 1 : ℕ):ℝ) = j := by rw [← Nat.succ_eq_add_one, ← h0]
      have := (hy j.pred k v ⟨NNReal.coe_le_coe.mp (by push_cast at e ⊢; linarith),
        by rw [← Nat.succ_eq_add_one, ← h0]; exact hvj⟩).1
      rwa [← Nat.succ_eq_add_one, ← h0] at this
  obtain ⟨c₁,q₁,r₁,k₁⟩ := stay_earns X hn.1 hvj y
  obtain ⟨c₂,q₂,r₂,k₂⟩ := stay_earns X hn.1 hiu x
  have r := r₁.append hvj ((hiu.trans huv)) (h.append huv hiu r₂)
  refine ⟨i,j,hij,hjl,?_⟩
  have e : s + (j:Time) = s + (i:Time) + ((j-i:ℕ):Time) := by
    rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hij]
  rw [e] at r
  have k := (score_line X hn hd (s + (i:Time)) ((j-i:ℕ):Time) y 0).2
    ⟨(_,x,_),r,rfl⟩
  simp only [zero_mul, add_zero] at k
  refine le_trans ?_ k
  have : g * ((j - i : ℕ):ℝ) ≤ g * ((v:ℝ) - u) + 2*g := by
    rw [Nat.cast_sub hij]
    nlinarith
  linarith

/-- A score over no time is zero. -/
lemma score_none (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (a : Time) (y : ℤ) :
    X.score a (0:Time) 0 y ω = 0 := by
  obtain ⟨⟨⟨c,x,q⟩,hc,hq⟩,-⟩ := score_line X hn hd a 0 y 0
  have hc' : NoiseRoute X.d (eClocks X ω) (sNoise X ω) a true (a + 0) y c x q := hc
  rw [add_zero] at hc'
  have : q + 0 * ((x:ℝ) - y) = X.score a (0:Time) 0 y ω := hq
  rw [← this, zero_mul, add_zero]
  cases hc' with
  | stop _ => rw [top_closed, sub_self]
  | step hu => exact absurd (hu.1.trans_le hu.2) (lt_irrefl _)

/-- The gain b over m units has at most the chance exp(-m I(b)). -/
lemma gain_le {b : ℝ} (hp : ∀ m : ℕ, 1 ≤ m → 0 < gainChance X b m) {m : ℕ} (hm : 1 ≤ m) :
    gainChance X b m ≤ Real.exp (-(m * stickyRate X b)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have bdd : BddBelow (range fun k : ℕ => gainCost X b (k+1)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨k,rfl⟩
    refine div_nonneg (neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg ?_)) (by positivity)
    exact measureReal_le_one
  have h := ciInf_le bdd (m-1)
  simp only [Nat.sub_add_cancel hm] at h
  have h1 : stickyRate X b ≤ -Real.log (gainChance X b m) / m := h
  rw [le_div_iff₀ hm'] at h1
  rw [← Real.log_le_iff_le_exp (hp m hm)]
  linarith

/-- **One integer window.** Any duration up to l costs at least l I(y) for the gain y l. -/
theorem window_chance (hp : ∀ b : ℝ, 0 < b → ∀ m : ℕ, 1 ≤ m → 0 < gainChance X b m)
    (h0 : stickyRate X 0 = 0) (hc : ConvexOn ℝ (Ici 0) (stickyRate X)) {l k : ℕ} (hkl : k ≤ l)
    {η : ℝ} (hη : 0 < η) (hl : 1 ≤ l) (a : Time) (y : ℤ) :
    X.law {ω | X.speed 0 * (k:ℝ) + η * l ≤ X.score a (k:Time) 0 y ω} ≤
      ENNReal.ofReal (Real.exp (-(l * stickyRate X η))) := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine (measure_mono_ae (t := ∅) ?_).trans (by simp)
    filter_upwards [search_event X.clocks.1] with ω hω h
    have h' : X.speed 0 * ((0:ℕ):ℝ) + η * l ≤ X.score a ((0:ℕ):Time) 0 y ω := h
    rw [Nat.cast_zero, Nat.cast_zero, score_none X hω.1 hω.2, mul_zero, zero_add] at h'
    exact absurd h' (not_le.mpr (by positivity))
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkl' : (k:ℝ) ≤ l := by exact_mod_cast hkl
  have hb : 0 < η * l / k := by positivity
  have e : X.law {ω | X.speed 0 * (k:ℝ) + η * l ≤ X.score a (k:Time) 0 y ω} =
      ENNReal.ofReal (gainChance X (η * l / k) k) := by
    have e1 : X.speed 0 * (k:ℝ) + η * l = (X.speed 0 + η * l / k) * k := by field_simp
    rw [gainChance, ofReal_measureReal (measure_ne_top _ _), e1]
    exact (X.score_law Speed.lineInput a k 0 y).measure_mem_eq measurableSet_Ici
  rw [e]
  refine ENNReal.ofReal_le_ofReal ((gain_le X (hp _ hb) hk).trans (Real.exp_le_exp.mpr ?_))
  have r := Cell.Return.rate_ray hc h0 hη (show η ≤ η * l / k by
    rw [le_div_iff₀ hk']; exact mul_le_mul_of_nonneg_left hkl' hη.le)
  have : stickyRate X η * l ≤ stickyRate X (η * l / k) * k := by
    have := mul_le_mul_of_nonneg_right r (show 0 ≤ (k:ℝ) / η by positivity)
    calc stickyRate X η * l = stickyRate X η * (η * l / k) * (k / η) := by field_simp
      _ ≤ stickyRate X (η * l / k) * η * (k / η) := this
      _ = _ := by field_simp
  linarith

end TetrominoDeposition.Mix
