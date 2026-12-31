/-
Le Chen. L:mix-a49, one step of the descent. On an interval where the path is nearly least,
its cost and the costs of its pieces are Φ up to A times a power of the logarithm of its
displacement. So a shorter interval is either slow, at most B₀ times as fast as the longer
one, or its displacement is at most this power. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NestedLines
public import TetrominoDeposition.Mix.NestedSplit
public import TetrominoDeposition.Mix.NestedNumbers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Nested

open Ages (Diagram)
open Cell (AxisZ)
open Shells Shells.Variables

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {Y : AxisZ} {o : ZeroOption} {p : History}
  {a b d e : Layer} {A qs lam ε M f γ W T r v N K B₀ C t₁ κ D w : ℝ} {k m : ℕ} {plain : Bool}

/-- The displacement of the path between two layers, in units of A². -/
def spread (p : History) (a b : Layer) (A : ℝ) : ℝ := |(p.site b:ℝ) - p.site a| / A ^ 2

lemma spread_nonneg (p : History) (a b : Layer) (A : ℝ) : 0 ≤ spread p a b A := by
  unfold spread; positivity

/-- The budget of the logarithms on an interval. -/
def toll (D K v y : ℝ) : ℝ := 2 * D * (1 + K) * (v + Real.log (2 + y))

lemma toll_one {y : ℝ} (hD : 1 ≤ D) (hK : 1 ≤ K) (hv : 1 ≤ v) (hy : 0 ≤ y) : 1 ≤ toll D K v y := by
  have hl : 0 ≤ Real.log (2 + y) := Real.log_nonneg (by linarith)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) (by linarith)

/-- The constants of the nested bounds and of Φ. -/
structure Constants (X : Diagram S) (lam qs ε M f γ W B₀ C t₁ κ D K : ℝ) (m k : ℕ) : Prop where
  shape : ShapeOk X lam qs B₀ C t₁ m
  log : RangeLog M f C κ D m k
  eps : 0 < ε
  eps_le : ε ≤ 1 / 4
  M : 1 ≤ M
  f : 0 < f
  γ : 0 < γ
  W : 1 ≤ W
  B₀ : 2 ≤ B₀
  C : 1 ≤ C
  t₁ : 1 ≤ t₁
  κ : 0 < κ
  D : 1 ≤ D
  K : 1 ≤ K

/-- What is known of the path on the interval from a to b, of length T with the scale A. -/
structure Stage (X : Diagram S) (Y : AxisZ) (plain : Bool) (o : ZeroOption) (p : History)
    (a b : Layer) (A qs lam ε M f γ W T r v N K B₀ t₁ κ : ℝ) (k : ℕ) : Prop where
  bound : NestedBound X A qs lam ε M f γ W T r v N k Y
  left : p.On o a
  right : p.On o b
  le : a ≤ b
  window : InWindow X W T r a b
  length : ageBetween X a b = T
  late : t₁ ≤ T
  scale : IsScale X T A
  one_le : 1 ≤ v
  width : B₀ * (A ^ 2 / T) < qs
  slow : B₀ * (|(p.site b:ℝ) - p.site a| / T) < qs
  visit : ∃ c w, p.On o c ∧ a ≤ c ∧ c ≤ b ∧ |(p.site c:ℝ)| ≤ w ∧
    1 + w / A ^ 2 ≤ (1 + K) * Real.exp (v / κ)
  first : |(p.site a:ℝ)| ≤ N
  last : |(p.site b:ℝ)| ≤ N
  least : ∀ q, Replaces Y plain o a b (p.site a) (p.site b) q →
    historyCost X (p.restrict a b) ≤ historyCost X q + A

/-- **The two bounds on one interval.** -/
theorem stage_bounds (c : Constants X lam qs ε M f γ W B₀ C t₁ κ D K m k) (hc : Cutting Y)
    (hp : p.Valid Y o)
    (s : Stage X Y plain o p a b A qs lam ε M f γ W T r v N K B₀ t₁ κ k) :
    (historyCost X (p.restrict a b) ≤ (1 + ε) * costShape X lam T ((p.site b:ℝ) - p.site a) +
      M * A * toll D K v (spread p a b A) ^ k + A) ∧
    ∀ d e, p.On o d → p.On o e → a ≤ d → d ≤ e → e ≤ b →
      (1 - ε) * costShape X lam (ageBetween X d e) ((p.site e:ℝ) - p.site d) -
        M * A * toll D K v (spread p a b A) ^ k ≤ historyCost X (p.restrict d e) := by
  have hT1 : 1 ≤ T := c.t₁.trans s.late
  have hT0 : 0 < T := by linarith
  have hA : 0 < A := lt_of_lt_of_le one_pos s.scale.1
  have hM := c.M
  have hC := c.C
  have hv := s.one_le
  have hA2 : 0 < A ^ 2 := by positivity
  let y := spread p a b A
  have hy : 0 ≤ y := spread_nonneg p a b A
  let ρ := 1 + max |(p.site a:ℝ)| |(p.site b:ℝ)| / A ^ 2
  have hρ : 1 ≤ ρ := by
    have : 0 ≤ max |(p.site a:ℝ)| |(p.site b:ℝ)| / A ^ 2 := by positivity
    simp only [ρ]; linarith
  have hlρ : 0 ≤ Real.log (2 + ρ) := Real.log_nonneg (by linarith)
  have hhalf : |(p.site b:ℝ) - p.site a| ≤ qs * T / 2 := by
    have h1 := s.slow
    rw [← mul_div_assoc, div_lt_iff₀ hT0] at h1
    have h2 := mul_le_mul_of_nonneg_right c.B₀ (abs_nonneg ((p.site b:ℝ) - p.site a))
    linarith
  have hcap := cost_cap s.bound c.W hT0.le s.left.1 s.right.1 s.window s.length s.first s.last
    hhalf s.least
  let q := 1 + 2 * C * (1 + y) ^ m + M * (v + Real.log (2 + ρ)) ^ k
  have hq : 0 ≤ q := by positivity
  have hcost : historyCost X (p.restrict a b) ≤ q * A := by
    have h1 := c.shape.high T A _ s.late s.scale s.width s.slow
    have h2 : (1 + ε) * costShape X lam T ((p.site b:ℝ) - p.site a) ≤
        2 * (C * A * (1 + y) ^ m) :=
      mul_le_mul (by linarith [c.eps_le]) h1 (c.shape.nonneg _ _ hT0.le) two_pos.le
    calc _ ≤ _ := hcap
      _ ≤ 2 * (C * A * (1 + y) ^ m) + M * A * (v + Real.log (2 + ρ)) ^ k + A := by
        linarith
      _ = q * A := by simp only [q]; ring
  obtain ⟨z, w, hz, hz₁, hz₂, hzw, hw⟩ := s.visit
  let R := M * (1 + w / A ^ 2) + (q + M * v ^ k) / f
  have hrange : ∀ e, p.On o e → a ≤ e → e ≤ b → 1 + |(p.site e:ℝ)| / A ^ 2 ≤ R :=
    fun e he h₁ h₂ => range_le s.bound hc hT1 c.γ hM c.f hA (by linarith) hp s.left s.right s.le
      s.window s.length.le hq hcost hz hz₁ hz₂ hzw he h₁ h₂
  have hρR : ρ ≤ R := by
    rcases max_choice |(p.site a:ℝ)| |(p.site b:ℝ)| with h | h
    · simp only [ρ, h]; exact hrange a s.left le_rfl s.le
    · simp only [ρ, h]; exact hrange b s.right s.le le_rfl
  have hlog := c.log K v y (1 + w / A ^ 2) ρ R c.K hv hy hρ hρR hw rfl
  have hly : 0 ≤ Real.log (2 + y) := Real.log_nonneg (by linarith)
  have htoll : ∀ x, 0 ≤ x → x ≤ Real.log (2 + R) →
      M * A * (v + x) ^ k ≤ M * A * toll D K v y ^ k := fun x hx hxR => by
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ?_ k) (by positivity)
    have h1 : 1 ≤ D * (1 + K) :=
      one_le_mul_of_one_le_of_one_le c.D (by linarith [c.K])
    have h2 : v + Real.log (2 + y) ≤ D * (1 + K) * (v + Real.log (2 + y)) :=
      le_mul_of_one_le_left (by linarith) h1
    unfold toll
    linarith
  refine ⟨?_, fun d e hd he h₁ h₂ h₃ => ?_⟩
  · linarith [htoll _ hlρ (Real.log_le_log (by linarith) (by linarith))]
  · have hR1 : 1 ≤ R := hρ.trans hρR
    have h := piece_low s.bound hc hT1 c.γ (by linarith) hA (by linarith) hp hd he s.window
      s.length.le h₁ h₂ h₃ hR1 fun z hz g₁ g₂ => by
        rw [← div_le_iff₀ hA2]; linarith [hrange z hz g₁ g₂]
    linarith [htoll _ (Real.log_nonneg (by linarith)) le_rfl]

/-- **One step down.** The shorter interval from d to e has the length h, at least T / J, and the
scale A', at least A / j. -/
theorem step_down (c : Constants X lam qs ε M f γ W B₀ C t₁ κ D K m k) (hc : Cutting Y)
    (hp : p.Valid Y o)
    (s : Stage X Y plain o p a b A qs lam ε M f γ W T r v N K B₀ t₁ κ k) {J j h A' : ℝ}
    (hJ : 1 ≤ J) (hj : 1 ≤ j) (hε : ε ≤ 1 / (40 * J)) (hd : p.On o d) (he : p.On o e) (h₁ : a ≤ d)
    (h₂ : d ≤ e) (h₃ : e ≤ b) (hh : ageBetween X d e = h) (hl : t₁ ≤ h) (hT : T ≤ J * h)
    (hA' : IsScale X h A') (hAA : A ≤ j * A') (hw' : B₀ * (A' ^ 2 / h) < qs) :
    spread p d e A' ≤ B₀ * (h / T * (A / A') ^ 2) * spread p a b A ∨
      spread p d e A' ≤ 15 * C * M * j * toll D K v (spread p a b A) ^ k := by
  have hT0 : 0 < T := by linarith [c.t₁, s.late]
  have hh0 : 0 < h := by linarith [c.t₁]
  have hA : 0 < A := lt_of_lt_of_le one_pos s.scale.1
  have hA0 : 0 < A' := lt_of_lt_of_le one_pos hA'.1
  have hM := c.M
  have hC := c.C
  let x := (p.site e:ℝ) - p.site d
  let z := (p.site b:ℝ) - p.site a
  let U := toll D K v (spread p a b A) ^ k
  have hU : 1 ≤ U := one_le_pow₀ (toll_one c.D c.K s.one_le (spread_nonneg _ _ _ _))
  rcases le_total (|x| / h) (B₀ * (|z| / T)) with hs | hs
  · left
    have e₁ : spread p d e A' = |x| / h * (h / A' ^ 2) := by
      simp only [spread, x]; field_simp
    have e₂ : B₀ * (h / T * (A / A') ^ 2) * spread p a b A = B₀ * (|z| / T) * (h / A' ^ 2) := by
      simp only [spread, z]; field_simp
    rw [e₁, e₂]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  right
  have hbig : 1 ≤ 15 * C * M * j * U :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) hM) hj) hU
  rcases le_total |x| (A' ^ 2) with hx | hx
  · exact ((div_le_one (by positivity)).2 hx).trans hbig
  obtain ⟨hup, hlow⟩ := stage_bounds c hc hp s
  have l₁ := hlow a d s.left hd le_rfl h₁ (h₂.trans h₃)
  have l₂ := hlow d e hd he h₁ h₂ h₃
  have l₃ := hlow e b he s.right (h₁.trans h₂) h₃ le_rfl
  rw [hh] at l₂
  rw [cost_parts hc hp s.left hd he s.right h₁ h₂ h₃] at hup
  have hlen : T = ageBetween X a d + h + ageBetween X e b := by
    rw [← s.length, ← hh, age_add a d b, age_add d e b]; ring
  obtain ⟨g₁, g₂⟩ := c.shape.split _ h _ ((p.site d:ℝ) - p.site a) x ((p.site b:ℝ) - p.site e) T z
    (age_nonneg h₁) hh0 (age_nonneg h₃) hlen (by simp only [x, z]; ring) s.slow hs
  have hMAU : A ≤ M * A * U := by
    calc A = 1 * A * 1 := by ring
      _ ≤ M * A * U := by gcongr
  have hpay := fast_piece (E := 5 * (M * A * U)) hJ c.eps hε (c.shape.nonneg _ x hh0.le) hh0 hT
    (by linarith) g₁ g₂
  have g₃ := c.shape.low h A' x hl hA' hw' hx
  have g₄ : A' * spread p d e A' ≤ A' * (15 * C * M * j * U) := by
    calc A' * spread p d e A' ≤ C * costShape X lam h x := g₃
      _ ≤ C * (3 * (5 * (M * A * U))) := mul_le_mul_of_nonneg_left hpay (by linarith)
      _ = 15 * C * M * U * A := by ring
      _ ≤ 15 * C * M * U * (j * A') := mul_le_mul_of_nonneg_left hAA (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_left g₄ hA0

end TetrominoDeposition.Mix.Nested
