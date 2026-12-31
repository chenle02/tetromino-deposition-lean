/-
Le Chen. L:mix-a44, the descent. The two bounds of E:mix-53 for the parts of one near-best
path give bounds for all its parts: first in steps of a fixed ratio J of the durations, then
for each duration of at least s. The error e of the two bounds is the only size here, so all
growth is polynomial in e. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Ordinary.Parts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Ordinary

open Graphical (Time)
open Ages (Diagram)

/-- The facts about the scale A and the cost Φ, from the age t₁ on. Q is the speed at which φ is
cut, and J the ratio of two steps. -/
structure Frame (A : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (B₀ C Q J t₁ : ℝ) (m : ℕ) : Prop where
  B₀_ge : 2 ≤ B₀
  C_ge : 1 ≤ C
  J_ge : 2 ≤ J
  t₁_ge : 1 ≤ t₁
  one : ∀ l, t₁ ≤ l → 1 ≤ A l
  mono : ∀ h l, t₁ ≤ h → h ≤ l → A h ≤ A l
  root : ∀ h l, t₁ ≤ h → h ≤ l → A l ^ 2 ≤ l / h * A h ^ 2
  jump : ∀ l, t₁ ≤ l → B₀ * A (J * l) ^ 2 ≤ J * A l ^ 2
  nonneg : ∀ h x, 0 ≤ h → 0 ≤ Φ h x
  anti : ∀ h t x, 0 ≤ h → h ≤ t → Φ t x ≤ Φ h x
  speed : ∀ v w, |v| ≤ |w| → Φ 1 v ≤ Φ 1 w
  scaled : ∀ h x, 0 < h → Φ h x = h * Φ 1 (x / h)
  line : ∀ v, B₀ * |v| < Q → ∃ p, ∀ h x, 0 ≤ h → h * Φ 1 v + p * (x - h * v) ≤ Φ h x ∧
    (0 < h → B₀ * |v| ≤ |x| / h → h * Φ 1 v + p * (x - h * v) ≤ Φ h x / 2)
  linear : ∀ l x, t₁ ≤ l → A l ^ 2 ≤ |x| → A l * (|x| / A l ^ 2) ≤ C * Φ l x
  poly : ∀ l x, t₁ ≤ l → B₀ * (|x| / l) < Q → Φ l x ≤ C * A l * (1 + |x| / A l ^ 2) ^ m

section Numbers

variable {A : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {B₀ C Q J t₁ : ℝ} {n : ℕ} (F : Frame A Φ B₀ C Q J t₁ n)
include F

/-- A bound for the cost, solved for the displacement. -/
lemma Frame.solve {l G x : ℝ} (hl : t₁ ≤ l) (hG : 0 ≤ G) (h : Φ l x ≤ G * A l) :
    |x| ≤ (1 + C * G) * A l ^ 2 := by
  have hA := F.one l hl
  have hC := F.C_ge
  have hW : 0 < A l ^ 2 := by positivity
  rcases le_or_gt (A l ^ 2) |x| with h1 | h1
  · have h2 := (F.linear l x hl h1).trans (mul_le_mul_of_nonneg_left h (by linarith))
    have h3 : |x| / A l ^ 2 ≤ C * G :=
      le_of_mul_le_mul_left (h2.trans_eq (by ring)) (by linarith : 0 < A l)
    rw [div_le_iff₀ hW] at h3
    linarith
  · nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ C) hG) hW.le]

/-- A path much faster than its parent keeps half of its cost above the line of the parent. -/
lemma Frame.lines {v h₁ h₂ h₃ x₁ x₂ x₃ : ℝ} (hv : B₀ * |v| < Q) (h1 : 0 ≤ h₁) (h2 : 0 < h₂)
    (h3 : 0 ≤ h₃) (hx : x₁ + x₂ + x₃ = (h₁ + h₂ + h₃) * v) (far : B₀ * |v| ≤ |x₂| / h₂) :
    (h₁ + h₂ + h₃) * Φ 1 v + Φ h₂ x₂ / 2 ≤ Φ h₁ x₁ + Φ h₂ x₂ + Φ h₃ x₃ := by
  obtain ⟨p, hp⟩ := F.line v hv
  have h4 := (hp h₁ x₁ h1).1
  have h5 := (hp h₂ x₂ h2.le).2 h2 far
  have h6 := (hp h₃ x₃ h3).1
  have h7 : p * (x₁ - h₁ * v) + p * (x₂ - h₂ * v) + p * (x₃ - h₃ * v) = 0 := by
    rw [← mul_add, ← mul_add, show x₁ - h₁ * v + (x₂ - h₂ * v) + (x₃ - h₃ * v) = 0 by linarith,
      mul_zero]
  linarith

end Numbers

variable {S : Type*} [MeasurableSpace S]

/-- The lower bound of E:mix-53 for the paths inside (r, f] with an end within M of z. -/
def Low (X : Diagram S) (ω : S) (A : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (ε e s r f z M : ℝ) : Prop :=
  ∀ (c d l : ℝ) (m : Set Time) (i j p : ℤ) (V : Set ℤ), r ≤ c → c ≤ d → d ≤ f →
    Between X c d m → pieceOn X c m i j p V ω → min |(i:ℝ) - z| |(j:ℝ) - z| ≤ M →
      s ≤ l → d - c ≤ l → l ≤ f - r →
        (1 - ε) * Φ (d - c) ((i:ℝ) - j) - e * A l ≤ pathCost X (d - c) p

/-- The upper bound of E:mix-53, for durations of at least s and speeds of at most Q. -/
def Up (X : Diagram S) (ω : S) (A : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (Q ε e s r f z M : ℝ) : Prop :=
  ∀ (c d : ℝ) (m : Set Time) (i j : ℤ), r ≤ c → s ≤ d - c → d ≤ f → Between X c d m →
    min |(i:ℝ) - z| |(j:ℝ) - z| ≤ M → |(i:ℝ) - j| ≤ Q * (d - c) →
      ∃ (p : ℤ) (V : Set ℤ), pieceOn X c m i j p V ω ∧
        pathCost X (d - c) p ≤ (1 + ε) * Φ (d - c) ((i:ℝ) - j) + e * A (d - c)

/-- One path from x to y over the ages from r to f, with the bounds that its parts satisfy. -/
structure Env (X : Diagram S) (ω : S) (A : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (B₀ C Q J t₁ : ℝ) (n : ℕ)
    (ε e s r f z M : ℝ) (w : Set Time) (x y q : ℤ) : Prop where
  frame : Frame A Φ B₀ C Q J t₁ n
  eps : 0 < ε
  small : 20 * J * ε ≤ 1
  one : 1 ≤ e
  base : t₁ ≤ s
  start : 0 ≤ r
  low : Low X ω A Φ ε e s r f z M
  up : Up X ω A Φ Q ε e s r f z M
  window : Between X r f w
  near : ∀ a b m i j p, r ≤ a → s ≤ b - a → b ≤ f → Between X a b m → m ⊆ w →
    Part X ω r w x y q a b m i j p → |(i:ℝ) - z| ≤ M ∧ |(j:ℝ) - z| ≤ M
  best : ∀ (q' : ℤ) (V : Set ℤ), pieceOn X r w x y q' V ω → X.d * q' ≤ X.d * q + e * A s

variable {X : Diagram S} {ω : S} {A : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {B₀ C Q J t₁ : ℝ} {n : ℕ}
  {ε e s r f z M : ℝ} {w : Set Time} {x y q : ℤ}
  {a b c d : ℝ} {m m' : Set Time} {i j p i' j' p' : ℤ}

namespace Env
variable (g : Env X ω A Φ B₀ C Q J t₁ n ε e s r f z M w x y q)
include g

lemma eps_le : ε ≤ 1 / 40 := by nlinarith [g.small, g.frame.J_ge, g.eps]

lemma s_pos : 0 < s := by linarith [g.base, g.frame.t₁_ge]

/-- A part costs at most as much as another path with its ends, up to the slack. -/
lemma parent (hra : r ≤ a) (hs : s ≤ b - a) (hbf : b ≤ f) (hm : Between X a b m) (hmw : m ⊆ w)
    (hp : Part X ω r w x y q a b m i j p) (hz : |(i:ℝ) - j| ≤ Q * (b - a)) :
    pathCost X (b - a) p ≤
      (1 + ε) * Φ (b - a) ((i:ℝ) - j) + 2 * e * A (b - a) := by
  have hs0 := g.s_pos
  have hn := (g.near a b m i j p hra hs hbf hm hmw hp).1
  obtain ⟨p', V', k, hc⟩ := g.up a b m i j hra hs hbf hm ((min_le_left _ _).trans hn) hz
  obtain ⟨q₁, q₃, V₁, V₂, V₃, k₁, -, k₃, rfl⟩ := hp
  obtain ⟨V, kk⟩ := piece_three g.window hm hmw (g.start.trans hra) (by linarith) hra hbf k₁ k k₃
  have h1 := g.best _ V kk
  have h2 := mul_le_mul_of_nonneg_left (g.frame.mono s (b - a) g.base hs)
    (by linarith [g.one] : 0 ≤ e)
  unfold pathCost at hc ⊢
  push_cast at h1
  linarith

/-- A part much faster than the part around it has a cost of the order of the errors. -/
lemma fast (hra : r ≤ a) (hbf : b ≤ f) (hac : a ≤ c) (hcd : s ≤ d - c) (hdb : d ≤ b)
    (hm : Between X c d m) (hmw : m ⊆ w) (hp : Part X ω r w x y q c d m i j p)
    (hm' : Between X a b m') (hmw' : m' ⊆ w) (hp' : Part X ω r w x y q a b m' i' j' p')
    (hin : ∃ (n₁ n₂ : Set Time) (p₁ p₂ : ℤ) (U₁ U₂ : Set ℤ), Between X d b n₁ ∧
      Between X a c n₂ ∧ pieceOn X d n₁ i' i p₁ U₁ ω ∧ pieceOn X a n₂ j j' p₂ U₂ ω ∧
        p' = p₁ + p + p₂)
    (hJ : b - a ≤ J * (d - c)) (hz : B₀ * (|(i':ℝ) - j'| / (b - a)) < Q)
    (far : B₀ * (|(i':ℝ) - j'| / (b - a)) ≤ |(i:ℝ) - j| / (d - c)) :
    Φ (d - c) ((i:ℝ) - j) ≤ 20 * e * A (b - a) := by
  have F := g.frame
  have hs0 := g.s_pos
  have hh0 : 0 < d - c := by linarith
  have hl : s ≤ b - a := by linarith
  have hl0 : 0 < b - a := by linarith
  have hB := F.B₀_ge
  obtain ⟨n₁, n₂, p₁, p₂, U₁, U₂, b₁, b₂, k₁, k₂, rfl⟩ := hin
  have N := g.near c d m i j p (hra.trans hac) hcd (hdb.trans hbf) hm hmw hp
  have N' := g.near a b m' i' j' _ hra hl hbf hm' hmw' hp'
  let v := ((i':ℝ) - j') / (b - a)
  have hv : |v| = |(i':ℝ) - j'| / (b - a) := by rw [abs_div, abs_of_pos hl0]
  have hQ : |(i':ℝ) - j'| ≤ Q * (b - a) := by
    rw [← div_le_iff₀ hl0]
    have : 0 ≤ |(i':ℝ) - j'| / (b - a) := by positivity
    nlinarith
  have h0 := g.parent hra hl hbf hm' hmw' hp' hQ
  obtain ⟨_, _, _, V₂, _, -, kk, -, -⟩ := hp
  have l1 := g.low d b (b - a) n₁ i' i p₁ U₁ (by linarith) hdb hbf b₁ k₁
    ((min_le_left _ _).trans N'.1) hl (by linarith) (by linarith)
  have l2 := g.low c d (b - a) m i j p V₂ (hra.trans hac) (by linarith) (by linarith) hm kk
    ((min_le_left _ _).trans N.1) hl (by linarith) (by linarith)
  have l3 := g.low a c (b - a) n₂ j j' p₂ U₂ hra hac (by linarith) b₂ k₂
    ((min_le_left _ _).trans N.2) hl (by linarith) (by linarith)
  have e1 : b - a = (b - d) + (d - c) + (c - a) := by ring
  have c1 : pathCost X (b - a) (p₁ + p + p₂) =
      pathCost X (b - d) p₁ + pathCost X (d - c) p + pathCost X (c - a) p₂ := by
    rw [e1, cost_add, cost_add]
  have L := F.lines (v := v) (h₁ := b - d) (h₂ := d - c) (h₃ := c - a) (x₁ := (i':ℝ) - i)
    (x₂ := (i:ℝ) - j) (x₃ := (j:ℝ) - j') (by rw [hv]; exact hz) (by linarith) hh0 (by linarith)
    (by rw [← e1, mul_div_cancel₀ _ hl0.ne']; ring) (by rw [hv]; exact far)
  rw [← e1] at L
  have h2 : (b - a) * Φ 1 v ≤ J * Φ (d - c) ((i:ℝ) - j) := by
    have h3 : Φ 1 v ≤ Φ 1 (((i:ℝ) - j) / (d - c)) := by
      refine F.speed _ _ ?_
      rw [hv, abs_div, abs_of_pos hh0]
      exact (le_mul_of_one_le_left (by positivity) (by linarith)).trans far
    rw [F.scaled _ _ hh0]
    calc _ ≤ J * (d - c) * Φ 1 (((i:ℝ) - j) / (d - c)) :=
          mul_le_mul hJ h3 (F.nonneg _ _ zero_le_one) (by nlinarith [F.J_ge])
      _ = _ := by ring
  have h4 := F.nonneg (d - c) ((i:ℝ) - j) hh0.le
  have h6 : 0 ≤ (b - a) * Φ 1 v := mul_nonneg hl0.le (F.nonneg _ _ zero_le_one)
  have h7 := mul_le_mul_of_nonneg_left h2 g.eps.le
  have h8 := mul_le_mul_of_nonneg_right g.small h4
  have h9 := mul_le_mul_of_nonneg_left L (show 0 ≤ 1 - ε by linarith [g.eps_le])
  have h10 := mul_le_mul_of_nonneg_right g.eps_le h4
  have hA : 0 ≤ e * A (b - a) :=
    mul_nonneg (by linarith [g.one]) (by linarith [F.one _ (g.base.trans hl)])
  rw [F.scaled _ _ hl0] at h0
  change _ ≤ (1 + ε) * ((b - a) * Φ 1 v) + _ at h0
  nlinarith

/-- One step. The first bound is absolute. The second one improves at the ratio J of the durations
and loses at most B₀ at a smaller ratio. -/
lemma step (hra : r ≤ a) (hbf : b ≤ f) (hac : a ≤ c) (hcd : s ≤ d - c) (hdb : d ≤ b)
    (hm : Between X c d m) (hmw : m ⊆ w) (hp : Part X ω r w x y q c d m i j p)
    (hm' : Between X a b m') (hmw' : m' ⊆ w) (hp' : Part X ω r w x y q a b m' i' j' p')
    (hin : ∃ (n₁ n₂ : Set Time) (p₁ p₂ : ℤ) (U₁ U₂ : Set ℤ), Between X d b n₁ ∧
      Between X a c n₂ ∧ pieceOn X d n₁ i' i p₁ U₁ ω ∧ pieceOn X a n₂ j j' p₂ U₂ ω ∧
        p' = p₁ + p + p₂)
    (hJ : b - a ≤ J * (d - c)) (hz : B₀ * (|(i':ℝ) - j'| / (b - a)) < Q) {Y : ℝ} (hY : 0 ≤ Y)
    (hY' : |(i':ℝ) - j'| ≤ Y * A (b - a) ^ 2) :
    |(i:ℝ) - j| ≤ 21 * C * J * e * A (d - c) ^ 2 ∨
      |(i:ℝ) - j| ≤ B₀ * Y * A (d - c) ^ 2 ∧
        (b - a = J * (d - c) → |(i:ℝ) - j| ≤ Y * A (d - c) ^ 2) := by
  have F := g.frame
  have hs0 := g.s_pos
  have hh0 : 0 < d - c := by linarith
  have hle : d - c ≤ b - a := by linarith
  have hl0 : 0 < b - a := by linarith
  have ht := g.base.trans hcd
  have hB := F.B₀_ge
  have hJ2 := F.J_ge
  have he := g.one
  have hC := F.C_ge
  have hA := F.one _ ht
  have hA' := F.one _ (ht.trans hle)
  have hr := F.root _ _ ht hle
  rcases le_or_gt (B₀ * (|(i':ℝ) - j'| / (b - a))) (|(i:ℝ) - j| / (d - c)) with far | close
  · left
    have h1 := g.fast hra hbf hac hcd hdb hm hmw hp hm' hmw' hp' hin hJ hz far
    have h2 : A (b - a) ≤ J * A (d - c) := by
      have h3 : (b - a) / (d - c) ≤ J := (div_le_iff₀ hh0).2 hJ
      have h4 : A (b - a) ^ 2 ≤ (J * A (d - c)) ^ 2 := by
        have := mul_le_mul_of_nonneg_right h3 (sq_nonneg (A (d - c)))
        nlinarith [sq_nonneg (A (d - c))]
      exact le_of_sq_le_sq h4 (by positivity)
    have h5 : Φ (d - c) ((i:ℝ) - j) ≤ 20 * e * J * A (d - c) := by
      refine h1.trans ?_
      calc 20 * e * A (b - a) ≤ 20 * e * (J * A (d - c)) := by gcongr
        _ = _ := by ring
    refine (F.solve ht (by positivity) h5).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : 1 ≤ C * J * e := by
      have := one_le_mul_of_one_le_of_one_le hC (by linarith : 1 ≤ J)
      exact one_le_mul_of_one_le_of_one_le this he
    linarith
  · right
    have h1 : |(i:ℝ) - j| ≤ B₀ * ((d - c) / (b - a)) * (Y * A (b - a) ^ 2) := by
      rw [div_lt_iff₀ hh0] at close
      calc |(i:ℝ) - j| ≤ B₀ * (|(i':ℝ) - j'| / (b - a)) * (d - c) := close.le
        _ = B₀ * ((d - c) / (b - a)) * |(i':ℝ) - j'| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hY' (by positivity)
    refine ⟨h1.trans ?_, fun he => h1.trans ?_⟩
    · calc _ ≤ B₀ * ((d - c) / (b - a)) * (Y * ((b - a) / (d - c) * A (d - c) ^ 2)) := by gcongr
        _ = _ := by field_simp
    · have h2 := F.jump _ ht
      rw [← he] at h2
      have h4 : (d - c) / (b - a) = 1 / J := by rw [he]; field_simp
      rw [h4]
      calc _ = Y * (B₀ * A (b - a) ^ 2) / J := by ring
        _ ≤ Y * (J * A (d - c) ^ 2) / J := by gcongr
        _ = _ := by field_simp

omit g in
/-- An interval of length l around [c, d] in [r, f]. -/
lemma around {l : ℝ} (hrc : r ≤ c) (hdf : d ≤ f) (h₁ : d - c ≤ l) (h₂ : l ≤ f - r) :
    ∃ a b, r ≤ a ∧ b ≤ f ∧ a ≤ c ∧ d ≤ b ∧ b - a = l := by
  refine ⟨max r (d - l), max r (d - l) + l, le_max_left _ _, ?_, max_le hrc (by linarith), ?_,
    by ring⟩
  · rcases max_choice r (d - l) with h | h <;> rw [h] <;> linarith
  · linarith [le_max_right r (d - l)]

/-- The induction over the durations (f - r) J^{-k}, and one last step to any duration. -/
lemma descend {Y : ℝ} (h1 : 21 * C * J * e ≤ Y)
    (full : ∀ a b m i j p, r ≤ a → s ≤ b - a → b ≤ f → Between X a b m → m ⊆ w →
      Part X ω r w x y q a b m i j p → |(i:ℝ) - j| ≤ Y * A (f - r) ^ 2)
    (slow : ∀ l, s ≤ l → B₀ * (Y * A l ^ 2 / l) < Q) (hrc : r ≤ c) (hcd : s ≤ d - c) (hdf : d ≤ f)
    (hm : Between X c d m) (hmw : m ⊆ w) (hp : Part X ω r w x y q c d m i j p) :
    |(i:ℝ) - j| ≤ B₀ * Y * A (d - c) ^ 2 := by
  have F := g.frame
  have hs0 := g.s_pos
  have hj : 1 < J := by linarith [F.J_ge]
  have hj0 : 0 < J := by linarith
  have hY : 0 < Y := lt_of_lt_of_le (by have := g.one; have := F.C_ge; positivity) h1
  have hB := F.B₀_ge
  have small {l x : ℝ} (hl : s ≤ l) (hx : |x| ≤ Y * A l ^ 2) : B₀ * (|x| / l) < Q := by
    refine lt_of_le_of_lt ?_ (slow l hl)
    have : 0 < l := by linarith
    gcongr
  have main : ∀ k : ℕ, ∀ c d m i j p, r ≤ c → s ≤ d - c → d ≤ f → Between X c d m → m ⊆ w →
      Part X ω r w x y q c d m i j p → d - c = (f - r) / J ^ k →
        |(i:ℝ) - j| ≤ Y * A (d - c) ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro c d m i j p h2 h3 h4 h5 h6 h7 e
      rw [e, pow_zero, div_one]
      exact full c d m i j p h2 h3 h4 h5 h6 h7
    | succ k ih =>
      intro c d m i j p h2 h3 h4 h5 h6 h7 e
      have hd0 : 0 < d - c := by linarith
      have hl : (f - r) / J ^ k = J * (d - c) := by
        rw [e, pow_succ, ← div_div, mul_div_cancel₀ _ hj0.ne']
      have hle : d - c ≤ (f - r) / J ^ k := by rw [hl]; nlinarith
      obtain ⟨a, b, k1, k2, k3, k4, hlen⟩ := around h2 h4 hle
        (div_le_self (by linarith) (one_le_pow₀ hj.le))
      obtain ⟨m', i', j', p', b', hw', hp', hin⟩ := part_grow g.window h5 h6
        (g.start.trans h2) (by linarith) k1 k3 k4 k2 h7
      have hsl : s ≤ b - a := by linarith
      have h8 := ih a b m' i' j' p' k1 hsl k2 b' hw' hp' hlen
      rcases g.step k1 k2 k3 h3 k4 h5 h6 h7 b' hw' hp' hin (by rw [hlen, hl]) (small hsl h8) hY.le
        h8 with h9 | h9
      · exact h9.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
      · exact h9.2 (by rw [hlen, hl])
  have h0 : 0 < d - c := by linarith
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div h0).2
    (show d - c ≤ f - r by linarith)) hj
  have hP : 0 < J ^ k := by positivity
  rw [le_div_iff₀ h0] at hk
  rw [div_lt_iff₀ h0] at hk'
  have hle : d - c ≤ (f - r) / J ^ k := by rw [le_div_iff₀ hP]; linarith
  obtain ⟨a, b, k1, k2, k3, k4, hlen⟩ := around hrc hdf hle
    (div_le_self (by linarith) (one_le_pow₀ hj.le))
  obtain ⟨m', i', j', p', b', hw', hp', hin⟩ := part_grow g.window hm hmw
    (g.start.trans hrc) (by linarith) k1 k3 k4 k2 hp
  have hsl : s ≤ b - a := by linarith
  have h2 := main k a b m' i' j' p' k1 hsl k2 b' hw' hp' hlen
  have h3 : b - a ≤ J * (d - c) := by
    rw [hlen, div_le_iff₀ hP]
    rw [pow_succ] at hk'
    linarith
  rcases g.step k1 k2 k3 hcd k4 hm hmw hp b' hw' hp' hin h3 (small hsl h2) hY.le h2 with h4 | h4
  · refine h4.trans (mul_le_mul_of_nonneg_right (h1.trans ?_) (sq_nonneg _))
    nlinarith
  · exact h4.1

/-- Each site of a part is close to its first site, when the cost of the part is bounded. -/
lemma visits (hrc : r ≤ c) (hcd : s ≤ d - c) (hdf : d ≤ f) (hm : Between X c d m)
    (hn : |(i:ℝ) - z| ≤ M ∧ |(j:ℝ) - z| ≤ M) {V : Set ℤ} (hp : pieceOn X c m i j p V ω) {G : ℝ}
    (hG : 0 ≤ G) (cost : pathCost X (d - c) p ≤ G * A (d - c)) {o : ℤ} (ho : o ∈ V) :
    |(i:ℝ) - o| ≤ (1 + C * (2 * (G + 2 * e))) * A (d - c) ^ 2 := by
  have F := g.frame
  have hs0 := g.s_pos
  have he := g.one
  obtain ⟨u, m₁, m₂, q₁, q₂, V₁, V₂, h1, h2, b₁, b₂, k₁, k₂, rfl⟩ :=
    piece_site (g.start.trans hrc) (by linarith) hm hp ho
  have l1 := g.low u d (d - c) m₁ i o q₁ V₁ (hrc.trans h1) h2 hdf b₁ k₁
    ((min_le_left _ _).trans hn.1) hcd (by linarith) (by linarith)
  have l2 := g.low c u (d - c) m₂ o j q₂ V₂ hrc h1 (h2.trans hdf) b₂ k₂
    ((min_le_right _ _).trans hn.2) hcd (by linarith) (by linarith)
  have c1 : pathCost X (d - c) (q₁ + q₂) = pathCost X (d - u) q₁ + pathCost X (u - c) q₂ := by
    rw [← cost_add, show d - u + (u - c) = d - c by ring]
  have h4 := F.anti (d - u) (d - c) ((i:ℝ) - o) (by linarith) (by linarith)
  have h5 := F.nonneg (u - c) ((o:ℝ) - j) (by linarith)
  have h6 := F.nonneg (d - c) ((i:ℝ) - o) (by linarith)
  have hε := g.eps_le
  have h7 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 - ε by linarith)
  have h8 := mul_nonneg (show 0 ≤ 1 - ε by linarith) h5
  have h9 := mul_le_mul_of_nonneg_right hε h6
  refine F.solve (g.base.trans hcd) (by positivity) ?_
  nlinarith

/-- **The bounds for all parts.** -/
lemma conclude {Z : ℝ} (hZ : 0 ≤ Z) (slow : ∀ l, s ≤ l → B₀ * (Z * A l ^ 2 / l) < Q)
    (bound : ∀ a b m i j p, r ≤ a → s ≤ b - a → b ≤ f → Between X a b m → m ⊆ w →
      Part X ω r w x y q a b m i j p → |(i:ℝ) - j| ≤ Z * A (b - a) ^ 2) :
    PiecesBounded X A r s (2 * (1 + C * (2 * (2 * C * (1 + Z) ^ n + 4 * e)))) w x y q ω := by
  intro a b m hra hs hm hmw i j q₁ q₂ q₃ V₁ V₂ V₃ k₁ k₂ k₃ hq
  have F := g.frame
  have hs0 := g.s_pos
  have he := g.one
  have hC := F.C_ge
  -- a part inside w ends at most at the age f
  have hbf : b ≤ f := by
    by_contra hn
    have hf : f < b := not_le.1 hn
    have hα : (0:ℝ) < X.α := X.pos
    have hb0 : 0 ≤ b := by linarith [g.start]
    have ha0 : 0 ≤ a := g.start.trans hra
    have h1 : max (X.physical a) (X.physical f) < X.physical b := by
      refine max_lt (physical_lt X ha0 (by linarith)) ?_
      rcases le_or_gt 0 f with h | h
      · exact physical_lt X h hf
      · have : X.physical f = 0 :=
          Real.toNNReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg h.le hα.le)
        rw [this]
        exact bot_lt_iff_ne_bot.2 (by
          have := physical_lt X ha0 (show a < b by linarith)
          exact (bot_le.trans_lt this).ne')
    obtain ⟨u, hu1, hu2⟩ := exists_between h1
    obtain ⟨h3, h4⟩ := max_lt_iff.1 hu1
    exact ((g.window.2 (hmw (hm.1 ⟨h3, hu2⟩))).2).not_gt h4
  have hP : Part X ω r w x y q a b m i j q₂ := ⟨q₁, q₃, V₁, V₂, V₃, k₁, k₂, k₃, hq⟩
  have N := g.near a b m i j q₂ hra hs hbf hm hmw hP
  have hA := F.one _ (g.base.trans hs)
  have hl0 : 0 < b - a := by linarith
  have hz := bound a b m i j q₂ hra hs hbf hm hmw hP
  have hB := F.B₀_ge
  have hz' : B₀ * (|(i:ℝ) - j| / (b - a)) < Q := by
    refine lt_of_le_of_lt ?_ (slow _ hs)
    gcongr
  have hzQ : |(i:ℝ) - j| ≤ Q * (b - a) := by
    rw [← div_le_iff₀ hl0]
    have : 0 ≤ |(i:ℝ) - j| / (b - a) := by positivity
    nlinarith
  have h1 : Φ (b - a) ((i:ℝ) - j) ≤ C * A (b - a) * (1 + Z) ^ n := by
    refine (F.poly _ _ (g.base.trans hs) hz').trans ?_
    have : |(i:ℝ) - j| / A (b - a) ^ 2 ≤ Z := (div_le_iff₀ (by positivity)).2 hz
    gcongr
  have h0 := F.nonneg (b - a) ((i:ℝ) - j) hl0.le
  have hε := g.eps_le
  set G := 2 * C * (1 + Z) ^ n + 2 * e with hGdef
  have hG0 : 0 ≤ 2 * C * (1 + Z) ^ n := by positivity
  have hup : pathCost X (b - a) q₂ ≤ G * A (b - a) := by
    have h2 := g.parent hra hs hbf hm hmw hP hzQ
    have h3 := mul_le_mul_of_nonneg_right hε h0
    rw [hGdef]
    nlinarith
  have hlo : -(e * A (b - a)) ≤ pathCost X (b - a) q₂ := by
    have h2 := g.low a b (b - a) m i j q₂ V₂ hra (by linarith) hbf hm k₂
      ((min_le_left _ _).trans N.1) hs le_rfl (by linarith)
    have h3 := mul_nonneg (show 0 ≤ 1 - ε by linarith) h0
    linarith
  have hG : 0 ≤ G := by rw [hGdef]; linarith
  have e1 : 2 * C * (1 + Z) ^ n + 4 * e = G + 2 * e := by rw [hGdef]; ring
  rw [e1]
  have big : G ≤ 2 * (1 + C * (2 * (G + 2 * e))) := by nlinarith
  refine ⟨fun o ho o' ho' => ?_, abs_le.2 ⟨?_, hup.trans ?_⟩⟩
  · have h2 := g.visits hra hs hbf hm N k₂ hG hup ho
    have h3 := g.visits hra hs hbf hm N k₂ hG hup ho'
    have e2 : (o:ℝ) - o' = ((i:ℝ) - o') - ((i:ℝ) - o) := by ring
    rw [e2]
    refine (abs_sub _ _).trans ?_
    linarith
  · refine le_trans (neg_le_neg ?_) hlo
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [hGdef] at big ⊢
    linarith
  · exact mul_le_mul_of_nonneg_right big (by linarith)

end Env

end TetrominoDeposition.Mix.Ordinary
