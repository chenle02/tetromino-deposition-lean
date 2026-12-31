/-
Le Chen. The tests of `UniformRange` as local tests of the marked
clocks, for the best rewards of the sticky layer, and the range at the top of a box from the
range at its bottom. Book, Chapter 19, proof of L:mix-a14, second paragraph.
-/
module

public import TetrominoDeposition.Mix.BoxRedrawPair
public import TetrominoDeposition.Mix.TouchPaths

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.SpatialTest Cell.BoxRedraw

section Paths

variable {d K G W : ℝ} {n : Counts} {w : Noise} {a b : Time} {x₀ : ℤ}

/-- When the routes from the box are short and the best rewards at the bottom are flat, the best
rewards at the top are flat. -/
lemma flat_top (hn : good n) (hab : a ≤ b)
    (calm : ∀ y₀ : ℤ, |(y₀:ℝ) - x₀| ≤ W → ∀ t ∈ Icc a b, ∀ (e : Bool) (c : List ℤ) (y : ℤ) (q : ℝ),
      NoiseRoute d n w a e t y₀ c y q → |(y:ℝ) - y₀| ≤ K ∧ |q| ≤ K)
    (flat : ∀ y z : ℤ, |(y:ℝ) - x₀| ≤ W + K → |(z:ℝ) - x₀| ≤ W + K →
      layerBest d n w true a y ≤ layerBest d n w true a z + G)
    {y z : ℤ} (hy : |(y:ℝ) - x₀| ≤ W) (hz : |(z:ℝ) - x₀| ≤ W) :
    layerBest d n w true b y ≤ layerBest d n w true b z + (2*K + G) := by
  have cut (y : ℤ) (hy : |(y:ℝ) - x₀| ≤ W) : ∃ (y' : ℤ) (q : ℝ), |(y':ℝ) - x₀| ≤ W + K ∧ |q| ≤ K ∧
      layerBest d n w true b y ≤ q + layerBest d n w true a y' ∧
      q + layerBest d n w true a y' ≤ layerBest d n w true b y := by
    obtain ⟨c,i,h⟩ := (layer_spec hn d w true b y).1
    obtain ⟨y',c₁,c₂,q₁,q₂,-,hq,h₁,h₂⟩ := h.cut_at (s := a) hab (zero_le (a := a))
    obtain ⟨g1,g2⟩ := calm y hy b ⟨hab,le_rfl⟩ true c₁ y' q₁ h₁
    refine ⟨y',q₁,?_,g2,?_,layer_ge hn h₁ hab⟩
    · have := abs_sub_le (y':ℝ) y x₀
      linarith
    · have := (layer_spec hn d w true a y').2 _ _ _ h₂
      linarith
  obtain ⟨y',q,h1,h2,h3,-⟩ := cut y hy
  obtain ⟨z',p,k1,k2,-,k4⟩ := cut z hz
  have := flat y' z' h1 k1
  linarith [(abs_le.1 h2).2, (abs_le.1 k2).1]

end Paths

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The best rewards are the scores at slope zero. -/
lemma layer_score : ∀ᵐ ω ∂X.law, ∀ (t : Time) (y : ℤ),
    layerBest X.d (eClocks X ω) (sNoise X ω) true t y = X.score 0 t 0 y ω := by
  filter_upwards [read_all X] with ω hω t y
  have hw : X.slab 0 t = Cell.initialWindow (X.physical t) := by
    apply Subtype.ext
    simp [Diagram.slab, Cell.moveWindow, Cell.initialWindow, Diagram.physical]
  rw [← closed_rest, rest_score hω, Diagram.score, hw, zero_div]

/-- A box of the marked clocks grows with its sites and with its duration. -/
lemma strip_grow {Z Z' : Set ℤ} {A A' B B' : Time} (hZ : Z ⊆ Z') (hA : A' ≤ A) (hB : B ≤ B')
    (p : Cell.Tag) : strip Z (X.physical A) (X.physical B) p ⊆
      strip Z' (X.physical A') (X.physical B') p :=
  fun _ hv => ⟨hZ hv.1,(phys_mono X hA).trans_lt hv.2.1,hv.2.2.trans (phys_mono X hB)⟩

/-- The range tests at the distance 2^k as local tests of the marked clocks. -/
theorem range_tests.{v} {om C c : ℝ} {S : Type v} [MeasurableSpace S] (X : Diagram S)
    (hU : ∀ α : unitInterval, 0 < (α : ℝ) → ∀ (t : Time) (i : ℤ) (n : ℕ), 1 ≤ n →
      let R : ℕ → Time := fun e => 2 ^ e * n
      ∃ F : (e : ℕ) → Set (closeSites i (R e) → Time → ℕ × ℝ), (∀ e, MeasurableSet (F e)) ∧
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α →
          let box : (e : ℕ) → Set S := fun e =>
            {ω | boxInput (eClocks X) (sNoise X) (closeSites i (R e)) (t - R e) t ω ∈ F e}
          (∀ᵐ ω ∂X.law, (∃ j : ℤ, |j - i| ≤ n ∧
            2 * (n : ℝ) < |X.score 0 t 0 j ω - X.score 0 t 0 i ω|) → ∃ e, ω ∈ box e) ∧
          ∀ e, X.law.real (box e) ≤ C * Real.exp (-(c * (R e : ℝ) ^ (1 - om))))
    (t : Time) (i : ℤ) (k : ℕ) :
    ∃ Ψ : ℕ → Set ClockField,
      (∀ e, IsLocal (strip (slabSites i ((2:ℝ) ^ (e+k))) (X.physical (t - 2 ^ (e+k) : Time))
        (X.physical t)) (Ψ e)) ∧
      (∀ᵐ ω ∂X.law, (∀ e, clocksOf X.N X.B ω ∉ Ψ e) → ∀ j : ℤ, |(j:ℝ) - i| ≤ 2 ^ k →
        |layerBest X.d (eClocks X ω) (sNoise X ω) true t j -
          layerBest X.d (eClocks X ω) (sNoise X ω) true t i| ≤ 2 * 2 ^ k) ∧
      ∀ e, X.law {ω | clocksOf X.N X.B ω ∈ Ψ e} ≤
        ENNReal.ofReal (C * Real.exp (-(c * ((2:ℝ) ^ (e+k)) ^ (1 - om)))) := by
  obtain ⟨F,mF,hF⟩ := hU X.α X.pos t i (2 ^ k) Nat.one_le_two_pow
  obtain ⟨sub,chance⟩ := hF S X rfl
  have eR (e : ℕ) : (2:Time) ^ e * ((2 ^ k : ℕ) : Time) = 2 ^ (e+k) := by push_cast; ring
  have eR' (e : ℕ) : (((2:Time) ^ e * ((2 ^ k : ℕ) : Time) : Time) : ℝ) = 2 ^ (e+k) := by
    rw [eR]; push_cast; rfl
  have loc := ae_all_iff.2 fun e : ℕ => box_local X
    (closeSites i (((2:Time) ^ e * ((2 ^ k : ℕ) : Time) : Time) : ℝ))
    (tsub_le_self : t - (2:Time) ^ e * ((2 ^ k : ℕ) : Time) ≤ t)
  refine ⟨fun e => boxTest X (closeSites i (((2:Time) ^ e * ((2 ^ k : ℕ) : Time) : Time) : ℝ))
    (t - (2:Time) ^ e * ((2 ^ k : ℕ) : Time)) t (F e),fun e => ?_,?_,fun e => ?_⟩
  · refine (boxTest_local X (mF e)).mono (strip_grow X (fun z hz => ?_) (by rw [eR]) le_rfl)
    have hz' : |(z:ℝ) - i| ≤ (((2:Time) ^ e * ((2 ^ k : ℕ) : Time) : Time) : ℝ) := hz
    rw [eR'] at hz'
    exact hz'
  · filter_upwards [sub, loc, layer_score X] with ω h1 h2 h3 h4 j hj
    rw [h3, h3]
    by_contra h5
    obtain ⟨e,he⟩ := h1 ⟨j,by exact_mod_cast hj,by push_cast; exact not_le.1 h5⟩
    exact h4 e ((h2 e (F e)).2 he)
  · have h := chance e
    rw [eR'] at h
    refine (measure_mono_ae ?_).trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (ENNReal.toReal_nonneg.trans h)).2 h)
    filter_upwards [loc] with ω h2 h4
    exact (h2 e (F e)).1 h4

end TetrominoDeposition.Mix
