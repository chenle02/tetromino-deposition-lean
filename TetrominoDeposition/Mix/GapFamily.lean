/-
Le Chen. The setting of the contradiction for the speed gap along a
sequence of diagrams. The constants are one record of numbers, chosen before the diagrams, and
the times are record times of different diagrams. The estimates of the library at one diagram
apply to each member. Book, Chapter 14, L:power-record-slope.
-/
module

public import TetrominoDeposition.Ages.GapRow

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix

open Ages Ages.Diagram Graphical

universe v

/-- The constants of `Ages.Diagram.GapSetup`, without a diagram. -/
structure GapNumbers (cap : ℝ) where
  a : ℝ
  γ : ℝ
  c : ℝ
  C : ℝ
  M : ℝ
  k : ℝ
  K : ℝ
  ζ : ℝ
  A : ℝ
  b : ℝ
  L : ℝ
  d : ℝ
  D : ℝ
  ha : 0 < a
  hcap : cap ∈ Ioc (0:ℝ) 1
  hc : 0 < c
  hC : 0 < C
  hM : 0 < M
  hk : 0 < k
  hK : 0 < K
  hζ : 0 < ζ
  hA : 1 < A
  hb : 0 < b
  hL : 0 < L
  hd : 0 < d
  hD : 0 < D

/-- The estimates of `GapSetup` for one diagram and one flat limit, with the given constants. -/
structure GapNumbers.Holds {cap : ℝ} (p : GapNumbers cap) {Ω : Type v} [MeasurableSpace Ω]
    (X : Diagram Ω) (ν : Measure (Profile ℝ)) : Prop where
  line : LineInput.{v}
  kernel : X.KernelInput
  scores : X.ScoreBounds p.a p.c p.C
  speed : X.SpeedInput p.a p.γ p.M
  horizons : X.Horizons p.a (1/8) cap p.k p.K
  ratios : X.FlatRatios cap p.ζ p.A p.b p.L
  stat : X.StationaryBounds cap p.d p.D
  limit : X.FlatLimit ν
  inv : X.Invariant ν

/-- The library's setup. Its constants are those of the record by definition. -/
abbrev GapNumbers.Holds.setup {cap : ℝ} {p : GapNumbers cap} {Ω : Type v} [MeasurableSpace Ω]
    {X : Diagram Ω} {ν : Measure (Profile ℝ)} (h : p.Holds X ν) : X.GapSetup ν cap :=
  ⟨p.a,p.γ,p.c,p.C,p.M,p.k,p.K,p.ζ,p.A,p.b,p.L,p.d,p.D,p.ha,p.hcap,p.hc,p.hC,p.hM,p.hk,p.hK,
    p.hζ,p.hA,p.hb,p.hL,p.hd,p.hD,h.line,h.kernel,h.scores,h.speed,h.horizons,h.ratios,h.stat,
    h.limit,h.inv⟩

/-- Diagrams X n with flat limits ν n and common constants, and record times that grow, along
which each deterministic site is close to the fitted slope. For one diagram this is `GapRow`. -/
structure GapFamily (cap : ℝ) where
  num : GapNumbers cap
  Ω : ℕ → Type v
  space : ∀ n, MeasurableSpace (Ω n)
  X : ∀ n, Diagram (Ω n)
  ν : ℕ → Measure (Profile ℝ)
  holds : ∀ n, num.Holds (X n) (ν n)
  time : ℕ → ℝ
  level : ℕ → ℕ
  one : ∀ n, 1 ≤ time n
  grow : Tendsto time atTop atTop
  record : ∀ n, (X n).envelope 0 (1/8) (time n) = 1+(X n).fluct (time n) 0
  lower : ∀ n, (2:ℝ)^(level n) ≤ (X n).width 0 (1/8) cap (time n)
  upper : ∀ n, (X n).width 0 (1/8) cap (time n) < 2*(2:ℝ)^(level n)
  point : ∀ A : ℝ, 1 ≤ A → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    let t := time n
    let h := (X n).slope 0 (1/8) cap t
    ∀ i : ℤ, |(i:ℝ)| ≤ A*(X n).width 0 (1/8) cap t →
      (ν n).real {P | ε*(X n).envelope 0 (1/8) t < |P i-gapSlope h (level n) P*i*h|} ≤ ε

namespace GapFamily

variable {cap : ℝ} (Y : GapFamily.{v} cap)

instance (n : ℕ) : MeasurableSpace (Y.Ω n) := Y.space n

/-- The library's setup for the member n. -/
abbrev G (n : ℕ) : (Y.X n).GapSetup (Y.ν n) cap := (Y.holds n).setup

instance (n : ℕ) : IsProbabilityMeasure (Y.ν n) := (Y.holds n).limit.1

abbrev B (n : ℕ) := (Y.X n).envelope 0 (1/8) (Y.time n)
abbrev H (n : ℕ) := (Y.X n).slope 0 (1/8) cap (Y.time n)
abbrev W (n : ℕ) := (Y.X n).width 0 (1/8) cap (Y.time n)
abbrev S (n : ℕ) := gapSlope (Y.H n) (Y.level n)

def gain (n : ℕ) := (Y.X n).current (Y.time n) 0

def out (n : ℕ) (z : Profile ℝ × Y.Ω n) := repin ((Y.X n).evolve (Y.time n) z.1 z.2)

def affine (n : ℕ) (P : Profile ℝ) (i : ℤ) := Y.S n P*i*Y.H n

def dev (n : ℕ) (P : Profile ℝ) (i : ℤ) := P i - Y.affine n P i

lemma WH (n : ℕ) : Y.W n * Y.H n = Y.B n := (Y.G n).WH (Y.one n)

lemma B_pos (n : ℕ) : 0 < Y.B n := (Y.G n).B_pos (Y.one n)

/-- The mean slope is bounded by one constant for all members. -/
lemma mean_slope (n : ℕ) : (∫ P, |Y.S n P| ∂Y.ν n) ≤ 3*Y.num.D :=
  (Y.G n).slope_mean (Y.one n) (Y.upper n).le

lemma B_grow : Tendsto Y.B atTop atTop :=
  tendsto_atTop_mono (fun n => envelope_lower (Y.G n).scores (Y.G n).zero_band (Y.one n))
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp Y.grow)

lemma W_grow : Tendsto Y.W atTop atTop :=
  tendsto_atTop_mono (fun n => (Y.G n).B_le_W (Y.one n)) Y.B_grow

lemma point_small {A ε δ : ℝ} (hA : 1 ≤ A) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n →
      (Y.ν n).real {P | ε*Y.B n < |Y.dev n P i|} ≤ δ := by
  filter_upwards [Y.point A hA (min ε δ) (lt_min he hd)] with n hn
  intro i hi
  refine le_trans ?_ ((hn i hi).trans (min_le_right _ _))
  exact measureReal_mono fun _ hx => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (min_le_left ε δ) (Y.B_pos n).le) hx

lemma level_large (J : ℕ) : ∀ᶠ n in atTop, J ≤ Y.level n := by
  filter_upwards [Y.W_grow.eventually (eventually_ge_atTop (2*2^J))] with n hn
  have ht := lt_of_le_of_lt hn (Y.upper n)
  exact le_of_not_gt fun h => ht.not_ge
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two h.le) zero_le_two)

end GapFamily

end TetrominoDeposition.Mix
