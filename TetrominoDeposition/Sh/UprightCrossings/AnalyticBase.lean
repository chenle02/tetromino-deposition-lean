/-
Le Chen. T:sh-order, I13e–g. D1, comparison data and logarithmic bounds for panel costs.
Book, Chapter 20. Adapts Sh.AnchorCrossings.AnalyticBase.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Comparison
public import TetrominoDeposition.Shells.Lines.Logs

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter

namespace TetrominoDeposition.Sh.Upright.Crossing

open Shells
open Cell (AxisZ)
open Variables (Scales)
open Interior (exitError)
open Lines (LogBound)

/-- The common dual estimates used along with the slab comparison. Only
positive durations enter these bounds. -/
structure Analytic (S : Scales) (g : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (q C : ℝ) (k : ℕ) where
  phys : S.Physical g
  hC : 1 ≤ C
  hk : 1 ≤ k
  nonneg : ∀ h x, 0 < h → 0 ≤ Φ h x
  decreasing : ∀ h t x, 0 < h → h ≤ t → Φ t x ≤ Φ h x
  F : ℝ
  q' : ℝ
  m : ℕ
  hF : 1 ≤ F
  hq : q' ∈ Ioc 0 q
  hm : 1 ≤ m
  bounds : ∀ᶠ t : ℝ in atTop, ∀ x,
    (S.W t ≤ |x| → S.B t * (|x| / S.W t) / F ≤ Φ t x) ∧
    (|x| ≤ q'*t → Φ t x ≤ F * S.B t * (1 + |x| / S.W t)^m)

namespace Analytic

variable {S : Scales} {g : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {q C : ℝ} {k : ℕ}
  (A : Analytic S g Φ q C k) {D Dbox : ℝ}

def c := 1/(2*A.F)

theorem c_pos : 0 < A.c := by
  have := zero_lt_one.trans_le A.hF
  unfold c
  positivity

/-- Both the enlarged box and the face window lie within this radius in panel widths. -/
def radius (D Dbox : ℝ) := 2*D+4+(Dbox+1)

def price (R u : ℝ) := 2*A.F*(1+16*R)^A.m + exitError S R C u k

def reach (R u : ℝ) := 2*A.F*(A.price R u+2*(exitError S R C u k+3))

/-- The same budget covers link costs, confinement and all consecutive runs.
Only the logarithm in the last error sees the ratio of the two widths. -/
def required (D Dbox : ℝ) (K : ℕ) (u : ℝ) :=
  let R := radius D Dbox
  A.price R u + (A.reach R u + R) + (exitError S (2*(D+1)*K) C u k + 3)

theorem required_log {u : ℕ → ℝ} (hD : 2 ≤ D) (hDb : 1 ≤ Dbox)
    (hu : ∀ K, 1 ≤ u K) (hu' : LogBound u) :
    LogBound fun K => A.required D Dbox K (u K) := by
  let R := radius D Dbox
  have hR : 0 < R := by unfold R radius; linarith
  have hF := zero_lt_one.trans_le A.hF
  have hu₀ K := zero_le_one.trans (hu K)
  have hE : LogBound fun K => exitError S R C (u K) k :=
    Lines.error_log A.phys k (fun _ => hR.le) hu₀ hu' (LogBound.const _)
  have hP : LogBound fun K => A.price R (u K) :=
    (LogBound.const (2*A.F*(1+16*R)^A.m)).add hE
  have hX : LogBound fun K => A.reach R (u K) := by
    have h₁ : LogBound fun K => A.price R (u K)+2*(exitError S R C (u K) k+3) := by
      refine ((hP.add (hE.add hE)).add (LogBound.const 6)).mono fun K _ => ?_
      linarith
    refine (LogBound.const (2*A.F)).mul h₁ fun K => ?_
    have : 0 < exitError S R C (u K) k := Interior.exit_error_pos A.phys hR (hu K) A.hC
    unfold price
    positivity
  have hD₀ : 0 ≤ 2*(D+1) := by linarith
  have hY : LogBound fun K => exitError S (2*(D+1)*K) C (u K) k := by
    refine Lines.error_log A.phys k (fun K => mul_nonneg hD₀ K.cast_nonneg) hu₀ hu' ?_
    simpa only [pow_one] using LogBound.log_pow hD₀ 1
  exact (hP.add (hX.add (LogBound.const R))).add (hY.add (LogBound.const 3))

/-- A full-panel lower estimate, uniform over the comparison parameter and centre. -/
def Lower (T : ℝ) : Prop :=
  ∀ (R u a y : ℝ) (X : AxisZ) (p : History), 0 < R → 1 ≤ u →
    Parts.Comparison S (g 0) Φ q C k a T y u X → p.Valid X none →
    a ≤ time p.first → time p.last ≤ a+T →
    min |(p.start:ℝ)-y| |(p.finish:ℝ)-y| ≤ R*S.W T →
      |(p.finish:ℝ)-p.start|/(2*A.F*S.B T) - (exitError S R C u k+3)*S.B T ≤ cost (g 0) p

/-- The upper estimate is only needed on long subintervals of one panel. -/
def Upper (R u s : ℝ) : Prop :=
  ∀ (a y : ℝ) (X : AxisZ), Parts.Comparison S (g 0) Φ q C k a s y u X →
    ∀ b e : Layer, IsLayer none b → IsLayer none e → a ≤ time b → time e ≤ a+s →
      s/8 ≤ time e-time b → ∀ i j : ℤ, |(i:ℝ)-y| ≤ R*S.W s → |(j:ℝ)-y| ≤ R*S.W s →
        ∃ p, Endpoints X none b e i j p ∧ cost (g 0) p ≤ A.price R u*S.B s

structure Ready (D Dbox u s : ℝ) : Prop where
  size : 2 ≤ D
  box : 1 ≤ Dbox
  level : 1 ≤ u
  base : S.t₀ ≤ s
  width : 1 ≤ S.W s
  lower : ∀ T : ℝ, s ≤ T → A.Lower T
  upper : A.Upper (radius D Dbox) u s

end Analytic

end TetrominoDeposition.Sh.Upright.Crossing
