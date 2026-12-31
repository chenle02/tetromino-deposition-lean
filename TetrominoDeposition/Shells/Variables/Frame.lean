/-
Le Chen. Parameters of a comparison and the spatial and time units. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.AllScales

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)

/-- The two displacement powers differ by a fixed amount, leaving
space for the change to the next smaller time scale. -/
def expense (F : Shape) : ℕ := 6*F.m + 8

structure Setup where
  S : Scales
  V : ℝ → ℝ
  F : Shape
  B₀ : ℝ
  J : ℝ
  ε : ℝ
  L : ℝ
  N : ℕ
  phys : S.Physical V
  shape : F.Valid S V B₀
  even : ∀ x, V (-x) = V x
  big : 1 < B₀
  shrink : 2 ≤ J
  ratio : B₀ * (S.R * J^S.b)^2 ≤ J/4
  tol : 0 < ε
  small : 20*J*ε ≤ 1
  gap : expense F + 2 ≤ N
  threshold : S.t₀ ≤ L
  linear : ∀ T, L ≤ T → LinearAt S F T
  poly : ∀ T, L ≤ T → PolyAt S F T
  grow : ∀ T, L ≤ T → 1 ≤ S.B T

abbrev Setup.v (D : Setup) := D.V 0
abbrev Setup.k (D : Setup) := expense D.F
abbrev Setup.γ (D : Setup) := decayPower D.S
abbrev Setup.q (D : Setup) := speedCap D.F

/-- All these data will be obtained from the same reader. -/
abbrev Active (D : Setup) (j : ℕ) (X : AxisZ) :=
  Action D.S D.F D.v D.ε D.q D.L D.N j X

def minimumSize (D : Setup) := max D.L (8+8*D.F.C)

structure Frame (D : Setup) (j : ℕ) (X : AxisZ) (T A : ℝ) : Prop where
  act : Active D j X
  ht : D.L ≤ T
  ha : minimumSize D ≤ A
  c : Scope D.S j D.N T A

/-- A window for the *time* endpoints. -/
def Fits (p : History) (T R : ℝ) :=
  -R ≤ time p.first ∧ time p.last ≤ R ∧ p.duration ≤ T

/-- Keep a visit to the bounded region, at either endpoint or in the interior. -/
def Anchor (p : History) (o : ZeroOption) (W : ℝ) :=
  ∃ a, p.On o a ∧ nearSite W (p.site a)

def Limited (D : Setup) (T A : ℝ) (p : History) :=
  p.cost D.v ≤ A^D.k * D.S.B T

def Framed (D : Setup) (T A : ℝ) (o : ZeroOption) (p : History) :=
  Box p o (A^D.N * D.S.W T)

variable {D : Setup} {j : ℕ} {X : AxisZ} {T A : ℝ}

lemma Setup.half (D : Setup) : D.ε ≤ 1/2 := by
  linarith [D.small,mul_le_mul_of_nonneg_right D.shrink D.tol.le,D.tol]

lemma Setup.unit (D : Setup) : 1 ≤ D.L := D.phys.t₀_ge.trans D.threshold
lemma Setup.k_large (D : Setup) : 8 ≤ D.k := Nat.le_add_left _ _
lemma Setup.C_pos (D : Setup) : 0 < D.F.C := zero_lt_one.trans_le D.shape.C_ge
lemma Setup.q_pos (D : Setup) : 0 < D.q := cap_pos D.shape
lemma Setup.J_pos (D : Setup) : 0 < D.J := by linarith [D.shrink]
lemma Setup.simple (D : Setup) : 8 ≤ minimumSize D :=
  le_max_of_le_right (by linarith [D.C_pos])

namespace Frame
variable (f : Frame D j X T A)
include f

lemma la : D.L ≤ A := (le_max_left _ _).trans f.ha
lemma ht1 : 1 ≤ T := D.unit.trans f.ht
lemma ht0 : 0 < T := zero_lt_one.trans_le f.ht1
lemma hA1 : 1 ≤ A := f.c.ha
lemma hA0 : 0 < A := zero_lt_one.trans_le f.hA1
lemma hA8 : 8 ≤ A := D.simple.trans f.ha
lemma margin : 8+8*D.F.C ≤ A := (le_max_right _ _).trans f.ha
lemma hB1 : 1 ≤ D.S.B T := D.grow _ f.ht
lemma hB : 0 < D.S.B T := zero_lt_one.trans_le f.hB1
lemma hW : 0 < D.S.W T := D.phys.W_pos f.ht0
lemma hW1 : 1 ≤ D.S.W T := one_le_pow₀ f.hB1
lemma cut : Cutting X := f.act.cut
lemma A_power {n m : ℕ} (h : n ≤ m) : A^n ≤ A^m := pow_le_pow_right₀ f.hA1 h
lemma A_one (n : ℕ) : 1 ≤ A^n := one_le_pow₀ f.hA1
lemma A_ex {n : ℕ} (h : n ≤ D.k) : A^n ≤ A^D.k := f.A_power h
lemma lower (o : ZeroOption) :
    Below D.F T D.γ (A^D.N*T) (A^D.N*D.S.W T) D.v D.ε (A^3*D.S.B T) X o :=
  f.act.lower T A f.ht f.la f.c o

lemma lift {B : ℝ} (h : A ≤ B) : Frame D j X T B := by
  have he := pow_le_pow_left₀ f.hA0.le h D.N
  exact ⟨f.act,f.ht,f.ha.trans h,f.c.ht,f.hA1.trans h,
    f.c.small.trans (mul_le_mul_of_nonneg_right he (radius_pos _).le),
    f.c.large.trans (mul_le_mul_of_nonneg_right he f.ht0.le)⟩

end Frame

end TetrominoDeposition.Shells.Variables
