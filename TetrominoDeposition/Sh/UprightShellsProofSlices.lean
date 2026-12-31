/-
Le Chen. T:sh-order, I10g, P:sh-bar-count IV.2. Book, Chapter 20. Subpaths inside a fixed
box. Adapted from Shells.Variables, modules Frame, Slice, BoxRange.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofActions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

section Frame

open Cell (AxisZ)

/-- All these data will be obtained from the same reader. -/
abbrev Active (D : Setup) (j : ℕ) (X : AxisZ) :=
  Action D.S D.F D.v D.ε D.q D.L D.N j X

structure Frame (D : Setup) (j : ℕ) (X : AxisZ) (T A : ℝ) : Prop where
  act : Active D j X
  ht : D.L ≤ T
  ha : minimumSize D ≤ A
  c : Scope D.S j D.N T A

def Limited (D : Setup) (T A : ℝ) (p : History) :=
  p.uprightCost D.v ≤ A^D.k * D.S.B T

variable {D : Setup} {j : ℕ} {X : AxisZ} {T A : ℝ}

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

end Frame

section Slice

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

abbrev fare (D : Setup) (p : History) (a b : Layer) :=
  (p.restrict a b).uprightCost D.v

lemma cost_three (hc : Cutting X) (hp : p.Valid X o)
    (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) (v : ℝ) :
    p.uprightCost v = (p.restrict p.first a).uprightCost v + (p.restrict a b).uprightCost v +
      (p.restrict b p.last).uprightCost v := by
  rw [cost_split hc hp hb v,
    cut_cost hc hp (on_first hp) ha hb ha.2.1 hab v]

namespace Frame
variable (f : Frame D j X T A) (hp : p.Valid X o)
  (t : Fits p T (A^D.N*T)) (box : Framed D T A o p)
include f hp t box

lemma slice (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) :
    (1-D.ε)*D.F.Φ (elapsed a b) (jump p a b) - A^3*D.S.B T ≤ fare D p a b := by
  have ht := fits_sub t ha hb
  have h := f.lower o (p.restrict a b) (cut_valid f.cut hp ha hb hab) ht.1 ht.2.1 ht.2.2
    (cut_box f.cut hp ha hb box)
  have he : (p.restrict a b).finish = p.site b :=
    cut_site f.cut hp ha hb ⟨hab,le_rfl⟩
  rw [he] at h
  have h0 := f.hA0
  have hB := f.hB
  exact (sub_le_sub_left (mul_le_of_le_one_right (by positivity)
    (toll_one f.ht1 D.phys.decay_pos ht.2.2)) _).trans h

lemma slice_floor (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) :
    -(A^3*D.S.B T) ≤ fare D p a b := by
  have h := f.slice hp t box ha hb hab
  have hi := mul_nonneg (show 0 ≤ 1-D.ε by linarith [D.half])
    (D.shape.nonneg (elapsed a b) (jump p a b) (sub_nonneg.mpr (time_mono hab)))
  linarith only [h,hi]

lemma slice_ceiling (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) :
    fare D p a b ≤ p.uprightCost D.v + 2*(A^3*D.S.B T) := by
  rw [cost_three f.cut hp ha hb hab]
  have h₁ := f.slice_floor hp t box (on_first hp) ha ha.2.1
  have h₂ := f.slice_floor hp t box hb (on_last hp) hb.2.2
  unfold fare at *
  linarith only [h₁,h₂]

end Frame

end Slice

section BoxRange

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

namespace Frame
variable (f : Frame D j X T A)
include f

lemma error_small : A^3*D.S.B T ≤ A^D.k*D.S.B T :=
  mul_le_mul_of_nonneg_right (f.A_ex ((by decide : 3 ≤ 8).trans D.k_large)) f.hB.le

lemma narrow (hs : StrongBox D T A o p) : Framed D T A o p :=
  hs.mono (mul_le_mul_of_nonneg_right (f.A_power (le_trans (Nat.le_succ _) D.gap)) f.hW.le)

variable (hp : p.Valid X o) (t : Fits p T (A^D.N*T)) (box : Framed D T A o p)
  (pr : Limited D T A p)
include hp t box pr

lemma slice_price (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) :
    |fare D p a b| ≤ 3*A^D.k*D.S.B T := by
  unfold Limited at pr
  rw [abs_le]
  have hh := f.slice_floor hp t box ha hb hab
  have hu := f.slice_ceiling hp t box ha hb hab
  have hm := f.error_small
  have hn := f.hB
  have ha' := f.hA0
  have he : 0 ≤ A^3*D.S.B T := by positivity
  constructor <;> linarith only [pr,hh,hu,hm,he]

lemma slice_dual (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) :
    D.F.Φ (elapsed a b) (jump p a b) ≤ 8*A^D.k*D.S.B T := by
  have hh := half_price D.shape D.half (sub_nonneg.mpr (time_mono hab))
    (f.slice hp t box ha hb hab)
  linarith only [hh,f.error_small,(abs_le.mp (f.slice_price hp t box pr ha hb hab)).2]

lemma slice_jump (ha : p.On o a) (hb : p.On o b) :
    |jump p a b| ≤ (1+D.F.C*(8*A^D.k))*D.S.W T := by
  have step : ∀ {a b}, p.On o a → p.On o b → a ≤ b →
      |jump p a b| ≤ (1+D.F.C*(8*A^D.k))*D.S.W T := by
    intro a b ha hb hab
    exact (D.linear T f.ht).disp D.phys D.shape f.ht0
      (sub_nonneg.mpr (time_mono hab)) (fits_sub t ha hb).2.2
      (f.slice_dual hp t box pr ha hb hab)
  rcases le_total a b with h|h
  · exact step ha hb h
  · unfold jump
    rw [abs_sub_comm]
    exact step hb ha h

lemma strong (hv : BaseVisit D T A o p) : StrongBox D T A o p := by
  obtain ⟨a,ha,hx⟩ := hv
  intro b hb
  apply from_anchor hx (f.slice_jump hp t box pr ha hb)
  rw [← add_mul,pow_succ]
  apply mul_le_mul_of_nonneg_right _ f.hW.le
  have hn := f.A_one D.k
  linarith only [hn,mul_le_mul_of_nonneg_right f.margin (zero_le_one.trans hn)]

end Frame

end BoxRange

end TetrominoDeposition.Shells.Variables.BarSwap
