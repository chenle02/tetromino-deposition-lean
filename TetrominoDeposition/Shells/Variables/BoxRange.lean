/-
Le Chen. A visit and an upper price bound confine the path. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Slice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

abbrev StrongBox (D : Setup) (T A : ℝ) (o : ZeroOption) (p : History) :=
  Box p o (A^(D.k+1)*D.S.W T)

abbrev BaseVisit (D : Setup) (T A : ℝ) (o : ZeroOption) (p : History) :=
  Anchor p o (A^D.k*D.S.W T)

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

end TetrominoDeposition.Shells.Variables
