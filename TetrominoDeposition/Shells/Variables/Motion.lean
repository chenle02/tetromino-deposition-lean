/-
Le Chen. Shrinking duration and short-range motion at any second time scale. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.RemoveBox

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

lemma Scales.Physical.contract {S : Scales} {v : ℝ → ℝ}
    (s : S.Physical v) (hu : S.t₀ ≤ u) (hut : u ≤ T) :
    S.B u ≤ S.R * (u/T)^S.a * S.B T := by
  have hu' := s.t₀_pos.trans_le hu
  have ht := hu'.trans_le hut
  rw [mul_right_comm, show (u/T)^S.a = ((T/u)^S.a)⁻¹ by
    rw [← Real.inv_rpow (div_nonneg ht.le hu'.le),inv_div]]
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rw [mul_comm]
  exact s.lowerRatio hu hut

namespace Frame
variable (f : Frame D j X T A)
include f

lemma price_floor (hp : p.Valid X o) (t : Fits p T (A^D.N*T)) (hv : BaseVisit D T A o p) :
    -(A^3*D.S.B T*toll T D.γ p.duration) ≤ p.cost D.v := by
  have ha := f.hA0
  have hb := f.hB
  have ht := f.ht0
  have hi : 0 ≤ A^3*D.S.B T*toll T D.γ p.duration := by unfold toll; positivity
  rcases le_total 0 (p.cost D.v) with h|h
  · exact (neg_nonpos.mpr hi).trans h
  have hs := f.bound hp t hv (h.trans (by positivity : 0 ≤ A^D.k*D.S.B T))
  have hl := f.lower o p hp t.1 t.2.1 t.2.2 (f.narrow hs)
  have hn : 0 ≤ p.duration := sub_nonneg.mpr (time_mono hp.2.2.1)
  have hpos := mul_nonneg (by linarith [D.half] : 0 ≤ 1-D.ε)
    (D.shape.nonneg _ ((p.finish:ℝ)-p.start) hn)
  linarith only [hpos,hl]

lemma pos_margin : 1 + D.F.C * (8*A^D.k) ≤ A^(D.k+1) := by
  rw [pow_succ]
  have h := f.A_one D.k
  linarith only [h,mul_le_mul_of_nonneg_right f.margin (zero_le_one.trans h)]

lemma motion (hp : p.Valid X o) (t : Fits p T (A^D.N*T))
    (bx : Framed D T A o p) (pr : Limited D T A p)
    (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b)
    (hu : D.L ≤ u) (hu' : u ≤ T) (hh : elapsed a b ≤ u) :
    |jump p a b| ≤ A^(D.k+1)*D.S.B T*D.S.B u := by
  have hu0 := zero_lt_one.trans_le (D.unit.trans hu)
  have hb' := D.phys.pos _ hu0
  have hl := f.slice_dual hp t bx pr ha hb hab
  have h1 := (D.linear u hu).disp (L:=8*A^D.k*D.S.B T/D.S.B u) D.phys D.shape hu0
    (sub_nonneg.mpr (time_mono hab)) hh (by rw [div_mul_cancel₀ _ hb'.ne']; exact hl)
  have h2 := D.phys.mono (mem_Ioi.mpr hu0) (mem_Ioi.mpr f.ht0) hu'
  refine h1.trans ?_
  change (1+_)*D.S.B u^2 ≤ _
  rw [pow_two,← mul_assoc,add_mul,one_mul,mul_assoc D.F.C, div_mul_cancel₀ _ hb'.ne']
  apply mul_le_mul_of_nonneg_right _ hb'.le
  linarith only [h2,mul_le_mul_of_nonneg_right f.pos_margin f.hB.le]

end Frame

end TetrominoDeposition.Shells.Variables
