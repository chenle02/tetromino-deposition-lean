/-
Le Chen. Give all rounding corrections back at the prescribed endpoint. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.TotalLower

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {X : AxisZ} {o : ZeroOption}
  {S : Scales} {F : Shape} {V : ℝ → ℝ} {B₀ v ε T γ R M G E U q D : ℝ}

theorem total_upper (f : F.Valid S V B₀) (ht : 1 ≤ T) (hg : 0 < γ)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hE : 0 ≤ E) (h0 : 1 ≤ E * toll T γ 0)
    (hq : 3*q ≤ F.q) (hq' : q ≤ 1) (hq0 : 1 ≤ q*(E*toll T γ 0))
    (hd : 2*F.C+1 ≤ D) (hv : v ≤ D)
    (hu : 2*D*(E * totalCharge γ) ≤ U) (huq : 2*U ≤ q*T)
    (hr : RegularAxis X) (hc : Cutting X)
    (upper : LeafUpper F T γ R (3*M+2*U) (G+F.C*(U+1)) v ε E X o) :
    Above F T R M G v ε q U X o := by
  intro a b la lb ha hb h x y hx hy hx' hg'
  have ht' : 0 < T := by linarith
  have hab := (earlier (a:=a) (b:=b) (sub_pos.mp (h.trans_gt ht'))).le
  obtain ⟨w,hw,hc'⟩ := divide ht hg la lb hab h.le
  let s := ((y:ℝ)-x)/T
  have hs : |s| ≤ q := by
    unfold s
    rw [abs_div,abs_of_pos ht']
    exact (div_le_iff₀ ht').mpr hx'
  have hg1 : T * F.Φ 1 s = F.Φ T ((y:ℝ)-x) := (f.at_ratio ht' _).symm
  have htotal := sum_upper f ht' hg he he' hE h0 hs hq hq' hq0 hd hv
    (le_trans (add_le_add hg1.le le_rfl) (add_le_add hg' le_rfl)) hr hc upper hw ha hb h.le
  have hw0 := hw.nonneg ht'
  have hd' : 1 ≤ 2*D := by linarith [f.C_ge]
  have hdu := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc' hE) (zero_le_one.trans hd')).trans hu
  have hu' : E*w ≤ U := (le_mul_of_one_le_left (mul_nonneg hE hw0) hd').trans hdu
  have hts : s*T = (y:ℝ)-x := div_mul_cancel₀ _ ht'.ne'
  have has : |s| * T ≤ 2*M := by
    rw [← show |s*T| = |s| * T by rw [abs_mul,abs_of_pos ht'], hts]
    linarith [abs_sub (y:ℝ) (x:ℝ)]
  obtain ⟨p,hp,hprice⟩ := htotal.exact (by linarith) (by rw [h]; linarith)
    hu' x y (by rw [h]; exact hts) (by rw [h]; linarith)
  refine ⟨p,hp,?_⟩
  rw [h,mul_assoc (1+ε),mul_comm (F.Φ 1 s),hg1] at hprice
  exact hprice.trans (add_le_add le_rfl hdu)

end TetrominoDeposition.Shells.Variables
