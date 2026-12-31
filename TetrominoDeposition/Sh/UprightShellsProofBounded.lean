/-
Le Chen. T:sh-order, I10g, P:sh-bar-count IV.2. Book, Chapter 20. Bounded-time estimates
at either endpoint. Adapted from Shells.Variables, modules Resolution, Bounded.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofMotion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

section Resolution

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

variable {δ η : ℝ}

namespace Measuring
variable (f : Measuring D j X T A R) (res : Resolution D R δ η)
  (big : D.L ≤ δ*radius j)
include f res big

lemma toll_small (hh : h ≤ δ*radius j) :
    toll T D.γ h ≤ δ^D.γ := by
  have ht := f.ht0
  apply Real.rpow_le_rpow (by positivity) _ D.phys.decay_pos.le
  exact (div_le_iff₀ ht).mpr
    ((max_le (D.unit.trans big) hh).trans (mul_le_mul_of_nonneg_left f.lo res.pos.le))

lemma B_small : D.S.B (δ*radius j) ≤ D.S.R * δ^D.γ * D.S.B (radius j) := by
  have hs := D.phys.contract (D.threshold.trans big)
    (mul_le_of_le_one_left f.r0.le res.one)
  rw [mul_div_cancel_right₀ _ f.r0.ne'] at hs
  have hg : D.γ ≤ D.S.a := by unfold Setup.γ decayPower; linarith [D.phys.a_pos]
  exact hs.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge res.pos res.one hg)
      D.phys.R_pos.le) f.br.le)

lemma error_small (hh : h ≤ δ*radius j) :
    A^3*D.S.B T*toll T D.γ h ≤ η*D.S.B (radius j) := by
  have ht := f.ht0
  have ha := f.R0
  have hb := f.br
  have ih := mul_le_mul f.err (f.toll_small res big hh)
    (show 0 ≤ toll T D.γ h by unfold toll; positivity)
    (mul_nonneg (pow_nonneg ha.le _) hb.le)
  have hr : account D R * δ^D.γ ≤ η := by
    have he : 0 ≤ account D R := pow_nonneg ha.le _
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he D.phys.R_ge)
      (Real.rpow_nonneg res.pos.le _)).trans res.bound
  linarith only [ih,mul_le_mul_of_nonneg_right hr hb.le]

lemma excursion_small :
    A^(D.k+1)*D.S.B T*D.S.B (δ*radius j) ≤ η*D.S.W (radius j) := by
  have hp := D.phys.pos _ (zero_lt_one.trans_le (D.unit.trans big))
  have h := mul_le_mul f.price (f.B_small res big) hp.le
    (mul_nonneg (pow_nonneg f.R0.le _) f.br.le)
  have hm := mul_le_mul_of_nonneg_right res.bound (sq_nonneg (D.S.B (radius j)))
  change _ ≤ η*(D.S.B (radius j))^2
  linarith only [h,hm]

end Measuring

end Resolution

section Bounded

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

variable {δ η K H U : ℝ}

namespace Measuring
variable (f : Measuring D j X T A R)
include f

lemma near_width (hk : K ≤ A) :
    K*D.S.W (radius j) ≤ A^D.k*D.S.W T := by
  have hi : A ≤ A^D.k :=
    (pow_one A).symm.le.trans (f.A_power ((by decide : 1 ≤ 8).trans D.k_large))
  exact mul_le_mul (hk.trans hi) (D.phys.W_mono f.r0 f.lo) f.W.le (zero_le_one.trans (f.A_one _))

lemma near_height (hu : U ≤ A) :
    U*D.S.B (radius j) ≤ A^D.k*D.S.B T := by
  have hi : A ≤ A^D.k :=
    (pow_one A).symm.le.trans (f.A_power ((by decide : 1 ≤ 8).trans D.k_large))
  exact mul_le_mul (hu.trans hi)
    (D.phys.mono (mem_Ioi.mpr f.r0) (mem_Ioi.mpr f.ht0) f.lo)
    f.br.le (zero_le_one.trans (f.A_one _))

variable (res : Resolution D R δ η) (big : D.L ≤ δ*radius j)
include res big

lemma control (hp : p.Valid X o) (t : Fits p T (A^D.N*T))
    (hs : StrongBox D T A o p) (pr : Limited D T A p) (window : ℝ) :
    Sh.Upright.Swaps.Controlled p o D.v window (account D R*D.S.W (radius j)) (account D R*D.S.B (radius j))
      (δ*radius j) (η*D.S.W (radius j)) := by
  refine ⟨fun a ha _ => hs.mono f.size _ ha,?_⟩
  intro a b ha hb hab _ _
  refine ⟨(f.slice_price hp t (f.narrow hs) pr ha hb hab).trans f.cost,?_⟩
  intro hh
  have hl := (mul_le_of_le_one_left f.r0.le res.one).trans f.lo
  exact (f.motion hp t (f.narrow hs) pr ha hb hab big hl hh).trans (f.excursion_small res big)

theorem bounded (hk : K ≤ A) (hu : U ≤ A) (hh : 2*(H*radius j) ≤ T) (o : ZeroOption) :
    Sh.Upright.Swaps.BoundedPaths X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j))
      H K U (account D R) δ η := by
  intro p hp ha hb hnear
  have ht := f.ht0
  have hfit := near_fits ha hb hh (show H*radius j ≤ A^D.N*T from
    (by linarith : H*radius j ≤ T).trans (le_mul_of_one_le_left ht.le (f.A_one _)))
  have hv := (endpoint_anchor hp hnear).mono (f.near_width hk)
  have hl := f.price_floor hp hfit hv
  have hu' := toll_one f.ht1 D.phys.decay_pos hfit.2.2
  have he : 0 ≤ A^3*D.S.B T := mul_nonneg (pow_nonneg f.hA0.le _) f.hB.le
  refine ⟨(neg_le_neg ((mul_le_of_le_one_right he hu').trans f.err)).trans hl,
    fun hd => (neg_le_neg (f.error_small res big hd)).trans hl,?_⟩
  intro hprice
  have pr := hprice.trans (f.near_height hu)
  exact f.control res big hp hfit (f.bound hp hfit hv pr) pr _

end Measuring

lemma measure_at (act : Active D j X) (large : D.L ≤ radius j)
    (ha : minimumSize D ≤ A) (lo : radius j ≤ T)
    (hi : T ≤ A*radius j) (hR : A ≤ R) : Measuring D j X T A R := by
  have ha' := D.caps ha
  have ha1 : 1 ≤ A := by linarith [D.simple]
  have ht := large.trans lo
  have H := D.threshold.trans ht
  have hr := radius_pos j
  have hA := ha'.1.trans ha'.2
  refine ⟨⟨act,ht,ha,H,ha1,hi.trans (mul_le_mul_of_nonneg_right hA hr.le),
    lo.trans (le_mul_of_one_le_left (hr.trans_le lo).le (one_le_pow₀ ha1))⟩,large,lo,?_,hR⟩
  exact hi.trans (mul_le_mul_of_nonneg_right hR hr.le)

theorem bounded_at (act : Active D j X) (large : D.L ≤ radius j)
    (res : Resolution D R δ η) (big : D.L ≤ δ*radius j)
    (hr : minimumSize D ≤ R) (hH : 1 ≤ H) (hh : 2*H ≤ R) (hk : K ≤ R) (hu : U ≤ R)
    (o : ZeroOption) :
    Sh.Upright.Swaps.BoundedPaths X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j))
      H K U (account D R) δ η := by
  have hi : radius j ≤ R*radius j :=
    le_mul_of_one_le_left (radius_pos _).le (by linarith)
  have f := measure_at act large hr hi le_rfl le_rfl
  apply f.bounded res big hk hu _ o
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (radius_pos _).le

end Bounded

end TetrominoDeposition.Shells.Variables.BarSwap
