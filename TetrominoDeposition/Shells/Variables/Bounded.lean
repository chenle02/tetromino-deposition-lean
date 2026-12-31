/-
Le Chen. Conclusion 1 on bounded intervals once the scale and resolution are chosen. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Resolution

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}

variable {δ η K H U : ℝ}

lemma endpoint_anchor (hp : p.Valid X o)
    (h : nearSite M p.start ∨ nearSite M p.finish) : Anchor p o M := by
  rcases h with h|h
  · exact ⟨p.first,on_first hp,by rwa [at_first hp]⟩
  · exact ⟨p.last,on_last hp,h⟩

lemma Anchor.mono (h : Anchor p o M) (he : M ≤ R) : Anchor p o R := by
  obtain ⟨a,ha,hx⟩ := h
  exact ⟨a,ha,le_trans hx he⟩

lemma near_fits (ha : nearTime H p.first) (hb : nearTime H p.last)
    (hd : 2*H ≤ T) (hr : H ≤ R) : Fits p T R := by
  have h := (abs_le.mp ha).1
  have h' := (abs_le.mp hb).2
  exact ⟨(neg_le_neg hr).trans h,h'.trans hr,by unfold History.duration; linarith⟩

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
    Controlled p o D.v window (account D R*D.S.W (radius j)) (account D R*D.S.B (radius j))
      (δ*radius j) (η*D.S.W (radius j)) := by
  refine ⟨fun a ha _ => hs.mono f.size _ ha,?_⟩
  intro a b ha hb hab _ _
  refine ⟨(f.slice_price hp t (f.narrow hs) pr ha hb hab).trans f.cost,?_⟩
  intro hh
  have hl := (mul_le_of_le_one_left f.r0.le res.one).trans f.lo
  exact (f.motion hp t (f.narrow hs) pr ha hb hab big hl hh).trans (f.excursion_small res big)

theorem bounded (hk : K ≤ A) (hu : U ≤ A) (hh : 2*(H*radius j) ≤ T) (o : ZeroOption) :
    BoundedPaths X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j))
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

lemma Setup.caps (D : Setup) (ha : minimumSize D ≤ A) :
    A ≤ A^D.k ∧ A^D.k ≤ A^D.N := by
  have h : 1 ≤ A := by linarith [D.simple]
  exact ⟨(pow_one A).symm.le.trans (pow_le_pow_right₀ h
    ((by decide : 1 ≤ 8).trans D.k_large)),
    pow_le_pow_right₀ h (le_trans (Nat.le_add_right _ _) D.gap)⟩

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
    BoundedPaths X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j))
      H K U (account D R) δ η := by
  have hi : radius j ≤ R*radius j :=
    le_mul_of_one_le_left (radius_pos _).le (by linarith)
  have f := measure_at act large hr hi le_rfl le_rfl
  apply f.bounded res big hk hu _ o
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (radius_pos _).le

end TetrominoDeposition.Shells.Variables
