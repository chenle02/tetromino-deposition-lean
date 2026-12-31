/- Le Chen. I12b sharp. Uniform bounds at a real reference size and arbitrary polynomial horizon. -/
module

public import TetrominoDeposition.Sh.UprightCutCount.Carry
public import TetrominoDeposition.Sh.UprightEarly.Starts
public import TetrominoDeposition.Sh.UprightEarly.Window

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts.B2

open Shells Shells.Count
open Exchange Exchange.Moments
open Graphical (Clocks Counts Time)
open Cell (AxisZ)
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

open Variables (indices radius)
open scoped ENNReal

def origins (d : Data) (A : ℝ) :=
  pairBox (d.n^(1/2:ℝ)) (d.H:ℝ) ((A+1)*(d.H:ℝ))

structure Room (S : Scales) (C₀ D e A c J : ℝ) (d : Data) : Prop where
  one : 1 ≤ d.n
  start : S.t₀ ≤ d.n^(e/2)
  slack : ∀ j ∈ indices (e/2) e d.n, d.slack D ≤ S.B (radius j) ∧ 1 ≤ S.B (radius j)
  room : 30*d.n^e ≤ d.n^(1/2:ℝ)
  span : (A+2)*(d.H:ℝ) ≤ d.n^(2*C₀+1)
  card : ((origins d A).card:ℝ) ≤ d.n^(2*C₀+1)
  tail : Real.exp (-c*(d.H:ℝ)) ≤ d.n^(-J)
  starts : Starts d

lemma room_at {S : Scales} {g : ℝ → ℝ} (hs : S.Physical g) {C₀ c₀ D e A c J : ℝ}
    (hC : 2 ≤ C₀) (hD : 1 ≤ D) (he : 0 < e) (he' : e ≤ 1/8) (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ n : ℝ in atTop, ∀ d : Data, d.n = n → d.Allowed S C₀ c₀ → Room S C₀ D e A c J d := by
  obtain ⟨n₀,_,hstart⟩ := starts (c₀ := c₀) hs hC
  filter_upwards [eventually_ge_atTop (4*A+6),eventually_ge_atTop n₀,
    (tendsto_rpow_atTop (half_pos he)).eventually_ge_atTop S.t₀,
    Motion.allowance hs hC hD (half_pos he),
    (tendsto_rpow_atTop (show 0 < 1/2-e by linarith)).eventually_ge_atTop 30,
    (isLittleO_exp_neg_mul_rpow_atTop hc (-J)).bound one_pos]
    with n hn h₀ ht hb hroom htail d hd ha
  subst n
  have hn0 := zero_lt_one.trans_le ha.1
  have hT := ha.1.trans ha.2.1
  have hT' := ha.2.2.1
  have h1 : d.n^(2*C₀+1) = d.n*(d.n^C₀*d.n^C₀) := by
    rw [Real.rpow_add hn0,Real.rpow_one,← Real.rpow_add hn0,two_mul,mul_comm]
  have h2 : (4*A+6)*(d.H*d.H:ℝ) ≤ d.n^(2*C₀+1) := by
    rw [h1]
    gcongr
  refine ⟨ha.1,ht,fun j hj => (hb d.H d.H.2 hT' _ (index_radius ha.1 he.le hj).1).symm,
    ?_,?_,?_,?_,hstart d h₀ ha⟩
  · have h3 : d.n^(1/2:ℝ) = d.n^(1/2-e)*d.n^e := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    rw [h3]
    exact mul_le_mul_of_nonneg_right hroom (by positivity)
  · calc _ ≤ (4*A+6)*((d.H:ℝ)*d.H) :=
             mul_le_mul (by linarith) (le_mul_of_one_le_right d.H.2 hT) d.H.2 (by positivity)
         _ ≤ _ := h2
  · refine (pairBox_card (by positivity) d.H.2 (by positivity)).trans (le_trans ?_ h2)
    calc _ ≤ ((d.H:ℝ)+d.H)*(2*((A+1)*d.H)+d.H) :=
              mul_le_mul (add_le_add le_rfl hT) (add_le_add le_rfl hT) (by positivity) (by positivity)
         _ = _ := by ring
  · rw [one_mul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (by positivity)] at htail
    exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha.2.1 (by linarith))) htail

lemma place {S : Scales} {C₀ D e A c J : ℝ} {d : Data} (hs : Room S C₀ D e A c J d)
    (he : 0 ≤ e) (hA : 0 < A) {q : ℤ × ℤ} (hq : q ∈ origins d A) :
    Placed S (indices (e/2) e d.n) (d.n^(2*C₀+1)) d.H (d.slack D) (d.slack D)
      q.1 q.2 (lists d.list) := by
  obtain ⟨⟨h1,h2⟩,h3⟩ := mem_pairBox.mp hq
  have hn0 := zero_lt_one.trans_le hs.one
  have hsite (z : ℤ) (hz : d.starts z) : |((z-q.2:ℤ):ℝ)| ≤ d.n^(2*C₀+1) := by
    push_cast
    exact (abs_sub _ _).trans ((add_le_add (hs.starts _ hz) h3).trans (by linarith [hs.span]))
  refine ⟨?_,h2,?_,?_,fun j hj => ?_,fun j hj => ⟨(hs.slack j hj).1,by linarith [(hs.slack j hj).2]⟩,
    fun j hj => ?_⟩
  · have : (0:ℝ) ≤ q.1 := le_trans (by positivity) h1
    exact_mod_cast this
  · exact (le_mul_of_one_le_left d.H.2 (by linarith)).trans hs.span
  · rintro (_ | _) k
    · exact hsite _ (.inr ⟨k,rfl⟩)
    · exact hsite _ (.inl rfl)
  · exact (mul_le_mul_of_nonneg_left (index_radius hs.one he hj).2 (by norm_num)).trans
      (hs.room.trans h1)
  · obtain ⟨h4,h5⟩ := hs.slack j hj
    change _ ≤ S.B (radius j)^2 ∧ 1 ≤ S.B (radius j)^2
    constructor <;> nlinarith

lemma union_real {Ω : Type*} [MeasurableSpace Ω] {R : Measure Ω} {μ : Measure AxisZ}
    {X : Ω → AxisZ} (hX : MeasurePreserving X R μ) (O : Finset (ℤ × ℤ)) (F : ℤ × ℤ → Set AxisZ)
    {m A J : ℝ} {n : ℝ} (hn : (0:ℝ) < n) (hO : (O.card:ℝ) ≤ (n:ℝ)^m)
    (hF : ∀ q ∈ O, μ (F q) ≤ ENNReal.ofReal (A*(n:ℝ)^(-(J+m)))) :
    R (⋃ q ∈ O, X ⁻¹' F q) ≤ ENNReal.ofReal (A*(n:ℝ)^(-J)) := by
  calc _ ≤ ∑ q ∈ O, R (X ⁻¹' F q) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ O, ENNReal.ofReal (A*(n:ℝ)^(-(J+m))) := Finset.sum_le_sum fun q hq =>
        (hX.measure_preimage_le _).trans (hF q hq)
    _ = (O.card:ℝ≥0∞)*ENNReal.ofReal (A*(n:ℝ)^(-(J+m))) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((n:ℝ)^m)*ENNReal.ofReal (A*(n:ℝ)^(-(J+m))) := by
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hO
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_left_comm,← Real.rpow_add hn]
        congr 2; ring

end TetrominoDeposition.Sh.Upright.Cuts.B2
