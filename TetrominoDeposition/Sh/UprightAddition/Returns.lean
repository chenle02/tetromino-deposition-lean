/-
Le Chen. T:sh-order, I11c. Concatenate confined returns on independent time panels. Book,
Chapter 20. Adapts Shells.Common.GainJoin and GainMass.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Supply
public import TetrominoDeposition.Sh.UprightAddition.Cuts
public import TetrominoDeposition.Shells.Common.GainMass

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Common (panel_product)
open Diameter (panel)
variable {A : Payment} {S : Scales} {X : AxisZ} {u s v d y W : ℝ} {k : ℕ} {i : ℤ}

private lemma turns (h : Cutting X) (hk : 1 ≤ k)
    (hg : ∀ j < k, Return A S v (u+(j:ℕ)*s) s i d X) :
    ∃ p, panel u (k*s) X p ∧ p.start = i ∧ p.finish = i ∧
      p.Confined none (siteWindow i (d*S.W s)) ∧ k*S.B s ≤ score A v p := by
  induction k, hk using Nat.le_induction with
  | base =>
    simpa [Return] using hg 0 (by decide)
  | succ k _ ih =>
    obtain ⟨p,hp,hs,hf,hp',hv⟩ := ih fun j hj => hg j (Nat.lt_succ_of_lt hj)
    obtain ⟨q,hq,hs',hf',hq',hv'⟩ := hg k (Nat.lt_succ_self _)
    have he := hf.trans hs'.symm
    obtain ⟨hr,hr'⟩ := Diameter.splice_two h hp hq he
    refine ⟨p.join q,?_,hs,hr'.trans hf',Interior.cyl_join h hp hq he hp' hq',?_⟩
    · unfold panel
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact hr
    · rw [score_join A v (hp.2.2.trans hq.2.1.symm),Nat.cast_succ]
      linarith only [hv,hv']

lemma gain_join (h : Cutting X) (hw : 1 ≤ S.W s) (hk : 1 ≤ k)
    (hd : d+1 ≤ W)
    (hg : ∀ j < k, Return A S v (u+(j:ℕ)*s) s ⌊y⌋ d X) :
    ∃ p, High A v u (u+k*s) (W*S.W s) (k*S.B s) y X p := by
  obtain ⟨p,hp,_,_,hc,hv⟩ := turns h hk hg
  refine ⟨p,hp.1,hp.2.1.ge,hp.2.2.trans_le (Diameter.splice_before_lt_after _).le,?_,?_⟩
  · intro c hl
    have hi := abs_le.mp (show |(p.site c:ℝ) - ⌊y⌋| ≤ d*S.W s from hc c hl)
    change |(p.site c:ℝ) - y| ≤ _
    apply abs_le.mpr
    have hW := mul_le_mul_of_nonneg_right hd (zero_le_one.trans hw)
    constructor <;> linarith only [hi.1,hi.2,hW,hw,Int.floor_le y,Int.lt_floor_add_one y]
  · exact hv

variable {Ω : Type*} [MeasurableSpace Ω] (D : Supply Ω)

lemma band_gain :
    ∃ A : ℝ, 0 < A ∧ ∀ d : ℝ, 2 ≤ d →
    ∀ᶠ k : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∀ u y : ℝ, ∀ E,
      Reads (Reaches D.pay (D.v 0) u (k*s) (d*k*D.S.W s) (k*D.S.B s) y) E →
        Real.exp (-A*k) ≤ D.μ.real E := by
  obtain ⟨R,p,t₁,hp,ht,hg⟩ := D.gain
  let A := |Real.log p| + 1
  have ha : Real.exp (-A) ≤ p := by
    rw [← Real.le_log_iff_exp_le hp]
    unfold A
    linarith only [neg_le_abs (Real.log p)]
  refine ⟨A,by unfold A; positivity,?_⟩
  intro d hd
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (R+1))] with k hk hk'
  filter_upwards [eventually_ge_atTop t₁,
    Interior.sep_width D.physical (show (0:ℝ) < 1 by norm_num)] with s hs hw u y E he
  rw [one_mul] at hw
  have hs₀ := zero_lt_one.trans_le (D.physical.t₀_ge.trans (ht.trans hs))
  choose F hF using fun j : Fin k => hg s hs (u+(j:ℕ)*s) ⌊y⌋
  have hm (j) := (hF j).1.1
  have hh : p^k ≤ D.μ.real (⋂ j, F j) := by
    exact panel_product (u := u) D.clocks hs₀ hp hm (fun j => (hF j).2.1)
      (fun j => (hF j).2.2)
  rw [mul_comm (-A),Real.exp_natCast_mul]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le ha k).trans (hh.trans
    (D.compare (MeasurableSet.iInter hm) he.1 ?_))
  intro X hx hX
  apply (he.2 _ hx).mpr
  refine gain_join (D.cut X hx) hw hk
    (hk'.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_two.trans hd))) ?_
  intro j hj
  exact ((hF ⟨j,hj⟩).1.2 X hx).mp (mem_iInter.mp hX _)

end TetrominoDeposition.Sh.A3
