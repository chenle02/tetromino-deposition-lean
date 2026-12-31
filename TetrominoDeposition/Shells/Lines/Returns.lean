/-
Le Chen. A return of large gain at the middle of a panel. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.GainMass
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ)
open Variables (Scales)
open Diameter (Region Gain panel)
open Common (panel_product)

variable {S : Scales} {X : AxisZ} {u s v d : ℝ} {k : ℕ} {i : ℤ}

/-- A path from i to i across [u,u+h], within w of i, of cost at most -g. -/
def Return (v u h w g : ℝ) (i : ℤ) (X : AxisZ) : Prop :=
  ∃ p : History, panel u h X p ∧ p.start = i ∧ p.finish = i ∧
    p.Confined none (siteWindow i w) ∧ p.cost v ≤ -g

/-- Returns in successive pieces add up. -/
theorem return_join (h : Cutting X) (hw : 0 < S.W s) (hk : 1 ≤ k)
    (hg : ∀ j < k, Gain S v (u+(j:ℕ)*s) s i 1 1 d X) :
    Return v u (k*s) (d*S.W s) (k*S.B s) i X := by
  have hi : i ∈ siteWindow (i:ℝ) (1*S.W s) := by
    change |(i:ℝ)-i| ≤ _
    simpa using hw.le
  induction k, hk using Nat.le_induction with
  | base => simpa [Return] using hg 0 (by decide) i hi i hi
  | succ k _ ih =>
    obtain ⟨p,hp,hs,hf,hp',hv⟩ := ih fun j hj => hg j (Nat.lt_succ_of_lt hj)
    obtain ⟨q,hq,hs',hf',hq',hv'⟩ := hg k (Nat.lt_succ_self _) i hi i hi
    have he := hf.trans hs'.symm
    obtain ⟨hr,hr'⟩ := Diameter.splice_two h hp hq he
    refine ⟨p.join q,?_,hs,hr'.trans hf',Interior.cyl_join h hp hq he hp' hq',?_⟩
    · unfold panel
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact hr
    · rw [Interior.Pack.join_cost (hp.2.2.trans hq.2.1.symm),Nat.cast_succ]
      linarith only [hv,hv']

/-- 4H² pieces suffice for a gain of H b(s) in a quarter of the panel. -/
theorem piece_gain {f : ℝ → ℝ} (hS : S.Physical f) {H s : ℝ} (hH : 0 ≤ H) (hk : 1 ≤ k)
    (hk' : 4*H^2 ≤ k) (hs : S.t₀ ≤ s/(4*k)) : H*S.B s ≤ k*S.B (s/(4*k)) := by
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  have ht : 0 < s/(4*k) := zero_lt_one.trans_le (hS.t₀_ge.trans hs)
  have hs₀ : 0 < s := by
    have := mul_pos ht (by positivity : (0:ℝ) < 4*k)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have hle : s/(4*k) ≤ s := by
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact div_le_self hs₀.le (by linarith only [hk₁])
  have hb := hS.pos _ ht
  have h := (hS.ratios _ _ hs hle).2.2
  rw [show s/(s/(4*k)) = (2:ℝ)^2*k by field_simp; norm_num,
    Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num),div_le_iff₀ hb] at h
  have hq : 2*H ≤ Real.sqrt k := Real.le_sqrt_of_sq_le (by nlinarith only [hk'])
  have hr : Real.sqrt k*Real.sqrt k = k := Real.mul_self_sqrt hk₀.le
  have hq' : 2*H*Real.sqrt k ≤ k := by
    nlinarith only [mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg (k:ℝ)),hr]
  have h₁ := mul_le_mul_of_nonneg_left h hH
  have h₂ := mul_le_mul_of_nonneg_right hq' hb.le
  linarith only [h₁,h₂]

/-- One radius and one rate serve every level H, with the time threshold after H. -/
theorem level_return {μ : Measure AxisZ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hc : ∀ X, RegularAxis X → Cutting X) (hl : Diameter.ClockLaw μ)
    (hS : S.Physical f) (hG : Diameter.ConfinedGain μ S v) :
    ∃ A R : ℝ, 0 < A ∧ 0 < R ∧ ∀ H : ℝ, 1 ≤ H → ∀ᶠ s : ℝ in atTop, ∀ (u : ℝ) (i : ℤ),
      ∃ F : Set AxisZ, MeasurableSet F ∧
        (Region.mk u (u+s/4) (siteWindow i (R*S.W s))).Local (fun X => X ∈ F) ∧
        Real.exp (-A*H^2) ≤ μ.real F ∧
        ∀ X, RegularAxis X → X ∈ F → Return v u (s/4) (R*S.W s) (H*S.B s) i X := by
  obtain ⟨R,p,t₁,hR,hp,ht,hg⟩ := hG 1 1 zero_lt_one zero_lt_one
  have hR₀ := zero_lt_one.trans hR
  let A := |Real.log p|+1
  have hA : 0 < A := by unfold A; positivity
  have ha : Real.exp (-A) ≤ p := by
    rw [← Real.le_log_iff_exp_le hp]
    unfold A
    linarith only [neg_le_abs (Real.log p)]
  refine ⟨5*A,R,by positivity,hR₀,fun H hH => ?_⟩
  let k := ⌈4*H^2⌉₊
  have hk' : 4*H^2 ≤ k := Nat.le_ceil _
  have hk : 1 ≤ k := by
    have : (1:ℝ) ≤ k := by nlinarith only [hk',hH]
    exact_mod_cast this
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  have hk₂ : (k:ℝ) ≤ 5*H^2 := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*H^2)).le
    nlinarith only [this,hH]
  filter_upwards [eventually_ge_atTop (t₁*(4*k))] with s hs u i
  let t := s/(4*k)
  have hs' : t₁ ≤ t := (le_div_iff₀ (by positivity)).2 hs
  have ht₀ : 0 < t := zero_lt_one.trans_le (hS.t₀_ge.trans (ht.trans hs'))
  have hkt : (k:ℝ)*t = s/4 := by unfold t; field_simp
  have hts : t ≤ s := by
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith only [hkt,hk₁,ht₀]
  have hBt := hS.pos _ ht₀
  have hW : S.W t ≤ S.W s :=
    pow_le_pow_left₀ hBt.le (hS.mono ht₀ (ht₀.trans_le hts) hts) 2
  have hWt : 0 < S.W t := pow_pos hBt 2
  choose F hF using fun j : Fin k => hg t hs' (u+(j:ℕ)*t) i
  refine ⟨⋂ j, F j,MeasurableSet.iInter fun j => (hF j).1.1,?_,?_,?_⟩
  · intro X Y hx hy he
    simp only [mem_iInter]
    refine propext (forall_congr' fun j => Iff.of_eq ((hF j).2.1 X Y hx hy ?_))
    intro r hr z hz
    refine he r ⟨?_,?_⟩ z (le_trans hz (mul_le_mul_of_nonneg_left hW hR₀.le))
    · exact (le_add_of_nonneg_right (by positivity)).trans hr.1
    · have hj : ((j:ℕ):ℝ)+1 ≤ k := by exact_mod_cast j.2
      have := mul_le_mul_of_nonneg_right hj ht₀.le
      have h₂ := hr.2
      change r ≤ u+s/4
      change r ≤ u+(j:ℕ)*t+t at h₂
      linarith only [this,h₂,hkt]
  · have hh : p^k ≤ μ.real (⋂ j, F j) := by
      refine panel_product (u := u) hl ht₀ hp (fun j => (hF j).1.1) ?_
        (fun j => (hF j).2.2.2)
      intro j X Y hx hy hl
      exact (hF j).2.1 X Y hx hy (fun t ht z _ => hl t ht z trivial)
    refine le_trans ?_ ((pow_le_pow_left₀ (Real.exp_pos _).le ha k).trans hh)
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.2
    nlinarith only [mul_le_mul_of_nonneg_right hk₂ hA.le]
  · intro X hx hX
    obtain ⟨q,hq,h₁,h₂,h₃,h₄⟩ := return_join (hc X hx) hWt hk fun j hj =>
      ((hF ⟨j,hj⟩).1.2 X hx).mp (mem_iInter.mp hX _)
    refine ⟨q,hkt ▸ hq,h₁,h₂,fun c hc => (h₃ c hc).trans
      (mul_le_mul_of_nonneg_left hW hR₀.le),h₄.trans (neg_le_neg ?_)⟩
    exact piece_gain hS (zero_le_one.trans hH) hk hk' (ht.trans hs')

end TetrominoDeposition.Shells.Lines
