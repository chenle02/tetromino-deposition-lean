/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightTiltedProofCompact.lean for
square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.PathSum
public import TetrominoDeposition.Shells.Tilted.Compact

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

open Diameter

universe u

/-- Cut a path into m panels. The displacements add up. -/
lemma cut_path {X : AxisZ} (h : Cutting X) {a t : ℝ} {m : ℕ} {q : History} (ht : 0 < t)
    (hm : 0 < m) (hq : Diameter.panel a (m*t) X q) (w : ℝ) :
    let p := splicePanel q a t
    (∀ j < m, Diameter.panel (a+j*t) t X (p j)) ∧
      (∀ j, j+1 < m → (p j).finish = (p (j+1)).start) ∧
      (p 0).start = q.start ∧ (∑ j ∈ Finset.range m, III2.cost w (p j)) = III2.cost w q ∧
      |(q.displacement:ℝ)| ≤ ∑ j ∈ Finset.range m, |((p j).displacement:ℝ)| := by
  intro p
  obtain ⟨h₁,h₂,_⟩ := Interior.twin_panel_sum h ht hq w
  have h₃ := pay_sum h hq.1 (spliceFace_mono a ht.le)
    (fun _ => .inl rfl) (hq.2.1.trans (spliceFace_zero a t).symm) hq.2.2 w
  have h₀ := Interior.twin_panel_zero h hq
  refine ⟨h₁,h₂,h₀,h₃,?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hw : q.Within (before a) (before (a+(n.succ:ℕ)*t)) := by
    rw [← hq.2.1,← hq.2.2]
    exact ⟨le_rfl,hq.1.2.2.1,le_rfl⟩
  have he : (p n).finish = q.finish := by
    rw [splicePanel_end h hq.1 ht.le hw (Nat.lt_succ_self n),History.finish,hq.2.2]
  have hs := sum_displacement (p := p) (m := n) h₂
  rw [he,h₀] at hs
  rw [History.displacement,Int.cast_sub,← hs]
  exact Finset.abs_sum_le_sum_abs _ _

variable {S : Scales} {v : ℝ → ℝ}

/-- E:tt-compact. The constants do not depend on the window, the interval of
starts, the duration M in units of r, or y. -/
lemma compact (hS : S.Physical v) {τ C₁ t₁ : ℝ} (hτ : 0 < τ) (hC₀ : 0 < C₁) (ht₁ : S.t₀ ≤ t₁)
    {D P₀ : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P₀) :
    ∃ C r₀ : ℝ, 0 < C ∧ S.t₀ ≤ r₀ ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {f : Ω → AxisZ}, Measurable f → ClockLaw (P.map f) →
      (∀ᵐ ω ∂P, Cutting (f ω)) → BinsWith τ C₁ t₁ P f S (v 0) →
      ∀ M r a z y : ℝ, 1 ≤ M → r₀ ≤ r → 0 ≤ y →
      P.real {ω | ¬ ∀ q : History, Diameter.panel a (M*r) (f ω) q → |(q.start:ℝ)-z| ≤ D*M*S.W r →
        ∀ p : ℝ, |p| ≤ P₀ →
          p*q.displacement/S.W r - III2.cost (v 0) q/S.B r ≤
            C*(M+y) - |(q.displacement:ℝ)|/S.W r} ≤ C*Real.exp (-y) := by
  obtain ⟨K,hK,hs⟩ := path_sum.{u} (t₁ := t₁) hτ hC₀
  obtain ⟨J,hJ,hscale⟩ := short_scale hS (A := 4*(P₀+1)) (by linarith)
  have ht₀ : 0 < t₁ := hS.t₀_pos.trans_le ht₁
  let C := max (K*(J+1)) (max τ⁻¹ (2*(D*(J+1))+2))
  have hC₁ : K*(J+1) ≤ C := le_max_left _ _
  have hC₂ : τ⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₃ : 2*(D*(J+1))+2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,(J+1)*t₁,by positivity,ht₁.trans (le_mul_of_one_le_left ht₀.le (by linarith)),?_⟩
  intro Ω _ P _ f hf hc hcut hb M r a z y hM hr hy
  have hr₀ : 0 < r := (by positivity : 0 < (J+1)*t₁).trans_le hr
  let m := ⌈J*M⌉₊
  have hJM : 1 ≤ J*M := one_le_mul_of_one_le_of_one_le hJ hM
  have hm₁ : J*M ≤ m := Nat.le_ceil _
  have hm₂ : (m:ℝ) ≤ (J+1)*M := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ J*M)).le
    change (m:ℝ) ≤ _ at this
    linarith
  have hm₀ : (0:ℝ) < m := by linarith
  have hMm : M ≤ m := (le_mul_of_one_le_left (by linarith) hJ).trans hm₁
  let l := M*r/m
  have hml : (m:ℝ)*l = M*r := mul_div_cancel₀ _ hm₀.ne'
  have hl₁ : r ≤ (J+1)*l := by
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < M)
    calc M*r = m*l := hml.symm
      _ ≤ (J+1)*M*l := mul_le_mul_of_nonneg_right hm₂ (by positivity)
      _ = M*((J+1)*l) := by ring
  have hl : t₁ ≤ l := le_of_mul_le_mul_left (hr.trans hl₁) (by linarith)
  have hl₀ : 0 < l := ht₀.trans_le hl
  have hl₂ : J*l ≤ r := by
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < M)
    calc M*(J*l) = J*M*l := by ring
      _ ≤ m*l := mul_le_mul_of_nonneg_right hm₁ hl₀.le
      _ = M*r := hml
  have hlr : l ≤ r := (le_mul_of_one_le_left hl₀.le hJ).trans hl₂
  have hW : 0 < S.W l := hS.W_pos hl₀
  have hWr : S.W r ≤ (J+1)*S.W l := (hS.upperWidth (ht₁.trans hl) hlr).trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hl₀).mpr hl₁) hW.le)
  let A := D*M*S.W r
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hD (by linarith)) (hS.W_pos hr₀).le
  have hcard : ((nearBins z A (S.W l)).card:ℝ) ≤ C*M := by
    refine (near_card hW hA).trans ?_
    have h₁ : A/S.W l ≤ D*(J+1)*M := by
      rw [div_le_iff₀ hW]
      calc A ≤ D*M*((J+1)*S.W l) :=
            mul_le_mul_of_nonneg_left hWr (mul_nonneg hD (by linarith))
        _ = _ := by ring
    calc 2*(A/S.W l)+2 ≤ (2*(D*(J+1))+2)*M := by linarith
      _ ≤ C*M := mul_le_mul_of_nonneg_right hC₃ (by linarith)
  have hprob : ((nearBins z A (S.W l)).card:ℝ)*Real.exp (-(m+y)) ≤ C*Real.exp (-y) := by
    have hMe : M*Real.exp (-(m:ℝ)) ≤ 1 := by
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (m:ℝ)]
    calc _ ≤ C*M*Real.exp (-(m+y)) := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ = C*Real.exp (-y)*(M*Real.exp (-(m:ℝ))) := by rw [neg_add,Real.exp_add]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hMe
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((hs hf hc hS ht₁ hb l hl a m (nearBins z A (S.W l)) y).trans hprob)
  filter_upwards [hcut] with ω hω hbad hgood
  refine hbad fun q hq hstart p hp => ?_
  rw [← hml] at hq
  obtain ⟨h₁,h₂,h₀,h₃,h₄⟩ := cut_path hω hl₀ (Nat.cast_pos.mp hm₀) hq (v 0)
  have h := hgood _ h₁ h₂ (by rw [h₀]; exact near_mem hW hstart)
  rw [← Finset.sum_div,← Finset.sum_div,h₃] at h
  have h' : |(q.displacement:ℝ)|/(4*S.B l^2) - (K*m+y/τ) ≤ III2.cost (v 0) q/S.B l :=
    (sub_le_sub_right (div_le_div_of_nonneg_right h₄ (by positivity)) _).trans h
  refine (change_units (hS.pos l hl₀) hP (hscale l r (ht₁.trans hl) hl₂) (by positivity) hp h').trans
    (sub_le_sub_right ?_ _)
  have e₁ : K*m ≤ C*M := by
    calc K*m ≤ K*((J+1)*M) := mul_le_mul_of_nonneg_left hm₂ hK.le
      _ = K*(J+1)*M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ (by linarith)
  have e₂ : y/τ ≤ C*y := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hC₂ hy
  linarith

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
