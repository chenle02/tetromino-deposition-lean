/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightTiltedProofCompactBlocks.lean
for square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Compact
public import TetrominoDeposition.Shells.Tilted.CompactBlocks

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

variable {S : Scales} {v : ℝ → ℝ}

/-- E:tt-compact with the sum of |d_i| over the n original intervals. -/
lemma compact_blocks (hS : S.Physical v) {τ C₁ t₁ : ℝ} (hτ : 0 < τ) (hC₀ : 0 < C₁)
    (ht₁ : S.t₀ ≤ t₁) {D P₀ : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P₀) :
    ∃ C r₀ : ℝ, 0 < C ∧ S.t₀ ≤ r₀ ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {f : Ω → AxisZ}, Measurable f → ClockLaw (P.map f) →
      (∀ᵐ ω ∂P, Cutting (f ω)) → BinsWith τ C₁ t₁ P f S (v 0) →
      ∀ (n : ℕ) (r a z y : ℝ), 0 < n → r₀ ≤ r → 0 ≤ y →
      P.real {ω | ¬ ∀ q : History, Diameter.panel a (n*r) (f ω) q → |(q.start:ℝ)-z| ≤ D*n*S.W r →
        ∀ p : ℝ, |p| ≤ P₀ →
          p*q.displacement/S.W r - III2.cost (v 0) q/S.B r ≤ C*(n+y) -
            (∑ i ∈ Finset.range n, |((splicePanel q a r i).displacement:ℝ)|)/S.W r} ≤
        C*Real.exp (-y) := by
  obtain ⟨K,hK,hs⟩ := path_sum.{u} (t₁ := t₁) hτ hC₀
  obtain ⟨J,hJ,hscale⟩ := short_scale hS (A := 4*(P₀+1)) (by linarith)
  have ht₀ : 0 < t₁ := hS.t₀_pos.trans_le ht₁
  let k := ⌈J⌉₊
  have hJk : J ≤ k := Nat.le_ceil _
  have hk₁ : (1:ℝ) ≤ k := hJ.trans hJk
  have hk₀ : (0:ℝ) < k := by linarith
  let C := max (K*k) (max τ⁻¹ (2*(D*k)+2))
  have hC₁ : K*k ≤ C := le_max_left _ _
  have hC₂ : τ⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₃ : 2*(D*k)+2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,k*t₁,by positivity,ht₁.trans (le_mul_of_one_le_left ht₀.le hk₁),?_⟩
  intro Ω _ P _ f hf hc hcut hb n r a z y hn hr hy
  have hr₀ : 0 < r := (by positivity : 0 < k*t₁).trans_le hr
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  let l := r/k
  have hkl : (k:ℝ)*l = r := mul_div_cancel₀ _ hk₀.ne'
  have hl : t₁ ≤ l := (le_div_iff₀ hk₀).mpr (by linarith)
  have hl₀ : 0 < l := ht₀.trans_le hl
  have hl₂ : J*l ≤ r := (mul_le_mul_of_nonneg_right hJk hl₀.le).trans_eq hkl
  have hlr : l ≤ r := (le_mul_of_one_le_left hl₀.le hJ).trans hl₂
  have hW : 0 < S.W l := hS.W_pos hl₀
  have hWr : S.W r ≤ k*S.W l := (hS.upperWidth (ht₁.trans hl) hlr).trans_eq
    (by rw [(div_eq_iff hl₀.ne').mpr hkl.symm])
  let m := n*k
  have hm : (m:ℝ) = n*k := Nat.cast_mul n k
  have hml : (m:ℝ)*l = n*r := by rw [hm,mul_assoc,hkl]
  have hm₀ : 0 < m := Nat.mul_pos hn (Nat.cast_pos.mp hk₀)
  let A := D*n*S.W r
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hD (by linarith)) (hS.W_pos hr₀).le
  have hcard : ((nearBins z A (S.W l)).card:ℝ) ≤ C*n := by
    refine (near_card hW hA).trans ?_
    have h₁ : A/S.W l ≤ D*k*n := by
      rw [div_le_iff₀ hW]
      calc A ≤ D*n*(k*S.W l) :=
            mul_le_mul_of_nonneg_left hWr (mul_nonneg hD (by linarith))
        _ = _ := by ring
    calc 2*(A/S.W l)+2 ≤ (2*(D*k)+2)*n := by linarith
      _ ≤ C*n := mul_le_mul_of_nonneg_right hC₃ (by linarith)
  have hnm : (n:ℝ) ≤ m := hm ▸ le_mul_of_one_le_right (by linarith) hk₁
  have hprob : ((nearBins z A (S.W l)).card:ℝ)*Real.exp (-(m+y)) ≤ C*Real.exp (-y) := by
    have hMe : n*Real.exp (-(m:ℝ)) ≤ 1 := by
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (m:ℝ)]
    calc _ ≤ C*n*Real.exp (-(m+y)) := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ = C*Real.exp (-y)*(n*Real.exp (-(m:ℝ))) := by rw [neg_add,Real.exp_add]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hMe
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((hs hf hc hS ht₁ hb l hl a m (nearBins z A (S.W l)) y).trans hprob)
  filter_upwards [hcut] with ω hω hbad hgood
  refine hbad fun q hq hstart p hp => ?_
  have hq' : Diameter.panel a (m*l) (f ω) q := by rwa [hml]
  obtain ⟨h₁,h₂,h₀,h₃,-⟩ := cut_path hω hl₀ hm₀ hq' (v 0)
  obtain ⟨-,-,-,-,h₄⟩ := cut_path hω hr₀ hn hq (v 0)
  have h := hgood _ h₁ h₂ (by rw [h₀]; exact near_mem hW hstart)
  rw [← Finset.sum_div,← Finset.sum_div,h₃] at h
  have h₅ : (∑ i ∈ Finset.range n, |((splicePanel q a r i).displacement:ℝ)|) ≤
      ∑ j ∈ Finset.range m, |((splicePanel q a l j).displacement:ℝ)| := by
    refine le_trans (le_of_eq ?_) ((block_sum (fun j => (q.site (before (a+(j:ℝ)*l)):ℝ)) n k).trans
      (le_of_eq ?_))
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [panel_displacement hω hr₀ hq (Finset.mem_range.mp hi)]
      simp only [Nat.cast_mul,mul_assoc,hkl]
    · exact Finset.sum_congr rfl fun j hj => by
        rw [panel_displacement hω hl₀ hq' (Finset.mem_range.mp hj)]
  have h' := (sub_le_sub_right (div_le_div_of_nonneg_right h₅
    (by positivity : 0 ≤ 4*S.B l^2)) (K*m+y/τ)).trans h
  refine (change_units_sum (hS.pos l hl₀) hP (hscale l r (ht₁.trans hl) hl₂)
    (by positivity) hp h₄ h').trans (sub_le_sub_right ?_ _)
  have e₁ : K*m ≤ C*n := by
    calc K*m = K*k*n := by rw [hm]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ (by linarith)
  have e₂ : y/τ ≤ C*y := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hC₂ hy
  linarith

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
