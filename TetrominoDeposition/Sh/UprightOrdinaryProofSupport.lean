/-
Le Chen. T:sh-order, I11a. P:sh-bar-count A1. Book, Chapter 20. The support and growth
clauses.
-/
module

public import TetrominoDeposition.Sh.UprightOrdinaryProofHalf

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Ordinary

open Graphical Shells Shells.Variables

open Dual Topology

/-- The constants and growth calculation adapt `Shells.Dual.deterministicDual`. Here the cut and
its supporting slope are arbitrary, chosen after the separation constant, the small scale and
the exponent. -/
theorem support (S : Scales) (v : ℝ → ℝ) (hS : Standing S v) : SupportBounds S v := by
  obtain ⟨c, C, hc, hC, hcomp⟩ := hS.comparison
  obtain ⟨qT, CT₀, hqT, hCT₀, htrip₀⟩ := hS.tripling
  obtain ⟨qP, CP, hqP, hCP, hpow⟩ := hS.power
  set CT := max CT₀ 1 with hCTdef
  have hCT : 1 ≤ CT := le_max_right _ _
  have htrip : ∀ q, 0 < q → q ≤ qT →
      BddAbove (values v q) ∧ BddAbove (values v (3 * q)) ∧ phi v (3 * q) ≤ CT * phi v q := by
    intro q hq hqq
    obtain ⟨hb, hb3, hle⟩ := htrip₀ q hq hqq
    refine ⟨hb, hb3, hle.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (phi_nonneg hb)
  obtain ⟨hB₃, hkey⟩ := B₀_spec hS.a_pos hCP
  set B₀ := max 3 ((CP * 3 ^ (1 + S.a)) ^ S.a⁻¹) with hB₀
  have hB : 0 < B₀ := by linarith
  obtain ⟨m₁, hm₁⟩ := pow_unbounded_of_one_lt CT (by norm_num : (1:ℝ) < 3)
  set m := max 1 m₁ with hmdef
  have hm : CT ≤ 3 ^ m :=
    hm₁.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  refine ⟨B₀, min qP qT, m, by linarith, lt_min hqP hqT, le_max_left _ _, ?_⟩
  intro q l hcone
  have hl0 := hcone.2.1
  have hmax := maximizes hS hcone
  refine ⟨fun _ hw => (hS.phi_eq_Phi hl0.le hmax hw).1, ?_, ?_, ?_, ?_⟩
  · intro t d ht
    rw [shape_eq hS hcone ht]
    exact ⟨rfl, hS.Phi_nonneg hl0.le _ _⟩
  · intro s t d hs hst
    rw [shape_eq hS hcone hs, shape_eq hS hcone (hs.trans hst)]
    exact hS.Phi_anti hl0.le hst d
  · refine ⟨max l (kappa v l), hl0.trans_le (le_max_left _ _), ?_⟩
    intro s t x y hs ht
    rw [shape_eq hS hcone hs, shape_eq hS hcone ht]
    exact hS.Phi_lipschitz hl0.le _ _ _ _
  intro δ hδ hsmall
  obtain ⟨hδq, hδP, hδT⟩ := (lt_min_iff.mp hsmall).imp id lt_min_iff.mp
  have hδ0 : 0 < δ := pos_of_mul_pos_right hδ hB.le
  have hδB : δ ≤ B₀ * δ := le_mul_of_one_le_left hδ0.le (by linarith)
  constructor
  · intro w hw
    have hwq := (hw.trans hδB).trans_lt hδq
    refine ⟨has_support hS hcone hwq.le, ?_⟩
    intro p hp z
    have hpm := slope_mem hS hcone hwq hp
    have he := (hS.phi_eq_Phi hl0.le hmax hwq.le).2
    have hpe : Phi v l 1 w = p*w - 1*kappa v p := by rw [← he, one_mul, support_eq hS hp]
    rw [he, at_one hS hcone]
    constructor
    · rw [hpe]
      linarith [hS.le_Phi hl0.le (t := 1) (x := z) hpm]
    intro hz
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [horizontal hS hp, hS.Phi_one_zero hl0.le, zero_mul]
      linarith [hS.Phi_nonneg hl0.le 1 z]
    exact half hS hl0.le hmax hpow hB₃ hkey hCP hδq hδP.le hw hw0 hpm hpe hz
  refine ⟨c, CT * C, hc, mul_pos (zero_lt_one.trans_le hCT) hC, ?_⟩
  filter_upwards [hcomp, eventually_gt_atTop 0,
    hS.u_tendsto.eventually (gt_mem_nhds hcone.1)] with t hct ht0 huq' x
  obtain ⟨hbt, -, hhi, hrat, -, -, -⟩ := hct
  have huq : S.u t ≤ q := le_of_lt huq'
  have hut := hS.u_pos ht0
  have hBt := hS.B_pos ht0
  have hWt : S.W t = t * S.u t := Standing.W_eq_mul ht0
  constructor
  · intro hx
    obtain ⟨-, hpe⟩ := hS.phi_eq_Phi hl0.le hmax (x := S.u t)
      (by rw [abs_of_pos hut]; exact huq)
    have hxu : S.u t ≤ |x| / t := by
      rw [le_div_iff₀ ht0, mul_comm, ← hWt]; exact hx
    have hquot := hS.Phi_quot hl0.le hut hxu
    have hsc : Phi v l t x = t * Phi v l 1 (|x| / t) := by
      rw [hS.Phi_scale hl0.le ht0, ← hS.Phi_abs hl0.le 1 (x / t), abs_div, abs_of_pos ht0]
    rw [shape_eq hS hcone ht0.le, hsc]
    calc c * S.B t * |x| / S.W t = |x| * (c / S.B t) := by rw [W_eq]; field_simp
      _ ≤ |x| * (phi v (S.u t) / S.u t) := by gcongr
      _ = |x| / t * Phi v l 1 (S.u t) * t / S.u t := by rw [hpe]; field_simp
      _ ≤ S.u t * Phi v l 1 (|x| / t) * t / S.u t := by gcongr
      _ = t * Phi v l 1 (|x| / t) := by field_simp
  · intro hx
    have hy0 : 0 ≤ |x| / t := div_nonneg (abs_nonneg x) ht0.le
    have hyδ : |x| / t ≤ δ := (div_le_iff₀ ht0).mpr hx
    obtain ⟨-, hpb⟩ := hS.poly_bound hCT hm htrip hut hbt hhi hy0
      (hyδ.trans (hδB.trans hδT.le))
    have he : phi v (x / t) = phi v (|x| / t) := by
      rw [(hS.phi_eq_Phi hl0.le hmax (x := x / t)
          (by rw [abs_div, abs_of_pos ht0]; exact hyδ.trans (hδB.trans hδq.le))).2,
        (hS.phi_eq_Phi hl0.le hmax (x := |x| / t)
          (by rw [abs_of_nonneg hy0]; exact hyδ.trans (hδB.trans hδq.le))).2,
        ← hS.Phi_abs hl0.le 1 (x / t), abs_div, abs_of_pos ht0]
    have e : |x| / t / S.u t = |x| / S.W t := by rw [hWt]; field_simp
    rw [he]
    calc t * phi v (|x| / t) ≤ t * (CT * (C * S.B t / t) * (1 + |x| / t / S.u t) ^ m) :=
          mul_le_mul_of_nonneg_left hpb ht0.le
      _ = CT * C * S.B t * (1 + |x| / S.W t) ^ m := by rw [e]; field_simp

end TetrominoDeposition.Sh.Upright.Ordinary
