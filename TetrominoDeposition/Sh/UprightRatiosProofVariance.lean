/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. One pair of power ratios
for the normalized and physical heights.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofSlopes
public import TetrominoDeposition.Sh.PathProof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

universe u
variable {S : Scales} {g B : ℝ → ℝ}

lemma four {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) (t : Time) (j : ℤ) :
    Cell.scoreFromZero N (fun _ => M) .output 0 j t =ᵐ[P] fun ω => 4 * field N t 0 j ω := by
  filter_upwards [Cell.search_event hn] with ω hω
  have h := (barConversion.2 (N ω) hω.1).2.2.2 hω.2 j (Cell.initialWindow t) .output 0
  rw [mul_zero] at h
  simp only [field, Cell.scoreFromZero, h]
  ring

lemma column {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) (t : Time) (hf : MemLp (field N t 0 0) 2 P) :
    MemLp (height N t) 2 P ∧ variance (height N t) P = 16 * variance (field N t 0 0) P := by
  have he : height N t =ᵐ[P] fun ω => 4 * field N t 0 0 ω := by
    filter_upwards [Cell.search_event hn,four hn t 0] with ω h h'
    exact ((physicalScores _ h.1 bar (.inr rfl) t 0).2).trans h'
  refine ⟨(hf.const_mul (4:ℝ)).ae_eq he.symm,?_⟩
  rw [variance_congr he, variance_const_mul]
  norm_num

lemma band {s t X Y c C : ℝ} (hp : S.Physical g) (hs : S.t₀ ≤ s) (hst : s ≤ t)
    (hc : 0 < c) (hC : 0 < C) (hs₁ : c * S.B s ≤ √X) (hs₂ : √X ≤ C * S.B s)
    (ht₁ : c * S.B t ≤ √Y) (ht₂ : √Y ≤ C * S.B t) :
    varianceBand S ((c/(C*S.R))^2) ((C*S.R/c)^2) s t X Y := by
  have hs₀ := one_pos.trans_le (hp.t₀_ge.trans hs)
  have ht₀ := hs₀.trans_le hst
  have hB := hp.pos _ hs₀
  have hBt := hp.pos _ ht₀
  have hR := one_pos.trans_le hp.R_ge
  have hx := (mul_pos hc hB).trans_le hs₁
  have hy := (mul_pos hc hBt).trans_le ht₁
  have hX := Real.sqrt_pos.1 hx
  have hY := Real.sqrt_pos.1 hy
  obtain ⟨hl,hu,-⟩ := hp.ratios _ _ hs hst
  have H := div_pos ht₀ hs₀
  have hlo : c/(C*S.R) * (t/s)^S.a ≤ √Y / √X := by
    calc
      _ = c/C * ((t/s)^S.a/S.R) := by ring
      _ ≤ c/C * (S.B t / S.B s) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (c * S.B t) / (C * S.B s) := by ring
      _ ≤ _ := div_le_div₀ hy.le ht₁ hx hs₂
  have hhi : √Y / √X ≤ C*S.R/c * (t/s)^S.b := by
    calc
      _ ≤ (C*S.B t) / (c*S.B s) := div_le_div₀ (by positivity) ht₂ (by positivity) hs₁
      _ = C/c * (S.B t / S.B s) := by ring
      _ ≤ C/c * (S.R * (t/s)^S.b) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by ring
  have sq (r : ℝ) : (t/s)^(2*r) = ((t/s)^r)^2 := by
    rw [mul_comm (2:ℝ),Real.rpow_mul H.le,Real.rpow_two]
  have hr : (√Y / √X)^2 = Y/X := by rw [div_pow,Real.sq_sqrt hY.le,Real.sq_sqrt hX.le]
  refine ⟨hX,hY,?_,?_⟩
  · rw [sq,← mul_pow,← hr]
    exact pow_le_pow_left₀ (by positivity) hlo _
  · rw [sq,← mul_pow,← hr]
    exact pow_le_pow_left₀ (by positivity) hhi _

/-- After the drop, choose the threshold and keep B unchanged at all ages. -/
lemma consequence (hB : Cell.PhysicalScaleProps g B) (hs : Preliminary.{u} B)
    (hd : Cell.StrictDrop B) (T : ℝ) :
    ∃ S : Scales, S.B = B ∧ T ≤ S.t₀ ∧ S.Physical g ∧ S.a ≤ 1/4 ∧
      SmallSlopes S g ∧ VarianceRatios.{u} S := by
  obtain ⟨S,hS,hT,hp,ha,c,C,hc,hC,hw⟩ := choose_scale hB hs hd T
  have hR := one_pos.trans_le hp.R_ge
  refine ⟨S,hS,hT,hp,ha,slopes hp,(c/(C*S.R))^2,(C*S.R/c)^2,by positivity,by positivity,?_⟩
  intro Ω _ P _ N hn F H
  specialize hw Ω P N hn
  constructor
  · intro t ht
    have hf := (hw t ht).1
    exact ⟨hf,column hn t hf⟩
  · intro s t hs hst
    obtain ⟨hfs,ls,us⟩ := hw s hs
    obtain ⟨hft,lt,ut⟩ := hw t (hs.trans hst)
    have h := band hp hs hst hc hC ls us lt ut
    refine ⟨h,?_⟩
    dsimp only [H]
    rw [(column hn s hfs).2,(column hn t hft).2,varianceBand,mul_div_mul_left _ _ (by norm_num : (16:ℝ) ≠ 0)]
    exact ⟨mul_pos (by norm_num) h.1,mul_pos (by norm_num) h.2.1,h.2.2⟩

end TetrominoDeposition.Sh.Upright.Ratios
