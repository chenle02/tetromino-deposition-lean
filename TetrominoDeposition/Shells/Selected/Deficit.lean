/-
Le Chen. Strict loss over every sufficiently short start interval. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.DeficitMean
public import TetrominoDeposition.Shells.Selected.DeficitLocal
public import TetrominoDeposition.Shells.Selected.DeficitStrict
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Graphical (Counts)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {R : Measure Ω'} [IsProbabilityMeasure R]
  {N : Ω → Counts} {B : Ω → Cell.Bits} {α : unitInterval} {f : Ω' → AxisZ}
  {S : Scales} {v : ℝ → ℝ}

lemma loss (hcl : MarkedClocks α P N B) (mf : Measurable f) (hs : S.Physical v)
    (hb : Diameter.Bins R f S (v 0)) (hf : Fixed P S (v 0) (flat N B))
    (hh : Heights P (flat N B) R f) : Loss P (flat N B) R f S (v 0) := by
  obtain ⟨c,D,hc,hD,hm⟩ := deficit_mean hcl hs hf
  obtain ⟨_,U,τ,_,hU,hτ,hx⟩ := hf
  obtain ⟨C,hC,hg⟩ := hh
  obtain ⟨ρ,K,t₁,hρ,hK,ht₁,hz⟩ := hb
  have hu := zero_lt_one.trans_le hU
  have hC₀ := zero_lt_one.trans_le hC
  obtain ⟨d,rate,hd,hr,he⟩ := deficit_strict.{0} (lt_min hτ hρ) (half_pos hc) (add_pos hu hK)
  refine ⟨min c d,D,deficit_radius c C,rate,lt_min hc hd,hD,deficit_radius_pos hc hC₀,hr,?_⟩
  filter_upwards [hm,hx,hg,eventually_ge_atTop t₁] with t hm' hx' hg' ht
  have hB := hs.pos t (zero_lt_one.trans_le (hs.t₀_ge.trans (ht₁.trans ht)))
  refine ⟨⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hB.le).trans hm'.1,hm'.2⟩,?_⟩
  intro a ha J hJ
  obtain ⟨i,hi⟩ := hJ.1
  obtain ⟨G,ho,hG,hw⟩ := hg' a ha
  obtain ⟨Z,mz,_,iz,hk,hp⟩ := hz t ht a ((i:ℝ)-(S.B t)^2/2)
  have hg₁ (j : ℤ) := (hG j).2.2.integrable_iff.mpr hx'.1
  have hd' := (hG i).2.2.comp (show Measurable
    (fun x : ℝ => Real.exp (τ*|x-v 0*t|/S.B t)) by fun_prop)
  obtain ⟨L,mL,hL,hl,h₁,h₂,h₃,h₄⟩ := deficit_local (v := v 0) mf hB hc hC₀ hτ hρ hJ hi ho
    (fun j => ⟨(hG j).1,(hG j).2.1,hg₁ j⟩) hw (by rw [(hG i).2.2.integral_eq]; exact hm'.1)
    (hd'.integrable_iff.mpr hx'.2.2.1) (hd'.integral_eq.trans_le hx'.2.2.2) mz iz hk hp
  have : IsProbabilityMeasure (R.map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  obtain ⟨he₁,he₂⟩ := he h₁ h₂ h₃ h₄
  refine ⟨L,mL,hL,hl,?_⟩
  simp only [mul_div_assoc]
  exact ⟨he₁,he₂.trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _)))⟩

end TetrominoDeposition.Shells.Selected
