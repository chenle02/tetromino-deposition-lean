/-
Le Chen. Cylinder exit comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.ExitOne
public import TetrominoDeposition.Shells.Interior.CylGrid

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

/-- One event controls exits from all pieces. The tail allowance is
chosen before the number of pieces. -/
lemma exit_all (hq : Quiet D) (hc : Costs D.law D.read D.S D.vel)
    {A d δ : ℝ} (hd : 0 < d) (hA : d < A) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, ∀ y : ℤ,
      D.law.real {ω | ¬ ∀ i : Fin n, ExitPiece (edge a (T/n) i) (T/n) y (A*D.W T)
        ((A-d)*D.W T) (D.read ω)} ≤ δ := by
  obtain ⟨B₀,_,hc⟩ := hc
  obtain ⟨ε,he,hε⟩ := exit_epsilon hd hA
  obtain ⟨F,C,k,hf,hC,hk,hcost⟩ := hc ε he
  obtain ⟨u,hu,he'⟩ := exit_tail hC hδ
  filter_upwards [eventually_gt_atTop 0,exit_ready D.physical hf hd hA hu hC he hε k]
    with n hn hr
  filter_upwards [hr] with T ht
  intro a y
  have hT := ht.base.trans ht.short
  have hz : 0 < T/n := zero_lt_one.trans_le (D.physical.t₀_ge.trans ht.base)
  have hw : ∀ᵐ ω ∂D.law, ∀ i : Fin n, (∀ z, ¬ Launch (D.read ω) (edge a (T/n) i) z) ∧
      ∀ z, ¬ Launch (D.read ω) (edge a (T/n) i + T/n) z :=
    ae_all_iff.mpr fun i => (hq _).and (hq _)
  refine le_trans ?_ ((hcost T hT a y u hu).trans he')
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support,hw] with ω hω h₁ h'
  intro hc'
  apply h'
  intro i
  obtain ⟨hl,hr⟩ := edge_range (a := a) hz.le
    (mul_div_cancel₀ T (by positivity : (n:ℝ) ≠ 0)) i
  exact exit_one D.physical hf ht hu hC hk hc' hl hr (D.cut _ hω.1) (h₁ i).1 (h₁ i).2

end TetrominoDeposition.Shells.Interior
